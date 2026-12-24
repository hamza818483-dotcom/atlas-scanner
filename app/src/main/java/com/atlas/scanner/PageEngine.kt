package com.atlas.scanner

import android.graphics.Bitmap
import org.opencv.android.OpenCVLoader
import org.opencv.android.Utils
import org.opencv.core.Core
import org.opencv.core.CvType
import org.opencv.core.Mat
import org.opencv.core.MatOfPoint
import org.opencv.core.MatOfPoint2f
import org.opencv.core.Point
import org.opencv.core.Scalar
import org.opencv.core.Size
import org.opencv.imgproc.Imgproc
import kotlin.math.abs
import kotlin.math.hypot
import kotlin.math.max
import kotlin.math.min

/** Boundary detection, perspective straightening and clear-scan enhancement. */
object PageEngine {
    @Volatile var ready: Boolean = false
        private set

    fun init(): Boolean {
        if (!ready) {
            ready = try { OpenCVLoader.initLocal() } catch (_: Throwable) { false }
        }
        return ready
    }

    /** Order points TL, TR, BR, BL. */
    fun order(pts: List<Point>): List<Point> {
        val tl = pts.minByOrNull { it.x + it.y } ?: pts[0]
        val br = pts.maxByOrNull { it.x + it.y } ?: pts[0]
        val tr = pts.maxByOrNull { it.x - it.y } ?: pts[0]
        val bl = pts.minByOrNull { it.x - it.y } ?: pts[0]
        return listOf(tl, tr, br, bl)
    }

    /**
     * Detect the page boundary quad in a grayscale Mat.
     * Returns normalized points (0..1, TL TR BR BL) or null.
     */
    fun detectQuad(grayIn: Mat): List<Point>? {
        if (!ready || grayIn.empty()) return null
        val scale = 800.0 / max(grayIn.cols(), 1)
        val small = Mat()
        val blur = Mat()
        val edges = Mat()
        val hierarchy = Mat()
        try {
            if (scale < 1.0) {
                Imgproc.resize(grayIn, small, Size(800.0, grayIn.rows() * scale))
            } else {
                grayIn.copyTo(small)
            }
            Imgproc.GaussianBlur(small, blur, Size(5.0, 5.0), 0.0)
            Imgproc.Canny(blur, edges, 50.0, 150.0)
            val kernel = Imgproc.getStructuringElement(Imgproc.MORPH_RECT, Size(3.0, 3.0))
            Imgproc.dilate(edges, edges, kernel)
            kernel.release()
            val contours = mutableListOf<MatOfPoint>()
            Imgproc.findContours(edges, contours, hierarchy, Imgproc.RETR_EXTERNAL, Imgproc.CHAIN_APPROX_SIMPLE)
            val frameArea = small.cols().toDouble() * small.rows().toDouble()
            val sorted = contours.sortedByDescending { Imgproc.contourArea(it) }.take(6)
            var best: List<Point>? = null
            var bestArea = 0.0
            for (contour in sorted) {
                val area = Imgproc.contourArea(contour)
                if (area < frameArea * 0.12 || area > frameArea * 0.98) continue
                val curve = MatOfPoint2f(*contour.toArray())
                val peri = Imgproc.arcLength(curve, true)
                var found: List<Point>? = null
                for (eps in doubleArrayOf(0.02, 0.015, 0.025, 0.03, 0.04, 0.01)) {
                    val approx = MatOfPoint2f()
                    Imgproc.approxPolyDP(curve, approx, eps * peri, true)
                    if (approx.rows() == 4) {
                        val pts = approx.toArray().toList()
                        val mop = MatOfPoint(*pts.toTypedArray())
                        if (Imgproc.isContourConvex(mop) && anglesOk(order(pts))) {
                            found = order(pts)
                        }
                        mop.release()
                    }
                    approx.release()
                    if (found != null) break
                }
                curve.release()
                if (found != null && area > bestArea) {
                    best = found
                    bestArea = area
                }
            }
            contours.forEach { it.release() }
            val quad = best ?: return null
            return quad.map { Point(it.x / small.cols(), it.y / small.rows()) }
        } catch (_: Throwable) {
            return null
        } finally {
            small.release(); blur.release(); edges.release(); hierarchy.release()
        }
    }

    private fun anglesOk(p: List<Point>): Boolean {
        for (i in 0..3) {
            val a = p[(i + 3) % 4]; val b = p[i]; val c = p[(i + 1) % 4]
            val v1x = a.x - b.x; val v1y = a.y - b.y
            val v2x = c.x - b.x; val v2y = c.y - b.y
            val d1 = hypot(v1x, v1y); val d2 = hypot(v2x, v2y)
            if (d1 < 1.0 || d2 < 1.0) return false
            val cos = ((v1x * v2x + v1y * v2y) / (d1 * d2)).coerceIn(-1.0, 1.0)
            val deg = Math.toDegrees(Math.acos(cos))
            if (deg < 55.0 || deg > 125.0) return false
        }
        return true
    }

    /**
     * Perspective-warp the boundary quad to a straight rectangle.
     * Output keeps the real page aspect; near-A4 pages snap to exact A4
     * ratio at up to 2480px wide (A4 @300dpi).
     */
    fun warp(src: Bitmap, quadNorm: List<Point>?): Bitmap {
        if (!ready) return src
        val mat = Mat()
        val dst = Mat()
        try {
            Utils.bitmapToMat(src, mat)
            val w = src.width.toDouble(); val h = src.height.toDouble()
            val q = quadNorm?.map { Point(it.x * w, it.y * h) }
                ?: listOf(Point(0.0, 0.0), Point(w - 1, 0.0), Point(w - 1, h - 1), Point(0.0, h - 1))
            fun dist(a: Point, b: Point) = hypot(a.x - b.x, a.y - b.y)
            var outW = max(dist(q[0], q[1]), dist(q[3], q[2]))
            var outH = max(dist(q[0], q[3]), dist(q[1], q[2]))
            if (outW < 50 || outH < 50) return src
            val ratio = outH / outW
            // Snap portrait pages close to A4 (1.4142) to exact A4 size ratio.
            if (ratio in 1.25..1.60) outH = outW * 1.4142
            if (ratio in 0.62..0.80) outW = outH * 1.4142
            val cap = 2480.0
            if (outW > cap) { outH *= cap / outW; outW = cap }
            if (outH > 3508.0) { outW *= 3508.0 / outH; outH = 3508.0 }
            val srcPts = MatOfPoint2f(q[0], q[1], q[2], q[3])
            val dstPts = MatOfPoint2f(
                Point(0.0, 0.0), Point(outW - 1, 0.0),
                Point(outW - 1, outH - 1), Point(0.0, outH - 1)
            )
            val m = Imgproc.getPerspectiveTransform(srcPts, dstPts)
            Imgproc.warpPerspective(
                mat, dst, m, Size(outW, outH),
                Imgproc.INTER_LINEAR, Core.BORDER_REPLICATE, Scalar(0.0)
            )
            srcPts.release(); dstPts.release(); m.release()
            val out = Bitmap.createBitmap(outW.toInt(), outH.toInt(), Bitmap.Config.ARGB_8888)
            Utils.matToBitmap(dst, out)
            return out
        } catch (_: Throwable) {
            return src
        } finally {
            mat.release(); dst.release()
        }
    }

    /** Clear Enhance: illumination divide + CLAHE + unsharp. Not washed out. */
    fun enhance(src: Bitmap, strong: Boolean = false): Bitmap {
        if (!ready) return src
        val mat = Mat(); val rgb = Mat(); val bg = Mat(); val divided = Mat()
        val lab = Mat(); val blur = Mat(); val sharp = Mat()
        try {
            Utils.bitmapToMat(src, mat)
            Imgproc.cvtColor(mat, rgb, Imgproc.COLOR_RGBA2RGB)
            // Illumination correction: divide by blurred background, but blend back
            // with the original so paper texture/ink tone isn't blown fully white.
            Imgproc.GaussianBlur(rgb, bg, Size(0.0, 0.0), 51.0)
            Core.divide(rgb, bg, divided, 230.0)
            Core.addWeighted(divided, 0.8, rgb, 0.2, 0.0, divided)
            // CLAHE on lightness only — gentler clip so midtones/text don't clip to white.
            Imgproc.cvtColor(divided, lab, Imgproc.COLOR_RGB2Lab)
            val channels = mutableListOf<Mat>()
            Core.split(lab, channels)
            val clahe = Imgproc.createCLAHE(if (strong) 1.8 else 1.3, Size(8.0, 8.0))
            clahe.apply(channels[0], channels[0])
            Core.merge(channels, lab)
            channels.forEach { it.release() }
            Imgproc.cvtColor(lab, divided, Imgproc.COLOR_Lab2RGB)
            // Unsharp mask for crisp text (lighter amount).
            Imgproc.GaussianBlur(divided, blur, Size(0.0, 0.0), 3.0)
            Core.addWeighted(divided, 1.35, blur, -0.35, 0.0, sharp)
            val rgba = Mat()
            Imgproc.cvtColor(sharp, rgba, Imgproc.COLOR_RGB2RGBA)
            val out = Bitmap.createBitmap(src.width, src.height, Bitmap.Config.ARGB_8888)
            Utils.matToBitmap(rgba, out)
            rgba.release()
            return out
        } catch (_: Throwable) {
            return src
        } finally {
            mat.release(); rgb.release(); bg.release(); divided.release()
            lab.release(); blur.release(); sharp.release()
        }
    }

    /** Clean B/W document. */
    fun blackWhite(src: Bitmap): Bitmap {
        if (!ready) return src
        val mat = Mat(); val gray = Mat(); val out = Mat()
        try {
            Utils.bitmapToMat(src, mat)
            Imgproc.cvtColor(mat, gray, Imgproc.COLOR_RGBA2GRAY)
            Imgproc.medianBlur(gray, gray, 3)
            val block = (min(src.width, src.height) / 40).let { if (it % 2 == 0) it + 1 else it }
                .coerceIn(21, 81)
            Imgproc.adaptiveThreshold(
                gray, out, 255.0, Imgproc.ADAPTIVE_THRESH_GAUSSIAN_C,
                Imgproc.THRESH_BINARY, block, 15.0
            )
            val rgba = Mat()
            Imgproc.cvtColor(out, rgba, Imgproc.COLOR_GRAY2RGBA)
            val bmp = Bitmap.createBitmap(src.width, src.height, Bitmap.Config.ARGB_8888)
            Utils.matToBitmap(rgba, bmp)
            rgba.release()
            return bmp
        } catch (_: Throwable) {
            return src
        } finally {
            mat.release(); gray.release(); out.release()
        }
    }

    fun quadAreaRatio(q: List<Point>): Double {
        var a = 0.0
        for (i in q.indices) {
            val p = q[i]; val n = q[(i + 1) % q.size]
            a += p.x * n.y - n.x * p.y
        }
        return abs(a) / 2.0
    }
}
