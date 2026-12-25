package com.atlas.scanner

import android.app.Activity
import android.app.AlertDialog
import android.content.ClipData
import android.content.ClipboardManager
import android.content.ContentValues
import android.content.Context
import android.content.Intent
import android.graphics.Bitmap
import android.graphics.BitmapFactory
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.ColorMatrix
import android.graphics.ColorMatrixColorFilter
import android.graphics.Matrix
import android.graphics.Paint
import android.graphics.Path
import android.graphics.PointF
import android.graphics.RectF
import android.graphics.Typeface
import android.graphics.drawable.GradientDrawable
import android.graphics.pdf.PdfRenderer
import android.media.ExifInterface
import android.net.Uri
import android.os.Bundle
import android.os.ParcelFileDescriptor
import android.provider.MediaStore
import android.provider.OpenableColumns
import android.text.Editable
import android.text.InputType
import android.text.TextWatcher
import android.view.Gravity
import android.view.View
import android.view.ViewGroup
import android.webkit.WebView
import android.webkit.WebViewClient
import android.widget.Button
import android.widget.EditText
import android.widget.FrameLayout
import android.widget.HorizontalScrollView
import android.widget.ImageView
import android.widget.LinearLayout
import android.widget.ScrollView
import android.widget.SeekBar
import android.widget.Switch
import android.widget.TextView
import android.widget.Toast
import androidx.core.content.ContextCompat
import androidx.core.content.FileProvider
import androidx.lifecycle.Lifecycle
import androidx.lifecycle.LifecycleOwner
import androidx.lifecycle.LifecycleRegistry
import androidx.camera.core.AspectRatio
import androidx.camera.core.Camera
import androidx.camera.core.CameraSelector
import androidx.camera.core.FocusMeteringAction
import androidx.camera.core.ImageAnalysis
import androidx.camera.core.ImageCapture
import androidx.camera.core.ImageCaptureException
import androidx.camera.core.ImageProxy
import androidx.camera.core.Preview
import androidx.camera.lifecycle.ProcessCameraProvider
import androidx.camera.view.PreviewView
import org.opencv.core.CvType
import org.opencv.core.Mat
import org.opencv.core.Point
import java.util.concurrent.Executors
import com.google.android.gms.tasks.Tasks
import com.google.mlkit.vision.barcode.BarcodeScanning
import com.google.mlkit.vision.barcode.common.Barcode
import com.google.mlkit.vision.common.InputImage
import com.google.mlkit.vision.documentscanner.GmsDocumentScannerOptions
import com.google.mlkit.vision.documentscanner.GmsDocumentScannerOptions.RESULT_FORMAT_JPEG
import com.google.mlkit.vision.documentscanner.GmsDocumentScannerOptions.RESULT_FORMAT_PDF
import com.google.mlkit.vision.documentscanner.GmsDocumentScannerOptions.SCANNER_MODE_FULL
import com.google.mlkit.vision.documentscanner.GmsDocumentScanning
import com.google.mlkit.vision.documentscanner.GmsDocumentScanningResult
import com.google.mlkit.vision.text.TextRecognition
import com.google.mlkit.vision.text.latin.TextRecognizerOptions
import com.tom_roush.pdfbox.android.PDFBoxResourceLoader
import com.tom_roush.pdfbox.pdmodel.encryption.InvalidPasswordException
import com.tom_roush.pdfbox.io.MemoryUsageSetting
import com.tom_roush.pdfbox.pdmodel.PDDocument
import com.tom_roush.pdfbox.pdmodel.encryption.AccessPermission
import com.tom_roush.pdfbox.pdmodel.encryption.StandardProtectionPolicy
import org.json.JSONObject
import java.io.File
import java.io.FileOutputStream
import java.net.HttpURLConnection
import java.net.URL
import java.text.SimpleDateFormat
import java.util.Date
import java.util.Locale
import kotlin.math.max
import kotlin.math.min

class MainActivity : Activity(), LifecycleOwner {

    // CamScanner-video dark palette + Pdf24-screenshot light palette (own ATLAS branding)
    private val teal = Color.parseColor("#10CD95")
    private val darkBg = Color.parseColor("#2C2C2E")
    private val darkPanel = Color.parseColor("#1C1C1E")
    private val darkCard = Color.parseColor("#3A3A3C")
    private val greyTxt = Color.parseColor("#9E9E9E")
    private val green = Color.parseColor("#0B6B4F")
    private val ink = Color.parseColor("#0F172A")
    private val muted = Color.parseColor("#767676")
    private val border = Color.parseColor("#E3E3E3")
    private val maroon = Color.parseColor("#7E2239")

    private var screen = "splash"
    private var pendingPrefix = "Scan"
    private var searchQuery = ""
    private var pendingImport: ((ScanItem) -> Unit)? = null
    private var pendingPdfFile: ((File, String) -> Unit)? = null
    private val mergeQueue = mutableListOf<ScanItem>()
    private var imageQueue = mutableListOf<Uri>()
    private var compressUri: Uri? = null
    private var retakeTarget: Pair<ScanItem, Int>? = null
    private var pendingAppendDir: File? = null
    private var docGridView = true
    private var compQuality = 70
    private var fillSigBitmap: Bitmap? = null
    private var fillPageSel = -1
    // Camera (video flow) state — Single/Batch badge maintained across clicks
    private val lifecycleRegistry = LifecycleRegistry(this)
    override val lifecycle: Lifecycle get() = lifecycleRegistry
    private var cameraCapture: ImageCapture? = null
    private var boundCamera: Camera? = null
    private var torchOn = false
    private var capturing = false
    private var cameraMode = "Scan"
    private val cameraPages = mutableListOf<File>()
    @Volatile private var lastQuad: List<Point>? = null
    @Volatile private var lastQuadAt = 0L
    // Doc-dir names jegula ekbar public gallery/Documents-e save hoye geche
    // (Share-sheet confirm-er por), jate duibar save na hoy.
    private val publiclySaved = mutableSetOf<String>()
    @Volatile private var lastAnalyzeAt = 0L
    private var camFlashView: View? = null
    private var camThumbBox: FrameLayout? = null
    private var camThumbImg: ImageView? = null
    private var camCountBadge: TextView? = null
    private var camComplete: Button? = null
    private var camImports: View? = null
    private var camUndo: View? = null
    private var camAllFeat: View? = null
    private val cameraExecutor = Executors.newSingleThreadExecutor()
    private fun batchMode(): Boolean = prefs().getBoolean("batch_mode", true)
    private fun setBatchMode(v: Boolean) = prefs().edit().putBoolean("batch_mode", v).apply()

    private fun dp(v: Int) = (v * resources.displayMetrics.density).toInt()
    private fun prefs() = getSharedPreferences("atlas_scanner", Context.MODE_PRIVATE)
    private fun scansDir(): File = File(filesDir, "scans").apply { mkdirs() }
    private fun newScanDir(): File {
        val id = "scan_${System.currentTimeMillis()}_${(1000..9999).random()}"
        return File(scansDir(), id).apply { mkdirs() }
    }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        lifecycleRegistry.handleLifecycleEvent(Lifecycle.Event.ON_CREATE)
        try { PDFBoxResourceLoader.init(applicationContext) } catch (_: Exception) {}
        Thread { PageEngine.init() }.start()
        showSplash()
        checkForUpdate()
    }
    override fun onStart() { super.onStart(); lifecycleRegistry.handleLifecycleEvent(Lifecycle.Event.ON_START) }
    override fun onResume() { super.onResume(); lifecycleRegistry.handleLifecycleEvent(Lifecycle.Event.ON_RESUME) }
    override fun onPause() { lifecycleRegistry.handleLifecycleEvent(Lifecycle.Event.ON_PAUSE); super.onPause() }
    override fun onStop() { lifecycleRegistry.handleLifecycleEvent(Lifecycle.Event.ON_STOP); super.onStop() }
    override fun onDestroy() { lifecycleRegistry.handleLifecycleEvent(Lifecycle.Event.ON_DESTROY); super.onDestroy() }
    override fun onRequestPermissionsResult(requestCode: Int, permissions: Array<out String>, grantResults: IntArray) {
        super.onRequestPermissionsResult(requestCode, permissions, grantResults)
        if (requestCode == REQ_CAMERA_PERM) {
            if (grantResults.isNotEmpty() && grantResults[0] == android.content.pm.PackageManager.PERMISSION_GRANTED) {
                showCamera(cameraMode)
            } else {
                toast("Camera permission na dile scan hobe na")
                startScan(pendingPrefix, if (batchMode()) 100 else 1)
            }
        }
    }

    @Deprecated("Deprecated in Java")
    override fun onBackPressed() {
        if (screen != "home" && screen != "splash") showHome() else super.onBackPressed()
    }

    // ---------- small UI helpers ----------
    private fun text(s: String, size: Float, color: Int, bold: Boolean = false): TextView {
        val t = TextView(this); t.text = s; t.textSize = size; t.setTextColor(color)
        if (bold) t.typeface = Typeface.DEFAULT_BOLD
        return t
    }
    private fun icon(res: Int, sizeDp: Int, tint: Int): ImageView {
        val iv = ImageView(this)
        iv.setImageResource(res)
        iv.setColorFilter(tint)
        iv.scaleType = ImageView.ScaleType.FIT_CENTER
        iv.layoutParams = lp(dp(sizeDp), dp(sizeDp))
        return iv
    }
    private fun bg(color: Int, radiusDp: Int, strokeColor: Int? = null): GradientDrawable {
        val g = GradientDrawable(); g.setColor(color); g.cornerRadius = dp(radiusDp).toFloat()
        if (strokeColor != null) g.setStroke(dp(1), strokeColor)
        return g
    }
    private fun col(vararg views: View): LinearLayout {
        val l = LinearLayout(this); l.orientation = LinearLayout.VERTICAL
        views.forEach { l.addView(it) }; return l
    }
    private fun row(vararg views: View): LinearLayout {
        val l = LinearLayout(this); l.orientation = LinearLayout.HORIZONTAL
        l.gravity = Gravity.CENTER_VERTICAL
        views.forEach { l.addView(it) }; return l
    }
    private fun lp(w: Int, h: Int, weight: Float = 0f) = LinearLayout.LayoutParams(w, h, weight)
    private fun matchWrap() = lp(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT)
    private fun pill(label: String, filled: Boolean, dark: Boolean = false): Button {
        val b = Button(this); b.text = label; b.textSize = 14f; b.isAllCaps = false
        b.typeface = Typeface.DEFAULT_BOLD
        if (filled) { b.background = bg(teal, 999); b.setTextColor(Color.WHITE) }
        else if (dark) { b.background = bg(darkCard, 999); b.setTextColor(Color.WHITE) }
        else { b.background = bg(Color.parseColor("#F1F5F9"), 999, border); b.setTextColor(ink) }
        b.setPadding(dp(14), dp(8), dp(14), dp(8))
        return b
    }
    private fun thumb(file: File, wDp: Int, hDp: Int): ImageView {
        val iv = ImageView(this); iv.scaleType = ImageView.ScaleType.CENTER_CROP
        iv.layoutParams = lp(dp(wDp), dp(hDp))
        decodeSampled(file, dp(wDp) * 2)?.let { iv.setImageBitmap(it) }
        iv.background = bg(Color.WHITE, 6)
        return iv
    }
    private fun decodeSampled(file: File, targetW: Int): Bitmap? {
        if (!file.exists()) return null
        val opts = BitmapFactory.Options().apply { inJustDecodeBounds = true }
        BitmapFactory.decodeFile(file.absolutePath, opts)
        var sample = 1
        while (opts.outWidth / (sample * 2) >= targetW && sample < 16) sample *= 2
        return BitmapFactory.decodeFile(file.absolutePath,
            BitmapFactory.Options().apply { inSampleSize = sample })
    }
    private fun toast(msg: String) = Toast.makeText(this, msg, Toast.LENGTH_LONG).show()

    // ---------- Splash (video 5.5-7s layout, ATLAS branding) ----------
    private fun showSplash() {
        screen = "splash"
        val root = FrameLayout(this); root.setBackgroundColor(Color.parseColor("#1C1C1E"))
        val c = col()
        c.gravity = Gravity.CENTER_HORIZONTAL
        val logo = ImageView(this); logo.setImageResource(R.drawable.atlas_scanner_logo)
        logo.layoutParams = lp(dp(110), dp(110))
        c.addView(logo)
        val name = text("ATLAS Scanner", 30f, Color.WHITE, true)
        name.gravity = Gravity.CENTER; name.setPadding(0, dp(18), 0, 0)
        c.addView(name)
        val flp = FrameLayout.LayoutParams(matchWrap().width, matchWrap().height)
        flp.gravity = Gravity.CENTER; flp.topMargin = -dp(120)
        root.addView(c, flp)
        setContentView(root)
        root.postDelayed({ if (screen == "splash") showHome() }, 900)
    }

    // ---------- Dark bottom nav (Home Files Tools Me) ----------
    private fun bottomNav(active: String): LinearLayout {
        val nav = LinearLayout(this); nav.orientation = LinearLayout.HORIZONTAL
        nav.setBackgroundColor(darkBg); nav.setPadding(0, dp(6), 0, dp(8))
        val items = listOf(
            Triple("Home", R.drawable.ic_home) { showHome() },
            Triple("Files", R.drawable.ic_folder) { showFiles() },
            Triple("Tools", R.drawable.ic_grid) { showTools() },
            Triple("Me", R.drawable.ic_person) { showMe() }
        )
        items.forEach { (label, res, fn) ->
            val c = col(); c.gravity = Gravity.CENTER_HORIZONTAL
            c.layoutParams = lp(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
            val activeTab = label == active
            val g = icon(res, 24, if (activeTab) teal else Color.parseColor("#BDBDBD"))
            val l = text(label, 11f, if (activeTab) teal else Color.parseColor("#BDBDBD"), activeTab); l.gravity = Gravity.CENTER
            c.addView(g); c.addView(l); c.setOnClickListener { fn() }
            nav.addView(c)
        }
        return nav
    }
    private fun darkRoot(active: String, body: View, fab: Boolean = true, nav: Boolean = true): FrameLayout {
        val frame = FrameLayout(this); frame.setBackgroundColor(darkBg)
        val root = col(); root.setBackgroundColor(darkBg)
        val scroll = ScrollView(this); scroll.addView(body)
        scroll.layoutParams = lp(ViewGroup.LayoutParams.MATCH_PARENT, 0, 1f)
        root.addView(scroll); if (nav) root.addView(bottomNav(active))
        frame.addView(root, FrameLayout.LayoutParams(
            ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT))
        if (fab) {
            val f = android.widget.ImageButton(this)
            f.setImageResource(R.drawable.ic_camera); f.setColorFilter(Color.WHITE)
            f.scaleType = ImageView.ScaleType.CENTER_INSIDE
            f.setPadding(dp(14), dp(14), dp(14), dp(14))
            f.background = bg(teal, 999); f.elevation = dp(6).toFloat()
            val flp = FrameLayout.LayoutParams(dp(56), dp(56))
            flp.gravity = Gravity.BOTTOM or Gravity.END
            flp.rightMargin = dp(16); flp.bottomMargin = dp(72)
            f.setOnClickListener { scanModeSheet() }
            frame.addView(f, flp)
        }
        return frame
    }

    // ---------- HOME (video dark home hubhu) ----------
    private fun showHome() {
        screen = "home"
        val body = col(); body.setPadding(dp(16), dp(14), dp(16), dp(110))
        // search + cloud
        val search = EditText(this); search.hint = "Search"; search.textSize = 15f
        search.setTextColor(Color.WHITE); search.setHintTextColor(greyTxt); search.setSingleLine(true)
        search.background = bg(darkPanel, 8); search.setPadding(dp(14), dp(10), dp(14), dp(10))
        val searchIcon = androidx.core.content.ContextCompat.getDrawable(this, R.drawable.ic_search)
        searchIcon?.setTint(greyTxt); searchIcon?.setBounds(0, 0, dp(20), dp(20))
        search.setCompoundDrawables(searchIcon, null, null, null)
        search.compoundDrawablePadding = dp(8)
        search.setText(searchQuery)
        search.layoutParams = lp(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
        search.imeOptions = android.view.inputmethod.EditorInfo.IME_ACTION_SEARCH
        search.setOnEditorActionListener { _, _, _ ->
            searchQuery = search.text.toString().trim().lowercase(Locale.ROOT)
            showHome(); true
        }
        val cloud = icon(R.drawable.ic_cloud, 30, Color.parseColor("#4A93EF"))
        cloud.layoutParams = lp(dp(42), dp(42)).apply { leftMargin = dp(6) }
        cloud.setPadding(dp(6), dp(6), dp(6), dp(6))
        cloud.setOnClickListener { toast("Cloud sync nai — sob file phone-ei thake, Documents/ATLAS Scanner") }
        body.addView(row(search, cloud))

        // 4x2 quick actions
        fun quick(res: Int, label: String, color: Int, fn: () -> Unit): LinearLayout {
            val c = col(); c.gravity = Gravity.CENTER_HORIZONTAL
            c.layoutParams = lp(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
            c.setPadding(0, dp(14), 0, dp(4))
            val circle = FrameLayout(this)
            circle.background = bg(darkPanel, 999)
            circle.layoutParams = lp(dp(54), dp(54))
            val g = icon(res, 30, color)
            circle.addView(g, FrameLayout.LayoutParams(dp(30), dp(30), Gravity.CENTER))
            val l = text(label, 12f, Color.WHITE); l.gravity = Gravity.CENTER
            l.setPadding(0, dp(6), 0, 0)
            c.addView(circle); c.addView(l); c.setOnClickListener { fn() }
            return c
        }
        body.addView(row(
            quick(R.drawable.ic_scan, "Smart Scan", teal) { scanModeSheet() },
            quick(R.drawable.ic_pdf, "PDF Tools", Color.parseColor("#E5484D")) { showTools() },
            quick(R.drawable.ic_image, "Import Images", Color.parseColor("#4A93EF")) { pickGalleryImages() },
            quick(R.drawable.ic_import, "Import Files", Color.parseColor("#4A93EF")) { pickPdfImport { showDoc(it) } }
        ))
        body.addView(row(
            quick(R.drawable.ic_id, "ID Cards", teal) { showCamera("ID Cards") },
            quick(R.drawable.ic_text, "Extract Text", teal) { pickScanOrImport("Extract Text") { runOcr(it) } },
            quick(R.drawable.ic_sparkle, "Solver AI", teal) { pickScanOrImport("Solver AI") { runOcr(it) } },
            quick(R.drawable.ic_grid, "All", Color.parseColor("#4A93EF")) { showTools() }
        ))

        // Recents
        val head = row()
        head.setPadding(0, dp(20), 0, dp(8))
        val rec = text("Recents", 17f, Color.WHITE, true)
        rec.layoutParams = lp(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
        val viewAll = text("View All >", 12f, greyTxt)
        viewAll.setOnClickListener { showFiles() }
        head.addView(rec); head.addView(viewAll)
        body.addView(head)

        val items = loadScans(applySearch = true)
        if (items.isEmpty()) {
            val e = text("No scans yet. Nicher camera button diye prothom scan koro.", 14f, greyTxt)
            e.setPadding(0, dp(16), 0, dp(16)); body.addView(e)
        }
        items.forEachIndexed { idx, item -> body.addView(recentRow(item, idx == 0)) }
        setContentView(darkRoot("Home", body))
    }

    private fun recentRow(item: ScanItem, expanded: Boolean = false): LinearLayout {
        val wrap = col()
        val r = row(); r.setPadding(0, dp(10), 0, dp(10))
        val t = thumb(File(item.dir, "page_1.jpg"), 46, 54)
        t.layoutParams = lp(dp(46), dp(54)).apply { rightMargin = dp(14) }
        r.addView(t)
        val c = col(); c.layoutParams = lp(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
        val title = text(item.name + "  ✎", 16f, Color.WHITE, true)
        title.maxLines = 1; title.ellipsize = android.text.TextUtils.TruncateAt.END
        c.addView(title)
        val fmt = SimpleDateFormat("dd/MM/yyyy HH:mm", Locale.US)
        c.addView(text("${fmt.format(Date(item.created))}  |  ${item.pages} page", 12f, greyTxt))
        r.addView(c)
        val box = icon(R.drawable.ic_checkbox, 20, greyTxt)
        box.layoutParams = lp(dp(32), dp(32)); box.setPadding(dp(6), dp(6), dp(6), dp(6))
        box.setOnClickListener { showMore(item) }
        r.addView(box)
        r.setOnClickListener { showDoc(item) }
        r.setOnLongClickListener { showMore(item); true }
        wrap.addView(r)
        if (!expanded) return wrap
        val actions = row()
        actions.setPadding(0, dp(2), 0, dp(8))
        fun act(label: String, fn: () -> Unit): Button {
            val b = pill(label, false, dark = true); b.textSize = 12f
            b.layoutParams = lp(0, dp(36), 1f).apply { rightMargin = dp(8) }
            b.setOnClickListener { fn() }; return b
        }
        actions.addView(act("Share") { shareSheet(item) })
        actions.addView(act("✦ To Word") { ocrToWord(item) })
        actions.addView(act("View") { showDoc(item) })
        wrap.addView(actions)
        val div = View(this); div.setBackgroundColor(Color.parseColor("#48484A"))
        div.layoutParams = lp(ViewGroup.LayoutParams.MATCH_PARENT, 1)
        wrap.addView(div)
        return wrap
    }

    // ---------- FILES ----------
    private fun showFiles() {
        screen = "files"
        val body = col(); body.setPadding(dp(16), dp(14), dp(16), dp(24))
        body.addView(text("Files", 22f, Color.WHITE, true))
        val items = loadScans()
        val totalKb = items.sumOf { it.sizeKb }
        body.addView(text("${items.size} file · ${totalKb / 1024} MB", 13f, greyTxt).apply {
            setPadding(0, dp(4), 0, dp(10))
        })
        if (items.isEmpty()) body.addView(text("No files yet.", 14f, greyTxt))
        items.forEachIndexed { idx, item -> body.addView(recentRow(item, idx == 0)) }
        setContentView(darkRoot("Files", body))
    }

    // ---------- ME / Settings ----------
    private fun showMe() {
        screen = "me"
        val body = col(); body.setPadding(dp(16), dp(14), dp(16), dp(24))
        body.addView(text("Me", 22f, Color.WHITE, true))
        val logoRow = row(); logoRow.setPadding(0, dp(16), 0, dp(16))
        val logo = ImageView(this); logo.setImageResource(R.drawable.atlas_scanner_logo)
        logo.layoutParams = lp(dp(54), dp(54)).apply { rightMargin = dp(14) }
        logoRow.addView(logo)
        val installedVersion = try { packageManager.getPackageInfo(packageName, 0).versionName } catch (_: Exception) { "?" }
        logoRow.addView(col(
            text("ATLAS Scanner", 17f, Color.WHITE, true),
            text("Version $installedVersion", 13f, greyTxt)
        ))
        body.addView(logoRow)
        val jpgRow = row()
        val jl = text("Page JPG-o gallery-te save", 15f, Color.WHITE)
        jl.layoutParams = lp(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
        jpgRow.addView(jl)
        val sw = Switch(this); sw.isChecked = prefs().getBoolean("save_jpg", true)
        sw.setOnCheckedChangeListener { _, v -> prefs().edit().putBoolean("save_jpg", v).apply() }
        jpgRow.addView(sw); body.addView(jpgRow)
        fun setting(label: String, fn: () -> Unit) {
            val b = pill(label, false, dark = true)
            b.layoutParams = matchWrap().apply { topMargin = dp(12) }
            b.setOnClickListener { fn() }; body.addView(b)
        }
        setting("Check for Update") { checkForUpdate(manual = true) }
        setting("Recent Files") { showFiles() }
        setting("PDF Tools") { showTools() }
        val note = text("Sob scan phone-ei thake. PDF: Documents/ATLAS Scanner · JPG: Pictures/ATLAS Scanner",
            12f, greyTxt)
        note.setPadding(0, dp(18), 0, 0); body.addView(note)
        setContentView(darkRoot("Me", body, fab = false))
    }

    // ---------- PDF TOOLS (Pdf24 screenshot hubhu, ATLAS name) ----------
    private data class Tool(val title: String, val sub: String, val iconRes: Int,
                            val tile: String, val glyphColor: Int, val fn: () -> Unit)
    private fun showTools() {
        screen = "tools"
        val root = col(); root.setBackgroundColor(Color.WHITE)
        val scroll = ScrollView(this)
        val body = col(); body.setPadding(dp(4), dp(18), dp(4), dp(16))
        val title = text("ATLAS PDF", 24f, maroon, true)
        title.setPadding(dp(12), 0, 0, dp(16))
        body.addView(title)
        val blue = Color.parseColor("#4A93EF")
        val tools = listOf(
            Tool("Compress Image", "Reduce image file size", R.drawable.ic_image, "#E8F6E9", maroon) { pickCompressImage() },
            Tool("Compress", "Reduce PDF file size", R.drawable.ic_compress, "#E8F6E9", maroon) {
                pickScanOrImport("Compress") { compressDialog(it) } },
            Tool("Delete", "Remove pages from PDF", R.drawable.ic_trash, "#F5E4EA", maroon) {
                pickScanOrImport("Delete") { pageSelect(it, "delete") } },
            Tool("Merge", "Drag & drop PDFs to merge", R.drawable.ic_merge, "#E8EAF6", blue) { showMerge() },
            Tool("Split", "Split PDF pages", R.drawable.ic_split, "#EBE7F5", maroon) {
                pickScanOrImport("Split") { pageSelect(it, "split") } },
            Tool("Crop", "Crop PDF pages", R.drawable.ic_crop, "#FEF2E2", maroon) {
                pickScanOrImport("Crop") { cropScreen(it, 1) } },
            Tool("Fill & Sign", "Fill out forms and sign", R.drawable.ic_pen, "#E7F1FB", blue) {
                pickScanOrImport("Fill & Sign") { fillSign(it) } },
            Tool("Extract", "Extract selected pages", R.drawable.ic_extract, "#E9F5E9", maroon) {
                pickScanOrImport("Extract") { pageSelect(it, "extract") } },
            Tool("HTML to PDF", "Convert HTML to PDF", R.drawable.ic_code, "#FCECED", maroon) { htmlScreen() },
            Tool("Unlock PDF", "Remove password", R.drawable.ic_unlock, "#FEF1DE", maroon) { unlockFlow() },
            Tool("Page Manager", "Manage PDF pages", R.drawable.ic_grid, "#E8E6F4", maroon) {
                pickScanOrImport("Page Manager") { pageManager(it) } },
            Tool("Recent Files", "View recent PDFs", R.drawable.ic_history, "#E6F2FE", blue) { showFiles() },
            Tool("Image to PDF", "Convert photos to PDF", R.drawable.ic_image, "#E7F1FB", blue) { pickGalleryImages() },
            Tool("PDF to Image", "Save pages as JPG", R.drawable.ic_pdf, "#E9F5E9", maroon) {
                pickScanOrImport("PDF to Image") { pdfToImages(it) } },
            Tool("Lock PDF", "Lock with password", R.drawable.ic_lock, "#F5E4EA", maroon) { lockFlow() },
            Tool("Watermark", "Add watermark text", R.drawable.ic_drop, "#EBE7F5", maroon) {
                pickScanOrImport("Watermark") { watermarkScreen(it) } },
            Tool("OCR", "Extract text from PDF", R.drawable.ic_text, "#E8F6E9", maroon) {
                pickScanOrImport("OCR") { runOcr(it) } },
            Tool("Rotate", "Rotate PDF pages", R.drawable.ic_rotate, "#F8F6E1", maroon) {
                pickScanOrImport("Rotate") { rotatePages(it) } },
            Tool("Page Numbers", "Add page numbers", R.drawable.ic_hash, "#E6F2FE", blue) {
                pickScanOrImport("Page Numbers") { addPageNumbers(it) } },
            Tool("QR / Barcode", "Scan QR or barcode", R.drawable.ic_qr, "#FCECED", maroon) { pickQrImage() },
            Tool("Scan", "Scan documents", R.drawable.ic_scan, "#E8F6E9", maroon) { scanModeSheet() }
        )
        tools.chunked(3).forEach { chunk ->
            if (chunk.first().title == "Image to PDF") {
                body.addView(text("More tools", 16f, Color.BLACK, true).apply {
                    setPadding(dp(10), dp(10), 0, dp(10)) })
            }
            val r = row(); r.gravity = Gravity.TOP
            chunk.forEach { tool ->
                val card = col(); card.gravity = Gravity.CENTER_HORIZONTAL
                card.background = bg(Color.WHITE, 10, border)
                card.setPadding(dp(4), dp(10), dp(4), dp(8))
                card.layoutParams = lp(0, dp(124), 1f).apply {
                    leftMargin = dp(3); rightMargin = dp(3); bottomMargin = dp(6)
                }
                val tile = FrameLayout(this)
                tile.background = bg(Color.parseColor(tool.tile), 8)
                tile.layoutParams = lp(dp(36), dp(36))
                val g = icon(tool.iconRes, 24, tool.glyphColor)
                tile.addView(g, FrameLayout.LayoutParams(dp(24), dp(24), Gravity.CENTER))
                card.addView(tile)
                val t = text(tool.title, 14.5f, Color.BLACK, true)
                t.gravity = Gravity.CENTER; t.maxLines = 1
                t.ellipsize = android.text.TextUtils.TruncateAt.END
                t.setPadding(0, dp(8), 0, dp(2))
                card.addView(t)
                val s = text(tool.sub, 11f, muted)
                s.gravity = Gravity.CENTER; s.maxLines = 2
                card.addView(s)
                card.setOnClickListener { tool.fn() }
                r.addView(card)
            }
            repeat(3 - chunk.size) {
                val spacer = View(this)
                spacer.layoutParams = lp(0, dp(124), 1f).apply { leftMargin = dp(3); rightMargin = dp(3) }
                r.addView(spacer)
            }
            body.addView(r)
        }
        scroll.addView(body)
        scroll.layoutParams = lp(ViewGroup.LayoutParams.MATCH_PARENT, 0, 1f)
        root.addView(scroll)
        // Pdf24 bottom nav: Home pill / Settings
        val nav = LinearLayout(this); nav.orientation = LinearLayout.HORIZONTAL
        nav.setBackgroundColor(Color.WHITE); nav.setPadding(0, dp(6), 0, dp(10))
        fun navItem(label: String, res: Int, selected: Boolean, fn: () -> Unit): LinearLayout {
            val c = col(); c.gravity = Gravity.CENTER_HORIZONTAL
            c.layoutParams = lp(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
            val pillBox = FrameLayout(this)
            if (selected) pillBox.background = bg(Color.parseColor("#F0E1E6"), 999)
            pillBox.layoutParams = lp(dp(64), dp(32))
            val g = icon(res, 22, if (selected) maroon else Color.parseColor("#757575"))
            pillBox.addView(g, FrameLayout.LayoutParams(dp(22), dp(22), Gravity.CENTER))
            c.addView(pillBox)
            val l = text(label, 12f, if (selected) maroon else Color.parseColor("#757575"), selected)
            l.gravity = Gravity.CENTER; l.setPadding(0, dp(4), 0, 0)
            c.addView(l); c.setOnClickListener { fn() }
            return c
        }
        nav.addView(navItem("Home", R.drawable.ic_home, true) { showHome() })
        nav.addView(navItem("Settings", R.drawable.ic_settings, false) { showMe() })
        root.addView(nav)
        setContentView(root)
    }

    // ---------- Camera screen (video hubhu: boundary + Single/Batch badge) ----------
    private fun scanModeSheet() { showCamera("Scan") }

    private class QuadOverlay(ctx: Context) : View(ctx) {
        var quad: List<PointF>? = null
        private val line = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.parseColor("#2196F3"); style = Paint.Style.STROKE
            strokeWidth = 7f; strokeJoin = Paint.Join.ROUND; strokeCap = Paint.Cap.ROUND
        }
        private val shadow = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.argb(110, 0, 0, 0); style = Paint.Style.STROKE
            strokeWidth = 11f; strokeJoin = Paint.Join.ROUND; strokeCap = Paint.Cap.ROUND
        }
        private val fill = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.argb(34, 33, 150, 243); style = Paint.Style.FILL
        }
        private val dot = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.parseColor("#2196F3"); style = Paint.Style.FILL
        }
        private val dotCore = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.WHITE; style = Paint.Style.FILL
        }
        override fun onDraw(canvas: Canvas) {
            val q = quad ?: return
            if (q.size != 4) return
            val path = Path()
            path.moveTo(q[0].x, q[0].y)
            for (i in 1..3) path.lineTo(q[i].x, q[i].y)
            path.close()
            canvas.drawPath(path, fill)
            canvas.drawPath(path, shadow)
            canvas.drawPath(path, line)
            q.forEach {
                canvas.drawCircle(it.x, it.y, 13f, dot)
                canvas.drawCircle(it.x, it.y, 6f, dotCore)
            }
        }
    }

    private fun showCamera(mode: String) {
        cameraMode = mode
        if (ContextCompat.checkSelfPermission(this, android.Manifest.permission.CAMERA)
            != android.content.pm.PackageManager.PERMISSION_GRANTED) {
            requestPermissions(arrayOf(android.Manifest.permission.CAMERA), REQ_CAMERA_PERM)
            return
        }
        screen = "camera"
        capturing = false
        val root = FrameLayout(this); root.setBackgroundColor(Color.BLACK)
        val previewView = PreviewView(this)
        previewView.scaleType = PreviewView.ScaleType.FILL_CENTER
        root.addView(previewView, FrameLayout.LayoutParams(
            ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT))
        val overlay = QuadOverlay(this)
        root.addView(overlay, FrameLayout.LayoutParams(
            ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT))

        // Top bar: X | flash | magic | HD | dots (video order)
        val top = row(); top.gravity = Gravity.CENTER_VERTICAL
        top.setPadding(dp(14), dp(38), dp(14), dp(8))
        top.setBackgroundColor(Color.argb(160, 0, 0, 0))
        val close = icon(R.drawable.ic_close, 26, Color.WHITE)
        close.layoutParams = lp(dp(40), dp(40)); close.setPadding(dp(7), dp(7), dp(7), dp(7))
        close.setOnClickListener {
            cameraPages.forEach { it.delete() }; cameraPages.clear(); showHome()
        }
        top.addView(close)
        val spacer = View(this); spacer.layoutParams = lp(0, 1, 1f); top.addView(spacer)
        val flash = icon(if (torchOn) R.drawable.ic_flash else R.drawable.ic_flash_off, 24, Color.WHITE)
        flash.layoutParams = lp(dp(42), dp(40)); flash.setPadding(dp(9), dp(8), dp(9), dp(8))
        flash.setOnClickListener {
            torchOn = !torchOn
            boundCamera?.cameraControl?.enableTorch(torchOn)
            flash.setImageResource(if (torchOn) R.drawable.ic_flash else R.drawable.ic_flash_off)
        }
        top.addView(flash)
        val magic = icon(R.drawable.ic_sparkle, 24, Color.WHITE)
        magic.layoutParams = lp(dp(42), dp(40)); magic.setPadding(dp(9), dp(8), dp(9), dp(8))
        magic.setOnClickListener { toast("Enhance auto bosbe — clear page") }
        top.addView(magic)
        val hd = text("HD", 13f, Color.BLACK, true)
        hd.gravity = Gravity.CENTER; hd.background = bg(Color.WHITE, 4)
        hd.layoutParams = lp(dp(34), dp(24)).apply { leftMargin = dp(8); rightMargin = dp(8) }
        top.addView(hd)
        val dots = icon(R.drawable.ic_more_vert, 24, Color.WHITE)
        dots.layoutParams = lp(dp(36), dp(40)); dots.setPadding(dp(6), dp(8), dp(6), dp(8))
        dots.setOnClickListener {
            AlertDialog.Builder(this).setItems(arrayOf(
                "Import Images", "Import Files", "PDF Tools", "Settings")) { _, w ->
                when (w) {
                    0 -> pickGalleryImages()
                    1 -> pickPdfImport { showDoc(it) }
                    2 -> showTools()
                    3 -> showMe()
                }
            }.show()
        }
        top.addView(dots)
        root.addView(top, FrameLayout.LayoutParams(
            ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT, Gravity.TOP))

        // Bottom stack: badge + mode carousel + shutter row
        val bottom = col(); bottom.setBackgroundColor(Color.argb(190, 0, 0, 0))
        bottom.setPadding(0, dp(8), 0, dp(18))

        // Single | Batch badge — click-er por-o maintain thakbe
        val badgeRow = row(); badgeRow.gravity = Gravity.CENTER
        val singleBtn = text("Single", 15f, Color.WHITE, !batchMode())
        val batchBtn = text("Batch", 15f, Color.WHITE, batchMode())
        fun paintBadge() {
            singleBtn.background = if (!batchMode()) bg(Color.parseColor("#6E6E73"), 999) else null
            batchBtn.background = if (batchMode()) bg(Color.parseColor("#6E6E73"), 999) else null
            singleBtn.typeface = if (!batchMode()) Typeface.DEFAULT_BOLD else Typeface.DEFAULT
            batchBtn.typeface = if (batchMode()) Typeface.DEFAULT_BOLD else Typeface.DEFAULT
        }
        singleBtn.gravity = Gravity.CENTER; batchBtn.gravity = Gravity.CENTER
        singleBtn.setPadding(dp(22), dp(8), dp(22), dp(8))
        batchBtn.setPadding(dp(22), dp(8), dp(22), dp(8))
        singleBtn.setOnClickListener { setBatchMode(false); paintBadge() }
        batchBtn.setOnClickListener { setBatchMode(true); paintBadge() }
        paintBadge()
        badgeRow.addView(singleBtn); badgeRow.addView(batchBtn)
        bottom.addView(badgeRow)

        // Mode carousel (video order)
        val modes = listOf("Text", "To Word", "Sign", "Scan", "Smart Erase", "ID Cards",
            "Slides", "To Excel", "ID Photo", "Timestamp", "Extract Text")
        val modeScroll = HorizontalScrollView(this); modeScroll.isHorizontalScrollBarEnabled = false
        val modeRow = row(); modeRow.setPadding(dp(10), dp(10), dp(10), dp(2))
        val modeViews = mutableListOf<Pair<String, TextView>>()
        modes.forEach { m ->
            val t = text(m, 15f, if (m == cameraMode) teal else Color.WHITE, m == cameraMode)
            t.setPadding(dp(14), dp(6), dp(14), dp(6))
            t.setOnClickListener {
                cameraMode = m
                modeViews.forEach { (n, v) ->
                    v.setTextColor(if (n == m) teal else Color.WHITE)
                    v.typeface = if (n == m) Typeface.DEFAULT_BOLD else Typeface.DEFAULT
                }
                if (m == "ID Cards") { setBatchMode(true); paintBadge() }
            }
            modeViews.add(m to t); modeRow.addView(t)
        }
        modeScroll.addView(modeRow)
        bottom.addView(modeScroll)
        modeScroll.post {
            val idx = modes.indexOf(cameraMode).coerceAtLeast(0)
            modeScroll.scrollTo((idx * dp(86) - dp(120)).coerceAtLeast(0), 0)
        }

        // Shutter row: All Features / undo | shutter | Import / Complete
        val shutterRow = row(); shutterRow.gravity = Gravity.CENTER_VERTICAL
        shutterRow.setPadding(dp(16), dp(8), dp(16), 0)
        val leftBox = FrameLayout(this); leftBox.layoutParams = lp(0, dp(76), 1f)
        val allFeat = col(); allFeat.gravity = Gravity.CENTER_HORIZONTAL
        allFeat.addView(icon(R.drawable.ic_all_features, 26, Color.WHITE))
        allFeat.addView(text("All Features", 11f, Color.WHITE).apply { gravity = Gravity.CENTER })
        allFeat.setOnClickListener { showTools() }
        leftBox.addView(allFeat, FrameLayout.LayoutParams(
            ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT, Gravity.CENTER))
        val undo = icon(R.drawable.ic_undo, 28, Color.WHITE)
        undo.layoutParams = lp(dp(44), dp(44)); undo.setPadding(dp(8), dp(8), dp(8), dp(8))
        undo.visibility = if (cameraPages.isEmpty()) View.GONE else View.VISIBLE
        undo.setOnClickListener {
            if (cameraPages.isNotEmpty()) {
                cameraPages.removeAt(cameraPages.lastIndex).delete()
                refreshCameraAfterCapture()
            }
        }
        camUndo = undo; camAllFeat = allFeat
        leftBox.addView(undo, FrameLayout.LayoutParams(dp(44), dp(44), Gravity.CENTER))
        if (cameraPages.isNotEmpty()) allFeat.visibility = View.GONE
        shutterRow.addView(leftBox)

        val shutter = FrameLayout(this)
        shutter.layoutParams = lp(dp(78), dp(78))
        val ring = View(this)
        ring.background = GradientDrawable().apply {
            setColor(Color.TRANSPARENT); cornerRadius = dp(999).toFloat()
            setStroke(dp(4), teal)
        }
        shutter.addView(ring, FrameLayout.LayoutParams(dp(78), dp(78)))
        val core = View(this); core.background = bg(Color.WHITE, 999)
        shutter.addView(core, FrameLayout.LayoutParams(dp(64), dp(64), Gravity.CENTER))
        shutter.setOnClickListener { capturePage(overlay) }
        shutterRow.addView(shutter)

        val rightBox = FrameLayout(this); rightBox.layoutParams = lp(0, dp(76), 1f)
        val imports = row(); imports.gravity = Gravity.CENTER
        fun imp(res: Int, label: String, fn: () -> Unit): LinearLayout {
            val c = col(); c.gravity = Gravity.CENTER_HORIZONTAL
            c.setPadding(dp(6), 0, dp(6), 0)
            c.addView(icon(res, 26, Color.WHITE))
            c.addView(text(label, 11f, Color.WHITE).apply { gravity = Gravity.CENTER })
            c.setOnClickListener { fn() }
            return c
        }
        imports.addView(imp(R.drawable.ic_import_images, "Import\nImages") { pickGalleryImages() })
        imports.addView(imp(R.drawable.ic_import_files, "Import\nFiles") { pickPdfImport { showDoc(it) } })
        rightBox.addView(imports, FrameLayout.LayoutParams(
            ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT, Gravity.CENTER))
        val complete = Button(this); complete.text = "Complete"; complete.isAllCaps = false
        complete.textSize = 15f; complete.setTextColor(Color.WHITE)
        complete.background = bg(teal, 8)
        complete.visibility = if (cameraPages.isEmpty()) View.GONE else View.VISIBLE
        complete.setOnClickListener { finishCameraPages() }
        rightBox.addView(complete, FrameLayout.LayoutParams(dp(104), dp(48), Gravity.CENTER))
        if (cameraPages.isNotEmpty()) imports.visibility = View.GONE
        camComplete = complete; camImports = imports
        shutterRow.addView(rightBox)
        bottom.addView(shutterRow)
        root.addView(bottom, FrameLayout.LayoutParams(
            ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT, Gravity.BOTTOM))

        // Batch thumbnail + red count badge + Modify (video, click-er por)
        run {
            val thumbBox = FrameLayout(this)
            val t = ImageView(this); t.scaleType = ImageView.ScaleType.CENTER_CROP
            cameraPages.lastOrNull()?.let { f -> decodeSampled(f, 200)?.let { t.setImageBitmap(it) } }
            t.background = bg(Color.WHITE, 4)
            thumbBox.addView(t, FrameLayout.LayoutParams(dp(52), dp(66)))
            val countBadge = text("${cameraPages.size}", 13f, Color.WHITE, true)
            countBadge.gravity = Gravity.CENTER; countBadge.background = bg(Color.parseColor("#FF3B30"), 999)
            thumbBox.addView(countBadge, FrameLayout.LayoutParams(dp(24), dp(24), Gravity.TOP or Gravity.END))
            val modify = text("Modify", 12f, Color.WHITE, true)
            modify.gravity = Gravity.CENTER; modify.background = bg(teal, 4)
            modify.setPadding(dp(8), dp(3), dp(8), dp(3))
            thumbBox.addView(modify, FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT,
                Gravity.BOTTOM or Gravity.END))
            thumbBox.setOnClickListener { finishCameraPages() }
            val tlp = FrameLayout.LayoutParams(dp(64), dp(84), Gravity.BOTTOM or Gravity.END)
            tlp.rightMargin = dp(14); tlp.bottomMargin = dp(196)
            thumbBox.visibility = if (cameraPages.isEmpty()) View.GONE else View.VISIBLE
            camThumbBox = thumbBox; camThumbImg = t; camCountBadge = countBadge
            root.addView(thumbBox, tlp)
        }

        // Shutter-flash overlay (capture feedback, CamScanner-style) — named
        // flashOverlay to avoid clashing with the existing 'flash' torch-toggle icon var.
        val flashOverlay = View(this)
        flashOverlay.setBackgroundColor(Color.WHITE)
        flashOverlay.visibility = View.GONE
        root.addView(flashOverlay, FrameLayout.LayoutParams(
            ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT))
        camFlashView = flashOverlay

        previewView.setOnTouchListener { v, e ->
            if (e.action == android.view.MotionEvent.ACTION_UP) {
                try {
                    val point = previewView.meteringPointFactory.createPoint(e.x, e.y)
                    boundCamera?.cameraControl?.startFocusAndMetering(
                        FocusMeteringAction.Builder(point).build())
                } catch (_: Exception) {}
                v.performClick()
            }
            true
        }
        setContentView(root)
        bindCamera(previewView, overlay)
    }

    // Batch capture: camera screen rebuild na kore in-place update — direct capture, no lag
    private fun refreshCameraAfterCapture() {
        val has = cameraPages.isNotEmpty()
        camThumbBox?.visibility = if (has) View.VISIBLE else View.GONE
        camComplete?.visibility = if (has) View.VISIBLE else View.GONE
        camImports?.visibility = if (has) View.GONE else View.VISIBLE
        camUndo?.visibility = if (has) View.VISIBLE else View.GONE
        camAllFeat?.visibility = if (has) View.GONE else View.VISIBLE
        camCountBadge?.text = "${cameraPages.size}"
        cameraPages.lastOrNull()?.let { f ->
            decodeSampled(f, 200)?.let { camThumbImg?.setImageBitmap(it) }
        }
        // CamScanner-style capture feedback: white shutter-flash + thumbnail pop-in
        camFlashView?.let { fv ->
            fv.alpha = 0.85f
            fv.visibility = View.VISIBLE
            val anim = fv.animate().alpha(0f).setDuration(180)
            anim.withEndAction(Runnable { fv.visibility = View.GONE })
            anim.start()
        }
        camThumbBox?.let { tb ->
            tb.scaleX = 0.3f; tb.scaleY = 0.3f; tb.alpha = 0.4f
            val anim2 = tb.animate().scaleX(1f).scaleY(1f).alpha(1f).setDuration(220)
            anim2.setInterpolator(android.view.animation.OvershootInterpolator(1.8f))
            anim2.start()
        }
    }

    private fun bindCamera(previewView: PreviewView, overlay: QuadOverlay) {
        val future = ProcessCameraProvider.getInstance(this)
        future.addListener({
            try {
                val provider = future.get()
                val preview = Preview.Builder()
                    .setTargetAspectRatio(AspectRatio.RATIO_4_3).build()
                preview.setSurfaceProvider(previewView.surfaceProvider)
                val analysis = ImageAnalysis.Builder()
                    .setTargetResolution(android.util.Size(1280, 960))
                    .setBackpressureStrategy(ImageAnalysis.STRATEGY_KEEP_ONLY_LATEST)
                    .setOutputImageFormat(ImageAnalysis.OUTPUT_IMAGE_FORMAT_YUV_420_888)
                    .build()
                analysis.setAnalyzer(cameraExecutor) { proxy -> analyzeFrame(proxy, overlay) }
                val capture = ImageCapture.Builder()
                    .setCaptureMode(ImageCapture.CAPTURE_MODE_MINIMIZE_LATENCY)
                    .setJpegQuality(93)
                    .setTargetAspectRatio(AspectRatio.RATIO_4_3)
                    .build()
                cameraCapture = capture
                provider.unbindAll()
                boundCamera = provider.bindToLifecycle(
                    this, CameraSelector.DEFAULT_BACK_CAMERA, preview, analysis, capture)
                if (torchOn) boundCamera?.cameraControl?.enableTorch(true)
            } catch (e: Exception) {
                android.util.Log.e("ATLAS_CAM", "bindCamera failed", e)
                runOnUiThread {
                    toast("Camera khola jay nai (${e.javaClass.simpleName}: ${e.message}), ML Kit scanner khulchhe")
                    startScan(pendingPrefix, if (batchMode()) 100 else 1)
                }
            }
        }, ContextCompat.getMainExecutor(this))
    }

    private fun analyzeFrame(proxy: ImageProxy, overlay: QuadOverlay) {
        val nowMs = System.currentTimeMillis()
        if (nowMs - lastAnalyzeAt < 90) { proxy.close(); return }
        lastAnalyzeAt = nowMs
        try {
            if (!PageEngine.ready) { PageEngine.init() }
            val plane = proxy.planes[0]
            val w = proxy.width; val h = proxy.height
            val gray = Mat(h, w, CvType.CV_8UC1)
            val buf = plane.buffer
            if (plane.rowStride == w) {
                val bytes = ByteArray(w * h); buf.get(bytes); gray.put(0, 0, bytes)
            } else {
                val rowBytes = ByteArray(w)
                for (y in 0 until h) {
                    buf.position(y * plane.rowStride); buf.get(rowBytes); gray.put(y, 0, rowBytes)
                }
            }
            val rotated = when (proxy.imageInfo.rotationDegrees) {
                90 -> Mat().also { org.opencv.core.Core.rotate(gray, it, org.opencv.core.Core.ROTATE_90_CLOCKWISE) }
                270 -> Mat().also { org.opencv.core.Core.rotate(gray, it, org.opencv.core.Core.ROTATE_90_COUNTERCLOCKWISE) }
                180 -> Mat().also { org.opencv.core.Core.rotate(gray, it, org.opencv.core.Core.ROTATE_180) }
                else -> gray
            }
            val quad = PageEngine.detectQuad(rotated)
            if (rotated !== gray) rotated.release()
            gray.release()
            if (quad != null) {
                // Smooth toward previous quad (anti-flicker, CamScanner feel)
                val prev = lastQuad
                val maxMove = if (prev != null) quad.indices.maxOf {
                    max(kotlin.math.abs(quad[it].x - prev[it].x),
                        kotlin.math.abs(quad[it].y - prev[it].y))
                } else 1.0
                val smoothed = when {
                    prev != null && maxMove < 0.004 -> prev // deadband: boundary kapbe na
                    prev != null && System.currentTimeMillis() - lastQuadAt < 900 ->
                        quad.mapIndexed { i, p ->
                            Point(prev[i].x + (p.x - prev[i].x) * 0.30,
                                  prev[i].y + (p.y - prev[i].y) * 0.30)
                        }
                    else -> quad
                }
                lastQuad = smoothed; lastQuadAt = System.currentTimeMillis()
            }
            val show = if (System.currentTimeMillis() - lastQuadAt < 1200) lastQuad else null
            runOnUiThread {
                if (screen != "camera") return@runOnUiThread
                val vw = overlay.width.toFloat(); val vh = overlay.height.toFloat()
                if (vw <= 0 || vh <= 0) return@runOnUiThread
                // Analysis frame is 4:3 portrait after rotation; FILL_CENTER crop math
                val iw = 3f; val ih = 4f
                val scale = max(vw / iw, vh / ih)
                val dx = (vw - iw * scale) / 2; val dy = (vh - ih * scale) / 2
                overlay.quad = show?.map {
                    PointF((it.x * iw * scale + dx).toFloat(), (it.y * ih * scale + dy).toFloat())
                }
                overlay.invalidate()
            }
        } catch (_: Throwable) {
        } finally {
            proxy.close()
        }
    }

    private fun capturePage(overlay: QuadOverlay) {
        if (capturing) return
        val capture = cameraCapture ?: run { toast("Camera ready hochhe, ektu wait"); return }
        capturing = true
        val frozenQuad = if (System.currentTimeMillis() - lastQuadAt < 1500) lastQuad else null
        capture.takePicture(cameraExecutor, object : ImageCapture.OnImageCapturedCallback() {
            override fun onCaptureSuccess(image: ImageProxy) {
                try {
                    val buf = image.planes[0].buffer
                    val bytes = ByteArray(buf.remaining()); buf.get(bytes)
                    val rot = image.imageInfo.rotationDegrees
                    image.close()
                    var bmp = decodeBytesCapped(bytes, 3200)
                        ?: throw IllegalStateException("Photo pora jay nai")
                    if (rot != 0) {
                        val m = Matrix().apply { postRotate(rot.toFloat()) }
                        val rotated = Bitmap.createBitmap(bmp, 0, 0, bmp.width, bmp.height, m, true)
                        if (rotated !== bmp) bmp.recycle()
                        bmp = rotated
                    }
                    // Boundary-wise perspective straighten to real page size
                    PageEngine.init()
                    val quad = frozenQuad ?: run {
                        val mat = Mat(); org.opencv.android.Utils.bitmapToMat(bmp, mat)
                        val gray = Mat()
                        org.opencv.imgproc.Imgproc.cvtColor(mat, gray, org.opencv.imgproc.Imgproc.COLOR_RGBA2GRAY)
                        val q = PageEngine.detectQuad(gray)
                        mat.release(); gray.release(); q
                    }
                    val warped = PageEngine.warp(bmp, quad)
                    if (warped !== bmp) bmp.recycle()
                    val dir = File(cacheDir, "capture").apply { mkdirs() }
                    val out = File(dir, "cap_${System.currentTimeMillis()}.jpg")
                    FileOutputStream(out).use { warped.compress(Bitmap.CompressFormat.JPEG, 95, it) }
                    warped.recycle()
                    runOnUiThread {
                        capturing = false
                        cameraPages.add(out)
                        val limit = when {
                            cameraMode == "ID Cards" -> 2
                            batchMode() -> 100
                            else -> 1
                        }
                        if (cameraPages.size >= limit) finishCameraPages()
                        else refreshCameraAfterCapture() // direct next capture, camera rebind na
                    }
                } catch (e: Exception) {
                    runOnUiThread { capturing = false; toast("Capture fail: ${e.message}") }
                }
            }
            override fun onError(e: ImageCaptureException) {
                runOnUiThread { capturing = false; toast("Capture fail: ${e.message}") }
            }
        })
    }

    private fun decodeBytesCapped(bytes: ByteArray, maxDim: Int): Bitmap? {
        val opts = BitmapFactory.Options().apply { inJustDecodeBounds = true }
        BitmapFactory.decodeByteArray(bytes, 0, bytes.size, opts)
        var sample = 1
        while (max(opts.outWidth, opts.outHeight) / (sample * 2) >= maxDim) sample *= 2
        val o2 = BitmapFactory.Options().apply { inSampleSize = sample }
        return BitmapFactory.decodeByteArray(bytes, 0, bytes.size, o2)
    }

    private fun finishCameraPages() {
        if (cameraPages.isEmpty()) return
        val files = cameraPages.toList(); cameraPages.clear()
        val prefix = when (cameraMode) {
            "ID Cards" -> "ID Card"
            "Text", "Extract Text", "To Word", "To Excel" -> "Extract Text"
            "Sign" -> "Sign"
            else -> "Scan"
        }
        saveCapturedPages(files, prefix)
    }

    private fun saveCapturedPages(files: List<File>, prefix: String) {
        // Direct capture: "Save hochhe" bola hobe na, edit screen soja khulbe
        Thread {
            try {
                PageEngine.init()
                val appendDir = pendingAppendDir; pendingAppendDir = null
                val retake = retakeTarget; retakeTarget = null
                if (retake != null && files.isNotEmpty()) {
                    val src = BitmapFactory.decodeFile(files[0].absolutePath)
                    val orig = File(retake.first.dir, "page_${retake.second}_orig.jpg")
                    files[0].copyTo(orig, overwrite = true)
                    val pageFile = File(retake.first.dir, "page_${retake.second}.jpg")
                    if (src != null) {
                        val enh = PageEngine.enhance(src)
                        FileOutputStream(pageFile).use { enh.compress(Bitmap.CompressFormat.JPEG, 94, it) }
                        if (enh !== src) enh.recycle(); src.recycle()
                    } else files[0].copyTo(pageFile, overwrite = true)
                    files.forEach { it.delete() }
                    rebuildPdf(retake.first)
                    runOnUiThread { editPage(loadItem(retake.first.dir) ?: retake.first, retake.second) }
                    return@Thread
                }
                val existing = if (appendDir != null) loadItem(appendDir) else null
                val dir = appendDir ?: newScanDir()
                val startPage = existing?.pages ?: 0
                val displayName = existing?.name ?: ("ATLAS Scanner " +
                    SimpleDateFormat("dd-MM-yyyy HH.mm", Locale.US).format(Date()))
                var pageCount = startPage
                files.forEachIndexed { i, f ->
                    val n = startPage + i + 1
                    f.copyTo(File(dir, "page_${n}_orig.jpg"), overwrite = true)
                    val src = BitmapFactory.decodeFile(f.absolutePath)
                    val pageFile = File(dir, "page_$n.jpg")
                    if (src != null) {
                        val enh = PageEngine.enhance(src)
                        FileOutputStream(pageFile).use { enh.compress(Bitmap.CompressFormat.JPEG, 94, it) }
                        if (enh !== src) enh.recycle(); src.recycle()
                    } else f.copyTo(pageFile, overwrite = true)
                    pageCount++
                    f.delete()
                }
                val pdfFile = File(dir, "doc.pdf")
                writeMeta(dir, displayName, pageCount)
                // Shudhu local PDF build hobe (review/edit-er jonno dorkar), kintu
                // gallery/Documents-e public save hobe na jotokhon na user Share-e click kore
                // (confirm-then-save flow, user-er ask onujayi).
                buildPdfFromPages(dir, pageCount, pdfFile)
                runOnUiThread {
                    val item = loadItem(dir)
                    when {
                        item == null -> showHome()
                        cameraMode in listOf("Text", "Extract Text", "To Word", "To Excel") -> runOcr(item)
                        cameraMode == "Sign" -> fillSign(item)
                        existing != null -> showDoc(item)
                        else -> editPage(item, 1)
                    }
                }
            } catch (e: Exception) {
                runOnUiThread { toast("Save fail: ${e.message}") }
            }
        }.start()
    }


    // ---------- Document view (video: grid + Add Pages + bottom bar) ----------
    private fun showDoc(item: ScanItem) {
        screen = "doc"
        val body = col(); body.setPadding(dp(16), dp(12), dp(16), dp(20))
        val top = row()
        val back = text("←", 24f, Color.WHITE, true)
        back.setOnClickListener { showHome() }
        top.addView(back)
        val title = text(item.name + "  ✎", 16f, Color.WHITE, true)
        title.maxLines = 1; title.ellipsize = android.text.TextUtils.TruncateAt.END
        title.layoutParams = lp(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f).apply { leftMargin = dp(12) }
        title.setOnClickListener { rename(item) { showDoc(loadItem(item.dir) ?: item) } }
        top.addView(title)
        val tags = pill("Tags +", false, dark = true); tags.textSize = 12f
        tags.setOnClickListener {
            val input = EditText(this); input.hint = "Tag name"
            AlertDialog.Builder(this).setTitle("Tags +").setView(input)
                .setPositiveButton("Add") { _, _ ->
                    val tag = input.text.toString().trim()
                    if (tag.isNotEmpty()) {
                        val cur = prefs().getString("tags_" + item.dir.name, "") ?: ""
                        prefs().edit().putString("tags_" + item.dir.name,
                            if (cur.isEmpty()) tag else "$cur, $tag").apply()
                        toast("Tag add hoise: $tag"); showDoc(item)
                    }
                }.setNegativeButton("Cancel", null).show()
        }
        top.addView(tags)
        val viewToggle = icon(if (docGridView) R.drawable.ic_list else R.drawable.ic_grid, 24, Color.WHITE)
        viewToggle.layoutParams = lp(dp(36), dp(36)); viewToggle.setPadding(dp(6), dp(6), dp(6), dp(6))
        viewToggle.setOnClickListener { docGridView = !docGridView; showDoc(item) }
        top.addView(viewToggle)
        val more = text(" ⋮", 24f, Color.WHITE, true)
        more.setOnClickListener { showMore(item) }
        top.addView(more)
        body.addView(top)
        val tagStr = prefs().getString("tags_" + item.dir.name, "") ?: ""
        if (tagStr.isNotEmpty()) body.addView(text(tagStr, 12f, teal).apply {
            setPadding(dp(36), dp(6), 0, 0) })

        // page grid 2 col + Add Pages
        val cells = mutableListOf<View>()
        for (i in 1..item.pages) {
            val c = col(); c.gravity = Gravity.CENTER_HORIZONTAL
            val t = thumb(File(item.dir, "page_$i.jpg"), 150, 200)
            c.addView(t)
            val n = text(String.format("%02d", i), 13f, greyTxt)
            n.gravity = Gravity.CENTER; n.setPadding(0, dp(6), 0, dp(10))
            c.addView(n)
            c.setOnClickListener { showReader(item, i) }
            cells.add(c)
        }
        val addCell = col(); addCell.gravity = Gravity.CENTER
        addCell.background = bg(darkCard, 10)
        addCell.layoutParams = lp(dp(150), dp(200))
        val addIcon = icon(R.drawable.ic_camera, 40, greyTxt)
        val addLabel = text("Add Pages", 14f, greyTxt); addLabel.gravity = Gravity.CENTER
        addCell.addView(addIcon); addCell.addView(addLabel)
        addCell.setOnClickListener { pendingAppendDir = item.dir; scanModeSheet() }
        val addWrap = col(); addWrap.gravity = Gravity.CENTER_HORIZONTAL
        addWrap.addView(addCell)
        addWrap.addView(text("", 13f, greyTxt).apply { setPadding(0, dp(6), 0, dp(10)) })
        cells.add(addWrap)
        cells.chunked(if (docGridView) 2 else 1).forEach { chunk ->
            val r = row(); r.gravity = Gravity.TOP; r.setPadding(0, dp(14), 0, 0)
            chunk.forEach { cell ->
                cell.layoutParams = lp(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f).apply {
                    leftMargin = dp(6); rightMargin = dp(6)
                }
                r.addView(cell)
            }
            if (chunk.size == 1) r.addView(View(this).apply {
                layoutParams = lp(0, 1, 1f)
            })
            body.addView(r)
        }

        // Ask AI bar (video)
        val ai = row()
        ai.background = bg(darkPanel, 10, teal)
        ai.setPadding(dp(14), dp(10), dp(10), dp(10))
        ai.layoutParams = matchWrap().apply { topMargin = dp(18) }
        val aiTxt = text("✦ Translate / summarize the document", 14f, teal)
        aiTxt.layoutParams = lp(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
        ai.addView(aiTxt)
        val send = icon(R.drawable.ic_send, 22, teal)
        ai.addView(send)
        ai.setOnClickListener { runOcr(item) }
        body.addView(ai)

        // bottom action bar
        val bar = row(); bar.setPadding(0, dp(16), 0, 0)
        fun act(res: Int, label: String, fn: () -> Unit): LinearLayout {
            val c = col(); c.gravity = Gravity.CENTER_HORIZONTAL
            c.layoutParams = lp(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
            val g = icon(res, 24, Color.WHITE)
            val l = text(label, 12f, Color.WHITE); l.gravity = Gravity.CENTER
            c.addView(g); c.addView(l); c.setOnClickListener { fn() }
            return c
        }
        bar.addView(act(R.drawable.ic_plus, "Add") { pendingAppendDir = item.dir; scanModeSheet() })
        bar.addView(act(R.drawable.ic_edit, "Edit") { if (item.pages > 0) editPage(item, 1) })
        bar.addView(act(R.drawable.ic_share, "Share") { shareSheet(item) })
        bar.addView(act(R.drawable.ic_word, "To Word") { ocrToWord(item) })
        bar.addView(act(R.drawable.ic_pen, "Sign") { fillSign(item) })
        body.addView(bar)
        setContentView(darkRoot("Files", body, fab = false, nav = false))
    }

    private fun showReader(item: ScanItem, page: Int) {
        screen = "reader"
        val body = col(); body.setPadding(dp(12), dp(10), dp(12), dp(16))
        val top = row()
        val back = text("←", 24f, Color.WHITE, true)
        back.setOnClickListener { showDoc(loadItem(item.dir) ?: item) }
        top.addView(back)
        val title = text(item.name + "  ✎", 16f, Color.WHITE, true)
        title.maxLines = 1; title.ellipsize = android.text.TextUtils.TruncateAt.END
        title.layoutParams = lp(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f).apply { leftMargin = dp(10) }
        title.setOnClickListener { rename(item) { showReader(loadItem(item.dir) ?: item, page) } }
        top.addView(title)
        val badge = pill("$page/${item.pages}", false, dark = true); badge.textSize = 12f
        top.addView(badge)
        body.addView(top)
        val preview = ImageView(this); preview.scaleType = ImageView.ScaleType.FIT_CENTER
        preview.layoutParams = lp(ViewGroup.LayoutParams.MATCH_PARENT, dp(520)).apply { topMargin = dp(12) }
        preview.setBackgroundColor(Color.BLACK)
        decodeSampled(File(item.dir, "page_$page.jpg"), 1400)?.let { preview.setImageBitmap(it) }
        preview.setOnClickListener { editPage(item, page) }
        body.addView(preview)
        val pager = row(); pager.gravity = Gravity.CENTER; pager.setPadding(0, dp(10), 0, dp(6))
        val prev = pill("◀ Prev", false, dark = true); prev.textSize = 13f
        prev.setOnClickListener { if (page > 1) showReader(item, page - 1) }
        val next = pill("Next ▶", false, dark = true); next.textSize = 13f
        next.layoutParams = lp(ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT)
            .apply { leftMargin = dp(10) }
        next.setOnClickListener { if (page < item.pages) showReader(item, page + 1) }
        val addP = pill("+ Add", false, dark = true); addP.textSize = 13f
        addP.layoutParams = lp(ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT)
            .apply { leftMargin = dp(10) }
        addP.setOnClickListener { pendingAppendDir = item.dir; scanModeSheet() }
        pager.addView(prev); pager.addView(next); pager.addView(addP)
        body.addView(pager)
        val ai = pill("✦ Ask AI — Translate / Summarize / Extract keywords", false, dark = true)
        ai.textSize = 13f
        ai.layoutParams = lp(ViewGroup.LayoutParams.MATCH_PARENT, dp(48))
        ai.setOnClickListener { runOcr(item) }
        body.addView(ai)
        val bar = row(); bar.setPadding(0, dp(14), 0, 0)
        fun act(res: Int, label: String, fn: () -> Unit): LinearLayout {
            val c = col(); c.gravity = Gravity.CENTER_HORIZONTAL
            c.layoutParams = lp(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
            val g = icon(res, 24, Color.WHITE)
            val l = text(label, 12f, Color.WHITE); l.gravity = Gravity.CENTER
            c.addView(g); c.addView(l); c.setOnClickListener { fn() }
            return c
        }
        bar.addView(act(R.drawable.ic_plus, "Add") { pendingAppendDir = item.dir; scanModeSheet() })
        bar.addView(act(R.drawable.ic_edit, "Edit") { editPage(item, page) })
        bar.addView(act(R.drawable.ic_share, "Share") { shareSheet(item) })
        bar.addView(act(R.drawable.ic_word, "To Word") { ocrToWord(item) })
        bar.addView(act(R.drawable.ic_pen, "Sign") { fillSign(item) })
        body.addView(bar)
        setContentView(darkRoot("Files", body, fab = false, nav = false))
    }

    private fun loadItem(dir: File): ScanItem? = loadScans().firstOrNull { it.dir == dir }

    // ---------- Edit page (video filter screen hubhu) ----------
    private fun editPage(item: ScanItem, page: Int) {
        screen = "edit"
        var filter = "Enhance"
        var compare = false
        val origFile = File(item.dir, "page_${page}_orig.jpg")
        val pageFile = File(item.dir, "page_$page.jpg")
        if (!origFile.exists() && pageFile.exists()) pageFile.copyTo(origFile)
        val body = col(); body.setPadding(dp(12), dp(10), dp(12), dp(16))
        val top = row()
        val back = text("←", 24f, Color.WHITE, true)
        back.setOnClickListener { showDoc(loadItem(item.dir) ?: item) }
        top.addView(back)
        val title = text(item.name, 15f, Color.WHITE, true)
        title.maxLines = 1; title.ellipsize = android.text.TextUtils.TruncateAt.END
        title.layoutParams = lp(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f).apply { leftMargin = dp(10) }
        title.setOnClickListener { rename(item) { editPage(loadItem(item.dir) ?: item, page) } }
        top.addView(title)
        val add = text("Add", 15f, teal, true)
        add.setOnClickListener { pendingAppendDir = item.dir; scanModeSheet() }
        top.addView(add)
        body.addView(top)

        val preview = ImageView(this)
        preview.scaleType = ImageView.ScaleType.FIT_CENTER
        preview.layoutParams = lp(ViewGroup.LayoutParams.MATCH_PARENT, dp(430)).apply {
            topMargin = dp(12)
        }
        preview.setBackgroundColor(Color.BLACK)
        body.addView(preview)
        fun renderPreview() {
            val src = decodeSampled(if (origFile.exists()) origFile else pageFile, 1400) ?: return
            preview.setImageBitmap(if (compare || filter == "Original") src else applyFilter(src, filter))
        }
        renderPreview()

        val pager = row(); pager.gravity = Gravity.CENTER
        pager.setPadding(0, dp(10), 0, dp(6))
        val prev = text("◀", 16f, if (page > 1) Color.WHITE else greyTxt, true)
        prev.setOnClickListener { if (page > 1) editPage(item, page - 1) }
        val count = text("  $page/${item.pages}  ", 14f, Color.WHITE)
        val next = text("▶", 16f, if (page < item.pages) Color.WHITE else greyTxt, true)
        next.setOnClickListener { if (page < item.pages) editPage(item, page + 1) }
        val pagerPill = row(prev, count, next)
        pagerPill.background = bg(darkCard, 999)
        pagerPill.setPadding(dp(14), dp(6), dp(14), dp(6))
        pager.addView(pagerPill)
        val cmp = pill("Compare", false, dark = true); cmp.textSize = 13f
        cmp.layoutParams = lp(ViewGroup.LayoutParams.WRAP_CONTENT, dp(38)).apply { leftMargin = dp(10) }
        cmp.setOnClickListener { compare = !compare; renderPreview() }
        pager.addView(cmp)
        body.addView(pager)

        // filter strip
        val filters = listOf("Original", "Lighten", "Enhance", "✦ Magic Pro", "No Watermark", "No Shadow", "No Handwriting", "B&W", "Eco")
        val strip = HorizontalScrollView(this); strip.isHorizontalScrollBarEnabled = false
        val stripRow = row()
        val filterViews = mutableListOf<Pair<String, LinearLayout>>()
        filters.forEach { name ->
            val c = col(); c.gravity = Gravity.CENTER_HORIZONTAL
            c.setPadding(dp(4), dp(4), dp(4), dp(4))
            c.layoutParams = lp(dp(76), ViewGroup.LayoutParams.WRAP_CONTENT).apply { rightMargin = dp(6) }
            val t = ImageView(this); t.scaleType = ImageView.ScaleType.CENTER_CROP
            t.layoutParams = lp(dp(68), dp(84))
            decodeSampled(if (origFile.exists()) origFile else pageFile, 220)?.let { sb ->
                t.setImageBitmap(if (name == "Original") sb else applyFilter(sb, name)) }
            c.addView(t)
            val l = text(name, 12f, Color.WHITE)
            l.gravity = Gravity.CENTER; l.maxLines = 1
            l.setPadding(0, dp(4), 0, dp(4))
            l.layoutParams = matchWrap()
            c.addView(l)
            c.setOnClickListener {
                filter = name; compare = false
                cmp.visibility = if (name == "Original") View.GONE else View.VISIBLE
                filterViews.forEach { (n, v) ->
                    v.background = if (n == name) bg(darkCard, 8, teal) else bg(darkPanel, 8)
                    (v.getChildAt(1) as TextView).setTextColor(if (n == name) teal else Color.WHITE)
                }
                renderPreview()
            }
            c.background = if (name == filter) bg(darkCard, 8, teal) else bg(darkPanel, 8)
            filterViews.add(name to c)
            stripRow.addView(c)
        }
        strip.addView(stripRow)
        body.addView(strip)

        // toolbar + green check
        val tools = HorizontalScrollView(this); tools.isHorizontalScrollBarEnabled = false
        val toolRow = row(); toolRow.setPadding(0, dp(12), 0, 0)
        fun tool(res: Int, label: String, fn: () -> Unit): LinearLayout {
            val c = col(); c.gravity = Gravity.CENTER_HORIZONTAL
            c.layoutParams = lp(dp(72), ViewGroup.LayoutParams.WRAP_CONTENT)
            val g = icon(res, 26, Color.WHITE)
            val l = text(label, 12f, Color.WHITE); l.gravity = Gravity.CENTER; l.maxLines = 2
            c.addView(g); c.addView(l); c.setOnClickListener { fn() }
            return c
        }
        toolRow.addView(tool(R.drawable.ic_camera, "Retake") {
            retakeTarget = item to page
            setBatchMode(false)
            showCamera("Scan")
        })
        toolRow.addView(tool(R.drawable.ic_rotate_left, "Left") { rotateSinglePage(item, page) { editPage(loadItem(item.dir) ?: item, page) } })
        toolRow.addView(tool(R.drawable.ic_crop, "Crop") { cropScreen(item, page) })
        toolRow.addView(tool(R.drawable.ic_text, "Extract Text") { runOcr(item) })
        tools.addView(toolRow)
        val barRow = row(); barRow.gravity = Gravity.CENTER_VERTICAL
        tools.layoutParams = lp(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
        barRow.addView(tools)
        val check = Button(this); check.text = "✓"; check.textSize = 24f; check.isAllCaps = false
        check.setTextColor(Color.WHITE); check.background = bg(teal, 14)
        check.layoutParams = lp(dp(76), dp(56)).apply { leftMargin = dp(8) }
        check.setOnClickListener {
            toast("Save hochhe...")
            Thread {
                try {
                    PageEngine.init()
                    for (pg in 1..item.pages) {
                        val pf = File(item.dir, "page_$pg.jpg")
                        val of = File(item.dir, "page_${pg}_orig.jpg")
                        if (!of.exists() && pf.exists()) pf.copyTo(of)
                        val src = BitmapFactory.decodeFile(
                            (if (of.exists()) of else pf).absolutePath) ?: continue
                        val out = applyFilter(src, filter)
                        FileOutputStream(pf).use { out.compress(Bitmap.CompressFormat.JPEG, 94, it) }
                        if (out !== src) out.recycle(); src.recycle()
                    }
                    rebuildPdf(item)
                    runOnUiThread { showDoc(loadItem(item.dir) ?: item) }
                } catch (e: Exception) {
                    runOnUiThread { toast("Fail: ${e.message}") }
                }
            }.start()
        }
        barRow.addView(check)
        body.addView(barRow)
        setContentView(darkRoot("Files", body, fab = false, nav = false))
    }


    private fun contentBounds(src: Bitmap): IntArray {
        // Auto crop: non-white content bounding box (sampled), percent margins
        val step = max(1, src.width / 200)
        var minX = src.width; var minY = src.height; var maxX = 0; var maxY = 0
        var y = 0
        while (y < src.height) {
            var x = 0
            while (x < src.width) {
                val px = src.getPixel(x, y)
                val lum = (Color.red(px) + Color.green(px) + Color.blue(px)) / 3
                if (lum < 200) {
                    if (x < minX) minX = x
                    if (x > maxX) maxX = x
                    if (y < minY) minY = y
                    if (y > maxY) maxY = y
                }
                x += step
            }
            y += step
        }
        if (maxX <= minX || maxY <= minY) return intArrayOf(0, 0, 0, 0)
        val padX = src.width / 50; val padY = src.height / 50
        minX = max(0, minX - padX); minY = max(0, minY - padY)
        maxX = min(src.width, maxX + padX); maxY = min(src.height, maxY + padY)
        return intArrayOf(
            (minX * 100 / src.width).coerceIn(0, 45),
            (minY * 100 / src.height).coerceIn(0, 45),
            ((src.width - maxX) * 100 / src.width).coerceIn(0, 45),
            ((src.height - maxY) * 100 / src.height).coerceIn(0, 45)
        )
    }
    private fun applyFilter(src: Bitmap, name: String): Bitmap {
        if (PageEngine.init()) {
            when (name) {
                "Enhance" -> return PageEngine.enhance(src, strong = false)
                "✦ Magic Pro" -> return PageEngine.enhance(src, strong = true)
                "B&W" -> return PageEngine.blackWhite(src)
                "No Shadow" -> return PageEngine.enhance(src, strong = false)
            }
        }
        val out = Bitmap.createBitmap(src.width, src.height, Bitmap.Config.ARGB_8888)
        val canvas = Canvas(out)
        val paint = Paint()
        val cm = ColorMatrix()
        when (name) {
            "Lighten" -> cm.set(floatArrayOf(
                1.15f, 0f, 0f, 0f, 28f, 0f, 1.15f, 0f, 0f, 28f,
                0f, 0f, 1.15f, 0f, 28f, 0f, 0f, 0f, 1f, 0f))
            "Enhance" -> {
                cm.setSaturation(0.15f)
                val c = ColorMatrix(floatArrayOf(
                    1.45f, 0f, 0f, 0f, -58f, 0f, 1.45f, 0f, 0f, -58f,
                    0f, 0f, 1.45f, 0f, -58f, 0f, 0f, 0f, 1f, 0f))
                cm.postConcat(c)
            }
            "✦ Magic Pro" -> {
                cm.setSaturation(0.35f)
                val c = ColorMatrix(floatArrayOf(
                    1.65f, 0f, 0f, 0f, -82f, 0f, 1.65f, 0f, 0f, -82f,
                    0f, 0f, 1.65f, 0f, -82f, 0f, 0f, 0f, 1f, 0f))
                cm.postConcat(c)
            }
            "No Watermark" -> {
                cm.setSaturation(0.45f)
                val c = ColorMatrix(floatArrayOf(
                    1.35f, 0f, 0f, 0f, -18f, 0f, 1.35f, 0f, 0f, -18f,
                    0f, 0f, 1.35f, 0f, -18f, 0f, 0f, 0f, 1f, 0f))
                cm.postConcat(c)
            }
            "No Handwriting" -> {
                cm.setSaturation(0.2f)
                val c = ColorMatrix(floatArrayOf(
                    1.9f, 0f, 0f, 0f, -105f, 0f, 1.9f, 0f, 0f, -105f,
                    0f, 0f, 1.9f, 0f, -105f, 0f, 0f, 0f, 1f, 0f))
                cm.postConcat(c)
            }
            "No Shadow" -> cm.set(floatArrayOf(
                1.3f, 0f, 0f, 0f, 18f, 0f, 1.3f, 0f, 0f, 18f,
                0f, 0f, 1.3f, 0f, 18f, 0f, 0f, 0f, 1f, 0f))
            "B&W" -> {
                cm.setSaturation(0f)
                val c = ColorMatrix(floatArrayOf(
                    1.7f, 0f, 0f, 0f, -90f, 0f, 1.7f, 0f, 0f, -90f,
                    0f, 0f, 1.7f, 0f, -90f, 0f, 0f, 0f, 1f, 0f))
                cm.postConcat(c)
            }
            "Eco" -> { cm.setSaturation(0f); val c = ColorMatrix(floatArrayOf(1.2f,0f,0f,0f,20f, 0f,1.2f,0f,0f,20f, 0f,0f,1.2f,0f,20f, 0f,0f,0f,1f,0f)); cm.postConcat(c) }
            else -> {}
        }
        paint.colorFilter = ColorMatrixColorFilter(cm)
        canvas.drawBitmap(src, 0f, 0f, paint)
        return out
    }

    // ---------- MERGE serial screen ----------
    private fun showMerge() {
        screen = "merge"
        val body = col(); body.setPadding(dp(16), dp(14), dp(16), dp(20))
        val top = row()
        val back = text("←", 24f, Color.WHITE, true); back.setOnClickListener { showTools() }
        top.addView(back)
        top.addView(text("  Merge PDF", 20f, Color.WHITE, true))
        body.addView(top)
        body.addView(text("Serial onujayi merge hobe: 1 → 2 → 3. Serial badge-e chap dile serial set kora jabe.",
            13f, greyTxt).apply { setPadding(0, dp(8), 0, dp(12)) })
        val addRow = row()
        val addScan = pill("+ Add Scan", true); addScan.textSize = 13f
        addScan.layoutParams = lp(0, dp(46), 1f).apply { rightMargin = dp(8) }
        addScan.setOnClickListener {
            val items = loadScans().filter { s -> mergeQueue.none { it.dir == s.dir } }
            if (items.isEmpty()) { toast("Add korar moto scan nai"); return@setOnClickListener }
            AlertDialog.Builder(this).setTitle("Serial ${mergeQueue.size + 1} hisebe add koro")
                .setItems(items.map { "${it.name} (${it.pages} page)" }.toTypedArray()) { _, w ->
                    mergeQueue.add(items[w]); showMerge()
                }.show()
        }
        val addPdf = pill("+ Upload PDF", false, dark = true); addPdf.textSize = 13f
        addPdf.layoutParams = lp(0, dp(46), 1f)
        addPdf.setOnClickListener { pickPdfImport { item -> mergeQueue.add(item); showMerge() } }
        addRow.addView(addScan); addRow.addView(addPdf)
        body.addView(addRow)

        if (mergeQueue.isEmpty()) {
            body.addView(text("Ekhono kichu add hoy nai. Serially ekta ekta kore add koro.",
                14f, greyTxt).apply { setPadding(0, dp(20), 0, dp(20)) })
        }
        mergeQueue.forEachIndexed { idx, item ->
            val r = row()
            r.background = bg(darkPanel, 12)
            r.setPadding(dp(10), dp(10), dp(10), dp(10))
            r.layoutParams = matchWrap().apply { topMargin = dp(10) }
            val badge = text("${idx + 1}", 16f, Color.WHITE, true)
            badge.gravity = Gravity.CENTER; badge.background = bg(teal, 999)
            badge.layoutParams = lp(dp(36), dp(36)).apply { rightMargin = dp(10) }
            badge.setOnClickListener {
                val input = EditText(this); input.inputType = InputType.TYPE_CLASS_NUMBER
                input.setText("${idx + 1}")
                AlertDialog.Builder(this).setTitle("Serial set koro (1-${mergeQueue.size})")
                    .setView(input)
                    .setPositiveButton("Set") { _, _ ->
                        val target = input.text.toString().toIntOrNull()
                        if (target == null || target < 1 || target > mergeQueue.size) {
                            toast("1 theke ${mergeQueue.size} er moddhe dao")
                        } else {
                            val moved = mergeQueue.removeAt(idx)
                            mergeQueue.add(target - 1, moved); showMerge()
                        }
                    }.setNegativeButton("Cancel", null).show()
            }
            r.addView(badge)
            val t = thumb(File(item.dir, "page_1.jpg"), 40, 52)
            t.layoutParams = lp(dp(40), dp(52)).apply { rightMargin = dp(10) }
            r.addView(t)
            val c = col(); c.layoutParams = lp(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
            val nm = text(item.name, 14f, Color.WHITE, true)
            nm.maxLines = 1; nm.ellipsize = android.text.TextUtils.TruncateAt.END
            c.addView(nm)
            c.addView(text("${item.pages} page · ${item.sizeKb} KB", 12f, greyTxt))
            r.addView(c)
            fun mini(label: String, enabled: Boolean, fn: () -> Unit): TextView {
                val b = text(label, 18f, if (enabled) Color.WHITE else greyTxt, true)
                b.setPadding(dp(7), dp(6), dp(7), dp(6))
                if (enabled) b.setOnClickListener { fn() }
                return b
            }
            r.addView(mini("↑", idx > 0) {
                val tmp = mergeQueue[idx - 1]; mergeQueue[idx - 1] = mergeQueue[idx]
                mergeQueue[idx] = tmp; showMerge()
            })
            r.addView(mini("↓", idx < mergeQueue.size - 1) {
                val tmp = mergeQueue[idx + 1]; mergeQueue[idx + 1] = mergeQueue[idx]
                mergeQueue[idx] = tmp; showMerge()
            })
            r.addView(mini("✕", true) { mergeQueue.removeAt(idx); showMerge() })
            body.addView(r)
        }
        val totalPages = mergeQueue.sumOf { it.pages }
        body.addView(text("${mergeQueue.size} file · mot $totalPages page", 13f, greyTxt)
            .apply { setPadding(0, dp(14), 0, dp(10)) })
        val mergeBtn = pill("Merge (${mergeQueue.size} file)", mergeQueue.size >= 2, dark = true)
        mergeBtn.layoutParams = lp(ViewGroup.LayoutParams.MATCH_PARENT, dp(54))
        mergeBtn.isEnabled = mergeQueue.size >= 2
        mergeBtn.setOnClickListener {
            val chosen = mergeQueue.toList()
            mergeScans(chosen)
        }
        body.addView(mergeBtn)
        setContentView(darkRoot("Tools", body, fab = false))
    }

    private fun mergeScans(chosen: List<ScanItem>) {
        toast("Serial onujayi merge hochhe...")
        Thread {
            try {
                val dir = newScanDir(); var n = 0
                chosen.forEach { item ->
                    for (i in 1..item.pages) {
                        val src = File(item.dir, "page_$i.jpg")
                        if (src.exists()) { n++; src.copyTo(File(dir, "page_$n.jpg"), overwrite = true) }
                    }
                }
                if (n == 0) throw IllegalStateException("Page pawa jay nai")
                val pdfFile = File(dir, "doc.pdf")
                buildPdfFromPages(dir, n, pdfFile)
                val name = "Merged PDF " + SimpleDateFormat("dd MMM yyyy, hh:mm a", Locale.US).format(Date())
                saveToMediaStore(pdfFile, "$name.pdf", "application/pdf", "Documents/ATLAS Scanner")
                writeMeta(dir, name, n)
                runOnUiThread {
                    mergeQueue.clear()
                    toast("Merge save hoise ($n page)")
                    loadItem(dir)?.let { showDoc(it) } ?: showHome()
                }
            } catch (e: Exception) {
                runOnUiThread { toast("Merge fail: ${e.message}") }
            }
        }.start()
    }

    // ---------- WATERMARK live preview ----------
    private fun watermarkScreen(item: ScanItem) {
        screen = "watermark"
        var color = prefs().getInt("wm_color", green)
        var opacity = prefs().getInt("wm_opacity", 28)
        var position = prefs().getString("wm_position", "Diagonal") ?: "Diagonal"
        var sizePct = prefs().getInt("wm_size", 100)
        val body = col(); body.setPadding(dp(16), dp(14), dp(16), dp(20))
        val top = row()
        val back = text("←", 24f, Color.WHITE, true)
        back.setOnClickListener { showDoc(loadItem(item.dir) ?: item) }
        top.addView(back); top.addView(text("  Watermark", 20f, Color.WHITE, true))
        body.addView(top)

        val frame = FrameLayout(this)
        frame.layoutParams = lp(ViewGroup.LayoutParams.MATCH_PARENT, dp(380)).apply { topMargin = dp(14) }
        frame.setBackgroundColor(Color.BLACK)
        val preview = ImageView(this); preview.scaleType = ImageView.ScaleType.FIT_CENTER
        decodeSampled(File(item.dir, "page_1.jpg"), 900)?.let { preview.setImageBitmap(it) }
        frame.addView(preview, FrameLayout.LayoutParams(
            ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT))
        val overlay = text("", 34f, color, true); overlay.gravity = Gravity.CENTER
        frame.addView(overlay, FrameLayout.LayoutParams(
            ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT, Gravity.CENTER))
        body.addView(frame)
        body.addView(text("Live preview — Page 1 · sob page-e bosbe", 12f, greyTxt)
            .apply { setPadding(0, dp(6), 0, dp(10)) })

        val input = EditText(this)
        input.hint = "Watermark text (jemon: ATLAS)"
        input.setText(prefs().getString("wm_text", "ATLAS"))
        input.setTextColor(Color.WHITE); input.setHintTextColor(greyTxt)
        input.background = bg(darkPanel, 10); input.setPadding(dp(14), dp(12), dp(14), dp(12))
        body.addView(input)

        fun refreshOverlay() {
            overlay.text = input.text.toString()
            overlay.setTextColor(color); overlay.alpha = opacity / 100f
            overlay.textSize = 34f * sizePct / 100f
            overlay.rotation = if (position == "Diagonal") -30f else 0f
            val gravity = when (position) {
                "Top" -> Gravity.TOP or Gravity.CENTER_HORIZONTAL
                "Bottom" -> Gravity.BOTTOM or Gravity.CENTER_HORIZONTAL
                "Top-Left" -> Gravity.TOP or Gravity.START
                "Bottom-Right" -> Gravity.BOTTOM or Gravity.END
                else -> Gravity.CENTER
            }
            val flp = FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT, gravity)
            flp.setMargins(dp(16), dp(16), dp(16), dp(16))
            overlay.layoutParams = flp
        }
        input.addTextChangedListener(object : TextWatcher {
            override fun afterTextChanged(s: Editable?) { refreshOverlay() }
            override fun beforeTextChanged(s: CharSequence?, a: Int, b: Int, c: Int) {}
            override fun onTextChanged(s: CharSequence?, a: Int, b: Int, c: Int) {}
        })

        body.addView(text("Color", 14f, Color.WHITE, true).apply { setPadding(0, dp(16), 0, dp(8)) })
        val swatches = listOf(green, ink, Color.parseColor("#64748B"), Color.parseColor("#DC2626"),
            Color.parseColor("#2563EB"), Color.parseColor("#D97706"), Color.WHITE, maroon)
        val swRow = row()
        swatches.forEach { c ->
            val sw = View(this)
            sw.background = bg(c, 999, if (c == color) teal else Color.parseColor("#48484A"))
            sw.layoutParams = lp(dp(38), dp(38)).apply { rightMargin = dp(10) }
            sw.setOnClickListener { color = c; watermarkScreenKeep(item, input.text.toString(), color, opacity, position, sizePct) }
            swRow.addView(sw)
        }
        body.addView(swRow)

        val opLabel = text("Intensity (opacity) $opacity%", 14f, Color.WHITE, true)
        opLabel.setPadding(0, dp(18), 0, dp(4)); body.addView(opLabel)
        val opSeek = SeekBar(this); opSeek.max = 80; opSeek.progress = opacity
        opSeek.setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
            override fun onProgressChanged(sb: SeekBar?, p: Int, fromUser: Boolean) {
                opacity = max(5, p); opLabel.text = "Intensity (opacity) $opacity%"; refreshOverlay()
            }
            override fun onStartTrackingTouch(sb: SeekBar?) {}
            override fun onStopTrackingTouch(sb: SeekBar?) {}
        })
        body.addView(opSeek)

        val sizeLabel = text("Size $sizePct%", 14f, Color.WHITE, true)
        sizeLabel.setPadding(0, dp(12), 0, dp(4)); body.addView(sizeLabel)
        val sizeSeek = SeekBar(this); sizeSeek.max = 200; sizeSeek.progress = sizePct
        sizeSeek.setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
            override fun onProgressChanged(sb: SeekBar?, p: Int, fromUser: Boolean) {
                sizePct = max(30, p); sizeLabel.text = "Size $sizePct%"; refreshOverlay()
            }
            override fun onStartTrackingTouch(sb: SeekBar?) {}
            override fun onStopTrackingTouch(sb: SeekBar?) {}
        })
        body.addView(sizeSeek)

        body.addView(text("Position", 14f, Color.WHITE, true).apply { setPadding(0, dp(16), 0, dp(8)) })
        listOf("Diagonal", "Center", "Top", "Bottom", "Top-Left", "Bottom-Right").chunked(3).forEach { chunk ->
            val r = row()
            chunk.forEach { pos ->
                val b = pill(pos, pos == position, dark = true); b.textSize = 13f
                b.layoutParams = lp(0, dp(44), 1f).apply { rightMargin = dp(8); bottomMargin = dp(8) }
                b.setOnClickListener {
                    position = pos
                    watermarkScreenKeep(item, input.text.toString(), color, opacity, position, sizePct)
                }
                r.addView(b)
            }
            body.addView(r)
        }
        body.addView(text("Original page-er upor-ei bosbe, pore sorano jabe na.", 12f, greyTxt))
        val apply = pill("Watermark Bosao", true)
        apply.layoutParams = lp(ViewGroup.LayoutParams.MATCH_PARENT, dp(54)).apply { topMargin = dp(14) }
        apply.setOnClickListener {
            val txt = input.text.toString().trim()
            if (txt.isEmpty()) { toast("Watermark text dao"); return@setOnClickListener }
            prefs().edit().putString("wm_text", txt).putInt("wm_color", color)
                .putInt("wm_opacity", opacity).putString("wm_position", position)
                .putInt("wm_size", sizePct).apply()
            applyWatermark(item, txt, color, opacity, position, sizePct)
        }
        body.addView(apply)
        refreshOverlay()
        setContentView(darkRoot("Tools", body, fab = false))
    }
    private fun watermarkScreenKeep(item: ScanItem, txt: String, color: Int, opacity: Int,
                                    position: String, sizePct: Int) {
        prefs().edit().putString("wm_text", txt).putInt("wm_color", color)
            .putInt("wm_opacity", opacity).putString("wm_position", position)
            .putInt("wm_size", sizePct).apply()
        watermarkScreen(item)
    }
    private fun drawWatermark(canvas: Canvas, w: Int, h: Int, txt: String, color: Int,
                              opacity: Int, position: String, sizePct: Int) {
        val paint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            this.color = Color.argb(opacity * 255 / 100, Color.red(color), Color.green(color), Color.blue(color))
            textSize = w / 8f * sizePct / 100f
            typeface = Typeface.DEFAULT_BOLD
            textAlign = Paint.Align.CENTER
        }
        val measured = paint.measureText(txt)
        if (measured > w * 0.9f) paint.textSize *= (w * 0.9f / measured)
        val tw = paint.measureText(txt)
        val th = paint.textSize
        val m = w * 0.05f
        val (cx, cy) = when (position) {
            "Top" -> w / 2f to (m + th / 2)
            "Bottom" -> w / 2f to (h - m - th / 2)
            "Top-Left" -> (m + tw / 2) to (m + th / 2)
            "Bottom-Right" -> (w - m - tw / 2) to (h - m - th / 2)
            else -> w / 2f to h / 2f
        }
        val baseline = cy - (paint.ascent() + paint.descent()) / 2
        canvas.save()
        if (position == "Diagonal") canvas.rotate(-30f, cx, cy)
        canvas.drawText(txt, cx, baseline, paint)
        canvas.restore()
    }
    private fun applyWatermark(item: ScanItem, txt: String, color: Int, opacity: Int,
                               position: String, sizePct: Int) {
        toast("Watermark bosachhe...")
        Thread {
            try {
                val dir = newScanDir()
                for (i in 1..item.pages) {
                    val srcF = File(item.dir, "page_$i.jpg")
                    if (srcF.exists()) srcF.copyTo(File(dir, "page_$i.jpg"), overwrite = true)
                }
                for (i in 1..item.pages) {
                    val f = File(dir, "page_$i.jpg")
                    if (!f.exists()) continue
                    val src = BitmapFactory.decodeFile(f.absolutePath) ?: continue
                    val bmp = src.copy(Bitmap.Config.ARGB_8888, true); src.recycle()
                    drawWatermark(Canvas(bmp), bmp.width, bmp.height, txt, color, opacity, position, sizePct)
                    FileOutputStream(f).use { bmp.compress(Bitmap.CompressFormat.JPEG, 92, it) }
                    bmp.recycle()
                }
                val copyItem = ScanItem(dir, item.name + " (Watermark)", item.pages, System.currentTimeMillis(), 0)
                rebuildPdf(copyItem)
                writeMeta(dir, copyItem.name, item.pages)
                runOnUiThread { toast("Watermark copy save hoise, original thik ache")
                    loadItem(dir)?.let { showDoc(it) } ?: showDoc(item) }
            } catch (e: Exception) {
                runOnUiThread { toast("Watermark fail: ${e.message}") }
            }
        }.start()
    }

    // ---------- Page select: Delete / Split / Extract ----------
    private fun pageSelect(item: ScanItem, mode: String) {
        screen = "pageselect"
        val selected = mutableSetOf<Int>()
        val title = when (mode) { "delete" -> "Delete Pages"; "split" -> "Split PDF"; else -> "Extract Pages" }
        val body = col(); body.setPadding(dp(16), dp(14), dp(16), dp(20))
        val top = row()
        val back = text("←", 24f, Color.WHITE, true)
        back.setOnClickListener { showDoc(loadItem(item.dir) ?: item) }
        top.addView(back); top.addView(text("  $title", 20f, Color.WHITE, true))
        body.addView(top)
        body.addView(text("Page select koro — ${item.name}", 13f, greyTxt)
            .apply { setPadding(0, dp(8), 0, dp(12)) })
        val cells = mutableListOf<View>()
        for (i in 1..item.pages) {
            val c = col(); c.gravity = Gravity.CENTER_HORIZONTAL
            c.setPadding(dp(6), dp(6), dp(6), dp(6))
            c.background = bg(darkPanel, 10)
            c.addView(thumb(File(item.dir, "page_$i.jpg"), 130, 170))
            val label = text("☐ Page $i", 13f, Color.WHITE, true)
            label.gravity = Gravity.CENTER; label.setPadding(0, dp(6), 0, dp(4))
            c.addView(label)
            c.setOnClickListener {
                if (selected.contains(i)) selected.remove(i) else selected.add(i)
                label.text = "${if (selected.contains(i)) "☑" else "☐"} Page $i"
                label.setTextColor(if (selected.contains(i)) teal else Color.WHITE)
                c.background = bg(darkPanel, 10, if (selected.contains(i)) teal else null)
            }
            cells.add(c)
        }
        cells.chunked(2).forEach { chunk ->
            val r = row(); r.gravity = Gravity.TOP
            chunk.forEach { cell ->
                cell.layoutParams = lp(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f).apply {
                    leftMargin = dp(5); rightMargin = dp(5); bottomMargin = dp(10)
                }
                r.addView(cell)
            }
            if (chunk.size == 1) r.addView(View(this).apply { layoutParams = lp(0, 1, 1f) })
            body.addView(r)
        }
        val actionLabel = when (mode) {
            "delete" -> "Selected Page Delete Koro"
            "split" -> "Split Koro (selected + baki)"
            else -> "Extract Koro (notun PDF)"
        }
        val btn = pill(actionLabel, true)
        btn.layoutParams = lp(ViewGroup.LayoutParams.MATCH_PARENT, dp(54))
        btn.setOnClickListener {
            if (selected.isEmpty()) { toast("Age page select koro"); return@setOnClickListener }
            when (mode) {
                "delete" -> {
                    if (selected.size >= item.pages) { toast("Sob page delete kora jabe na"); return@setOnClickListener }
                    AlertDialog.Builder(this).setTitle("${selected.size} page delete hobe?")
                        .setPositiveButton("Delete") { _, _ ->
                            val order = (1..item.pages).filter { !selected.contains(it) }
                            Thread {
                                rewritePages(item, order)
                                runOnUiThread { toast("Delete hoise"); showDoc(loadItem(item.dir) ?: item) }
                            }.start()
                        }.setNegativeButton("Cancel", null).show()
                }
                "extract" -> extractPages(item, selected.sorted(), "Extracted")
                "split" -> {
                    val rest = (1..item.pages).filter { !selected.contains(it) }
                    if (rest.isEmpty()) { toast("Split-er jonno baki page-o lagbe"); return@setOnClickListener }
                    extractPages(item, selected.sorted(), "Part 1") {
                        extractPages(item, rest, "Part 2")
                    }
                }
            }
        }
        body.addView(btn)
        setContentView(darkRoot("Tools", body, fab = false))
    }
    private fun extractPages(item: ScanItem, pages: List<Int>, suffix: String, done: (() -> Unit)? = null) {
        Thread {
            try {
                val dir = newScanDir()
                pages.forEachIndexed { idx, p ->
                    File(item.dir, "page_$p.jpg").copyTo(File(dir, "page_${idx + 1}.jpg"), overwrite = true)
                }
                val pdfFile = File(dir, "doc.pdf")
                buildPdfFromPages(dir, pages.size, pdfFile)
                val name = "${item.name} - $suffix"
                saveToMediaStore(pdfFile, "$name.pdf", "application/pdf", "Documents/ATLAS Scanner")
                writeMeta(dir, name, pages.size)
                runOnUiThread {
                    toast("Save hoise: $name (${pages.size} page)")
                    if (done != null) done() else loadItem(dir)?.let { showDoc(it) } ?: showHome()
                }
            } catch (e: Exception) {
                runOnUiThread { toast("Fail: ${e.message}") }
            }
        }.start()
    }

    // ---------- Page Manager ----------
    private fun pageManager(item: ScanItem) {
        screen = "pagemanager"
        val current = loadItem(item.dir) ?: item
        val body = col(); body.setPadding(dp(16), dp(14), dp(16), dp(20))
        val top = row()
        val back = text("←", 24f, Color.WHITE, true)
        back.setOnClickListener { showDoc(current) }
        top.addView(back); top.addView(text("  Page Manager", 20f, Color.WHITE, true))
        body.addView(top)
        body.addView(text("${current.name} · ${current.pages} page · serial onujayi sajao", 13f, greyTxt)
            .apply { setPadding(0, dp(8), 0, dp(12)) })
        for (i in 1..current.pages) {
            val r = row()
            r.background = bg(darkPanel, 12); r.setPadding(dp(10), dp(8), dp(10), dp(8))
            r.layoutParams = matchWrap().apply { bottomMargin = dp(8) }
            val badge = text("$i", 15f, Color.WHITE, true)
            badge.gravity = Gravity.CENTER; badge.background = bg(teal, 999)
            badge.layoutParams = lp(dp(34), dp(34)).apply { rightMargin = dp(10) }
            r.addView(badge)
            val t = thumb(File(current.dir, "page_$i.jpg"), 40, 52)
            t.layoutParams = lp(dp(40), dp(52)).apply { rightMargin = dp(10) }
            r.addView(t)
            val lbl = text("Page $i", 15f, Color.WHITE, true)
            lbl.layoutParams = lp(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
            r.addView(lbl)
            fun mini(label: String, fn: () -> Unit): TextView {
                val b = text(label, 18f, Color.WHITE, true)
                b.setPadding(dp(7), dp(6), dp(7), dp(6)); b.setOnClickListener { fn() }
                return b
            }
            if (i > 1) r.addView(mini("↑") {
                val order = (1..current.pages).toMutableList()
                val tmp = order[i - 2]; order[i - 2] = order[i - 1]; order[i - 1] = tmp
                Thread { rewritePages(current, order); runOnUiThread { pageManager(current) } }.start()
            })
            if (i < current.pages) r.addView(mini("↓") {
                val order = (1..current.pages).toMutableList()
                val tmp = order[i]; order[i] = order[i - 1]; order[i - 1] = tmp
                Thread { rewritePages(current, order); runOnUiThread { pageManager(current) } }.start()
            })
            r.addView(mini("⟳") { rotateSinglePage(current, i) { pageManager(current) } })
            if (current.pages > 1) r.addView(mini("✕") {
                AlertDialog.Builder(this).setTitle("Page $i delete hobe?")
                    .setPositiveButton("Delete") { _, _ ->
                        val order = (1..current.pages).filter { it != i }
                        Thread { rewritePages(current, order); runOnUiThread { pageManager(current) } }.start()
                    }.setNegativeButton("Cancel", null).show()
            })
            body.addView(r)
        }
        setContentView(darkRoot("Tools", body, fab = false))
    }
    private fun rotateSinglePage(item: ScanItem, page: Int, done: () -> Unit) {
        Thread {
            try {
                val f = File(item.dir, "page_$page.jpg")
                val bmp = BitmapFactory.decodeFile(f.absolutePath) ?: throw IllegalStateException("Page nai")
                val matrix = Matrix().apply { postRotate(-90f) }
                val rotated = Bitmap.createBitmap(bmp, 0, 0, bmp.width, bmp.height, matrix, true)
                FileOutputStream(f).use { rotated.compress(Bitmap.CompressFormat.JPEG, 92, it) }
                val of = File(item.dir, "page_${page}_orig.jpg")
                if (of.exists()) {
                    val ob = BitmapFactory.decodeFile(of.absolutePath)
                    if (ob != null) {
                        val orot = Bitmap.createBitmap(ob, 0, 0, ob.width, ob.height, matrix, true)
                        FileOutputStream(of).use { orot.compress(Bitmap.CompressFormat.JPEG, 92, it) }
                        ob.recycle(); orot.recycle()
                    }
                }
                bmp.recycle(); rotated.recycle()
                rebuildPdf(item)
                runOnUiThread { toast("Page $page rotate hoise"); done() }
            } catch (e: Exception) {
                runOnUiThread { toast("Fail: ${e.message}") }
            }
        }.start()
    }

    // ---------- Crop ----------
    private fun cropScreen(item: ScanItem, page: Int) {
        screen = "crop"
        var left = 0; var topP = 0; var right = 0; var bottom = 0; var angle = 0
        val body = col(); body.setPadding(dp(16), dp(14), dp(16), dp(20))
        val top = row()
        val back = text("←", 24f, Color.WHITE, true)
        back.setOnClickListener { editPage(loadItem(item.dir) ?: item, page) }
        top.addView(back); top.addView(text("  Crop — Page $page", 20f, Color.WHITE, true))
        body.addView(top)
        val preview = ImageView(this); preview.scaleType = ImageView.ScaleType.FIT_CENTER
        preview.layoutParams = lp(ViewGroup.LayoutParams.MATCH_PARENT, dp(400)).apply { topMargin = dp(12) }
        preview.setBackgroundColor(Color.BLACK)
        body.addView(preview)
        val src = decodeSampled(File(item.dir, "page_$page.jpg"), 900)
        fun render() {
            if (src == null) return
            val x = src.width * left / 100; val y = src.height * topP / 100
            val w = max(10, src.width * (100 - left - right) / 100)
            val h = max(10, src.height * (100 - topP - bottom) / 100)
            preview.setImageBitmap(Bitmap.createBitmap(src, x, y, min(w, src.width - x), min(h, src.height - y)))
        }
        render()
        val cropSeekBars = mutableListOf<SeekBar>()
        fun slider(label: String, set: (Int) -> Unit) {
            val l = text("$label 0%", 14f, Color.WHITE, true)
            l.setPadding(0, dp(12), 0, dp(2)); body.addView(l)
            val seek = SeekBar(this); seek.max = 45
            seek.setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
                override fun onProgressChanged(sb: SeekBar?, p: Int, fromUser: Boolean) {
                    set(p); l.text = "$label $p%"; render()
                }
                override fun onStartTrackingTouch(sb: SeekBar?) {}
                override fun onStopTrackingTouch(sb: SeekBar?) {}
            })
            cropSeekBars.add(seek)
            body.addView(seek)
        }
        val autoBtn = pill("Auto Crop (content detect)", true); autoBtn.textSize = 13f
        autoBtn.layoutParams = matchWrap().apply { topMargin = dp(14) }
        autoBtn.setOnClickListener {
            if (src != null) {
                val bounds = contentBounds(src)
                left = bounds[0]; topP = bounds[1]; right = bounds[2]; bottom = bounds[3]
                if (cropSeekBars.size == 4) {
                    cropSeekBars[0].progress = left; cropSeekBars[1].progress = topP
                    cropSeekBars[2].progress = right; cropSeekBars[3].progress = bottom
                }
                toast("Auto crop: L$left% T$topP% R$right% B$bottom%")
                render()
            }
        }
        body.addView(autoBtn)
        slider("Left") { left = it }
        slider("Top") { topP = it }
        slider("Right") { right = it }
        slider("Bottom") { bottom = it }
        val angleLabel = text("Shoja koro (straighten) 0°", 14f, Color.WHITE, true)
        angleLabel.setPadding(0, dp(12), 0, dp(2)); body.addView(angleLabel)
        val angleSeek = SeekBar(this); angleSeek.max = 20; angleSeek.progress = 10
        angleSeek.setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
            override fun onProgressChanged(sb: SeekBar?, p: Int, fromUser: Boolean) {
                angle = p - 10; angleLabel.text = "Shoja koro (straighten) $angle°"
                preview.rotation = angle.toFloat()
            }
            override fun onStartTrackingTouch(sb: SeekBar?) {}
            override fun onStopTrackingTouch(sb: SeekBar?) {}
        })
        body.addView(angleSeek)
        val applyRow = row(); applyRow.setPadding(0, dp(16), 0, 0)
        val applyOne = pill("Ei Page-e Crop", true); applyOne.textSize = 13f
        applyOne.layoutParams = lp(0, dp(52), 1f).apply { rightMargin = dp(8) }
        val applyAll = pill("Sob Page-e Crop", false, dark = true); applyAll.textSize = 13f
        applyAll.layoutParams = lp(0, dp(52), 1f)
        fun doCrop(all: Boolean) {
            Thread {
                try {
                    val pages = if (all) (1..item.pages) else page..page
                    for (p in pages) {
                        val f = File(item.dir, "page_$p.jpg")
                        val of = File(item.dir, "page_${p}_orig.jpg")
                        val bmp = BitmapFactory.decodeFile((if (of.exists()) of else f).absolutePath) ?: continue
                        val x = bmp.width * left / 100; val y = bmp.height * topP / 100
                        val w = max(10, bmp.width * (100 - left - right) / 100)
                        val h = max(10, bmp.height * (100 - topP - bottom) / 100)
                        var cropped = Bitmap.createBitmap(bmp, x, y, min(w, bmp.width - x), min(h, bmp.height - y))
                        if (angle != 0) {
                            val m = Matrix().apply { postRotate(angle.toFloat()) }
                            val rot = Bitmap.createBitmap(cropped, 0, 0, cropped.width, cropped.height, m, true)
                            val white = Bitmap.createBitmap(rot.width, rot.height, Bitmap.Config.ARGB_8888)
                            val wc = Canvas(white); wc.drawColor(Color.WHITE); wc.drawBitmap(rot, 0f, 0f, null)
                            cropped = white
                        }
                        FileOutputStream(f).use { cropped.compress(Bitmap.CompressFormat.JPEG, 92, it) }
                        FileOutputStream(of).use { cropped.compress(Bitmap.CompressFormat.JPEG, 92, it) }
                        bmp.recycle(); cropped.recycle()
                    }
                    rebuildPdf(item)
                    runOnUiThread { toast("Crop hoise"); showDoc(loadItem(item.dir) ?: item) }
                } catch (e: Exception) {
                    runOnUiThread { toast("Crop fail: ${e.message}") }
                }
            }.start()
        }
        applyOne.setOnClickListener { doCrop(false) }
        applyAll.setOnClickListener { doCrop(true) }
        applyRow.addView(applyOne); applyRow.addView(applyAll)
        body.addView(applyRow)
        setContentView(darkRoot("Tools", body, fab = false))
    }

    // ---------- Fill & Sign ----------
    private inner class SignaturePad(context: Context) : View(context) {
        val path = Path()
        var hasDrawn = false
        private val paint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.BLACK; style = Paint.Style.STROKE
            strokeWidth = 6f; strokeCap = Paint.Cap.ROUND; strokeJoin = Paint.Join.ROUND
        }
        init { setBackgroundColor(Color.WHITE) }
        fun clear() { path.reset(); hasDrawn = false; fillSigBitmap = null; invalidate() }
        override fun onTouchEvent(event: android.view.MotionEvent): Boolean {
            when (event.action) {
                android.view.MotionEvent.ACTION_DOWN -> {
                    parent?.requestDisallowInterceptTouchEvent(true)
                    path.moveTo(event.x, event.y); hasDrawn = true
                }
                android.view.MotionEvent.ACTION_MOVE -> path.lineTo(event.x, event.y)
                else -> return super.onTouchEvent(event)
            }
            invalidate(); return true
        }
        override fun onDraw(canvas: Canvas) {
            super.onDraw(canvas)
            fillSigBitmap?.let { canvas.drawBitmap(it, null,
                android.graphics.RectF(0f, 0f, width.toFloat(), height.toFloat()), null) }
            canvas.drawPath(path, paint)
        }
        fun toBitmap(): Bitmap {
            val bmp = Bitmap.createBitmap(max(1, width), max(1, height), Bitmap.Config.ARGB_8888)
            val c = Canvas(bmp); c.drawColor(Color.TRANSPARENT); c.drawPath(path, paint)
            return bmp
        }
    }
    private fun fillSign(item: ScanItem) {
        screen = "fillsign"
        var page = if (fillPageSel in 1..item.pages) fillPageSel else item.pages
        var position = prefs().getString("fill_pos", "Bottom-Right") ?: "Bottom-Right"
        val body = col(); body.setPadding(dp(16), dp(14), dp(16), dp(20))
        val top = row()
        val back = text("←", 24f, Color.WHITE, true)
        back.setOnClickListener { showDoc(loadItem(item.dir) ?: item) }
        top.addView(back); top.addView(text("  Fill & Sign", 20f, Color.WHITE, true))
        body.addView(top)
        body.addView(text("Text fill + signature — ${item.name}", 13f, greyTxt)
            .apply { setPadding(0, dp(8), 0, dp(12)) })
        val fillInput = EditText(this)
        fillInput.hint = "Fill text (naam / date / jekono lekha)"
        fillInput.setText(prefs().getString("fill_tmp", ""))
        fillInput.setTextColor(Color.WHITE); fillInput.setHintTextColor(greyTxt)
        fillInput.background = bg(darkPanel, 10); fillInput.setPadding(dp(14), dp(12), dp(14), dp(12))
        body.addView(fillInput)
        body.addView(text("Signature (angul diye ako)", 14f, Color.WHITE, true)
            .apply { setPadding(0, dp(16), 0, dp(8)) })
        val pad = SignaturePad(this)
        if (fillSigBitmap != null) pad.hasDrawn = true
        pad.layoutParams = lp(ViewGroup.LayoutParams.MATCH_PARENT, dp(200))
        body.addView(pad)
        val clear = pill("Clear Signature", false, dark = true); clear.textSize = 13f
        clear.layoutParams = matchWrap().apply { topMargin = dp(8) }
        clear.setOnClickListener { pad.clear() }
        body.addView(clear)
        body.addView(text("Page", 14f, Color.WHITE, true).apply { setPadding(0, dp(16), 0, dp(8)) })
        val pageRow = row()
        val pageLabel = text("Page $page / ${item.pages}", 15f, Color.WHITE, true)
        pageLabel.layoutParams = lp(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
        pageRow.addView(pageLabel)
        val minus = pill("−", false, dark = true)
        minus.setOnClickListener { if (page > 1) { page--; pageLabel.text = "Page $page / ${item.pages}" } }
        val plus = pill("+", false, dark = true)
        plus.layoutParams = lp(ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT)
            .apply { leftMargin = dp(8) }
        plus.setOnClickListener { if (page < item.pages) { page++; pageLabel.text = "Page $page / ${item.pages}" } }
        pageRow.addView(minus); pageRow.addView(plus)
        body.addView(pageRow)
        body.addView(text("Position", 14f, Color.WHITE, true).apply { setPadding(0, dp(16), 0, dp(8)) })
        val posRow = row()
        listOf("Bottom-Right", "Bottom-Left", "Top-Right").forEach { pos ->
            val b = pill(pos, pos == position, dark = true); b.textSize = 12f
            b.layoutParams = lp(0, dp(44), 1f).apply { rightMargin = dp(8) }
            b.setOnClickListener {
                position = pos; fillPageSel = page
                if (pad.hasDrawn) fillSigBitmap = pad.toBitmap()
                prefs().edit().putString("fill_pos", pos).apply()
                fillSignKeep(item, fillInput.text.toString())
            }
            posRow.addView(b)
        }
        body.addView(posRow)
        val apply = pill("Fill & Sign Bosao", true)
        apply.layoutParams = lp(ViewGroup.LayoutParams.MATCH_PARENT, dp(54)).apply { topMargin = dp(16) }
        apply.setOnClickListener {
            val txt = fillInput.text.toString().trim()
            if (txt.isEmpty() && !pad.hasDrawn) { toast("Text dao ba signature ako"); return@setOnClickListener }
            val sig = if (pad.hasDrawn) pad.toBitmap() else null
            prefs().edit().remove("fill_tmp").apply(); fillSigBitmap = null; fillPageSel = -1
            Thread {
                try {
                    val f = File(item.dir, "page_$page.jpg")
                    val src = BitmapFactory.decodeFile(f.absolutePath)
                        ?: throw IllegalStateException("Page nai")
                    val bmp = src.copy(Bitmap.Config.ARGB_8888, true); src.recycle()
                    val canvas = Canvas(bmp)
                    val margin = bmp.width * 0.05f
                    var cursorY = when (position) {
                        "Top-Right" -> margin
                        else -> bmp.height - margin
                    }
                    if (sig != null) {
                        val tw = bmp.width / 3
                        val th = max(1, sig.height * tw / max(1, sig.width))
                        val scaled = Bitmap.createScaledBitmap(sig, tw, th, true)
                        val x = if (position == "Bottom-Left") margin else bmp.width - tw - margin
                        val y = if (position == "Top-Right") cursorY else cursorY - th
                        canvas.drawBitmap(scaled, x, y, null)
                        cursorY = if (position == "Top-Right") y + th + 12 else y - 12
                        scaled.recycle(); sig.recycle()
                    }
                    if (txt.isNotEmpty()) {
                        val paint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
                            color = ink; textSize = bmp.width / 26f
                            typeface = Typeface.DEFAULT_BOLD
                            textAlign = if (position == "Bottom-Left") Paint.Align.LEFT else Paint.Align.RIGHT
                        }
                        val x = if (position == "Bottom-Left") margin else bmp.width - margin
                        val y = if (position == "Top-Right") cursorY + paint.textSize else cursorY
                        canvas.drawText(txt, x, y, paint)
                    }
                    FileOutputStream(f).use { bmp.compress(Bitmap.CompressFormat.JPEG, 92, it) }
                    bmp.recycle()
                    rebuildPdf(item)
                    runOnUiThread { toast("Fill & Sign bosano hoise"); showDoc(loadItem(item.dir) ?: item) }
                } catch (e: Exception) {
                    runOnUiThread { toast("Fail: ${e.message}") }
                }
            }.start()
        }
        body.addView(apply)
        setContentView(darkRoot("Tools", body, fab = false))
    }
    private fun fillSignKeep(item: ScanItem, txt: String) {
        // position change re-renders screen; text kept via prefs temp
        prefs().edit().putString("fill_tmp", txt).apply()
        fillSign(item)
    }

    // ---------- HTML to PDF ----------
    private fun htmlScreen() {
        screen = "html"
        val body = col(); body.setPadding(dp(16), dp(14), dp(16), dp(20))
        val top = row()
        val back = text("←", 24f, Color.WHITE, true); back.setOnClickListener { showTools() }
        top.addView(back); top.addView(text("  HTML to PDF", 20f, Color.WHITE, true))
        body.addView(top)
        val nameInput = EditText(this); nameInput.hint = "PDF name"
        nameInput.setText("HTML PDF")
        nameInput.setTextColor(Color.WHITE); nameInput.setHintTextColor(greyTxt)
        nameInput.background = bg(darkPanel, 10); nameInput.setPadding(dp(14), dp(12), dp(14), dp(12))
        nameInput.layoutParams = matchWrap().apply { topMargin = dp(14) }
        body.addView(nameInput)
        val htmlInput = EditText(this)
        htmlInput.hint = "HTML paste koro, ba URL dao (https://...)"
        htmlInput.setTextColor(Color.WHITE); htmlInput.setHintTextColor(greyTxt)
        htmlInput.background = bg(darkPanel, 10); htmlInput.setPadding(dp(14), dp(12), dp(14), dp(12))
        htmlInput.minLines = 8; htmlInput.gravity = Gravity.TOP
        htmlInput.layoutParams = matchWrap().apply { topMargin = dp(10) }
        body.addView(htmlInput)
        val pick = pill("HTML File Select Koro", false, dark = true)
        pick.layoutParams = matchWrap().apply { topMargin = dp(12) }
        pick.setOnClickListener {
            pendingPdfFile = { file, _ ->
                val content = file.readText()
                runOnUiThread { htmlInput.setText(content) }
            }
            val intent = Intent(Intent.ACTION_OPEN_DOCUMENT).apply {
                type = "*/*"; addCategory(Intent.CATEGORY_OPENABLE)
            }
            try { startActivityForResult(intent, REQ_FILE) } catch (_: Exception) { toast("File picker khola jay nai") }
        }
        body.addView(pick)
        val convert = pill("PDF Banao", true)
        convert.layoutParams = lp(ViewGroup.LayoutParams.MATCH_PARENT, dp(54)).apply { topMargin = dp(12) }
        convert.setOnClickListener {
            val raw = htmlInput.text.toString().trim()
            if (raw.isEmpty()) { toast("HTML ba URL dao"); return@setOnClickListener }
            htmlToPdf(raw, nameInput.text.toString().trim().ifEmpty { "HTML PDF" })
        }
        body.addView(convert)
        setContentView(darkRoot("Tools", body, fab = false))
    }
    private fun htmlToPdf(raw: String, name: String) {
        toast("PDF banachhe...")
        val web = WebView(this)
        web.settings.javaScriptEnabled = false
        web.settings.allowFileAccess = false
        web.settings.allowContentAccess = false
        val widthPx = 794 // A4 @96dpi
        var htmlDone = false
        android.os.Handler(mainLooper).postDelayed({
            if (!htmlDone) { htmlDone = true; web.stopLoading(); web.destroy()
                toast("HTML PDF timeout — URL check koro") }
        }, 45000)
        web.layoutParams = lp(widthPx, ViewGroup.LayoutParams.WRAP_CONTENT)
        web.webViewClient = object : WebViewClient() {
            override fun onReceivedError(view: WebView?, request: android.webkit.WebResourceRequest?,
                                         error: android.webkit.WebResourceError?) {
                if (request?.isForMainFrame == true && !htmlDone) {
                    htmlDone = true; view?.destroy()
                    toast("HTML load fail — URL/net check koro")
                }
            }
            override fun onPageFinished(view: WebView?, url: String?) {
                if (htmlDone) return
                htmlDone = true
                view?.postDelayed({
                    try {
                        val contentH = min(16000, max(1123, (view.contentHeight * view.scale).toInt()))
                        view.measure(
                            View.MeasureSpec.makeMeasureSpec(widthPx, View.MeasureSpec.EXACTLY),
                            View.MeasureSpec.makeMeasureSpec(contentH, View.MeasureSpec.EXACTLY))
                        view.layout(0, 0, widthPx, contentH)
                        val full = Bitmap.createBitmap(widthPx, contentH, Bitmap.Config.ARGB_8888)
                        val canvas = Canvas(full); canvas.drawColor(Color.WHITE); view.draw(canvas)
                        Thread {
                            try {
                                val dir = newScanDir()
                                val pageH = 1123
                                var n = 0; var y = 0
                                while (y < full.height) {
                                    n++
                                    val h = min(pageH, full.height - y)
                                    val slice = Bitmap.createBitmap(full, 0, y, widthPx, h)
                                    val pageBmp = if (h == pageH) slice else {
                                        val padded = Bitmap.createBitmap(widthPx, pageH, Bitmap.Config.ARGB_8888)
                                        val c = Canvas(padded); c.drawColor(Color.WHITE)
                                        c.drawBitmap(slice, 0f, 0f, null); padded
                                    }
                                    FileOutputStream(File(dir, "page_$n.jpg")).use {
                                        pageBmp.compress(Bitmap.CompressFormat.JPEG, 92, it)
                                    }
                                    y += pageH
                                }
                                val pdfFile = File(dir, "doc.pdf")
                                buildPdfFromPages(dir, n, pdfFile)
                                saveToMediaStore(pdfFile, "$name.pdf", "application/pdf", "Documents/ATLAS Scanner")
                                writeMeta(dir, name, n)
                                runOnUiThread {
                                    web.destroy()
                                    toast("Save hoise: $name ($n page)")
                                    loadItem(dir)?.let { showDoc(it) } ?: showHome()
                                }
                            } catch (e: Exception) {
                                runOnUiThread { toast("HTML PDF fail: ${e.message}") }
                            }
                        }.start()
                    } catch (e: Exception) {
                        toast("HTML PDF fail: ${e.message}")
                    }
                }, 600)
            }
        }
        if (raw.startsWith("http://") || raw.startsWith("https://")) web.loadUrl(raw)
        else web.loadDataWithBaseURL(null, raw, "text/html", "UTF-8", null)
    }

    // ---------- Compress Image ----------
    private fun pickCompressImage() {
        val intent = Intent(Intent.ACTION_GET_CONTENT).apply { type = "image/*" }
        try { startActivityForResult(Intent.createChooser(intent, "Photo select koro"), REQ_COMPRESS_IMG) }
        catch (_: Exception) { toast("Gallery khola jay nai") }
    }
    private fun compressImageScreen(uri: Uri) {
        screen = "compressimg"
        var quality = compQuality; var maxDim = 1920
        val body = col(); body.setPadding(dp(16), dp(14), dp(16), dp(20))
        val top = row()
        val back = text("←", 24f, Color.WHITE, true); back.setOnClickListener { showTools() }
        top.addView(back); top.addView(text("  Compress Image", 20f, Color.WHITE, true))
        body.addView(top)
        val preview = ImageView(this); preview.scaleType = ImageView.ScaleType.FIT_CENTER
        preview.layoutParams = lp(ViewGroup.LayoutParams.MATCH_PARENT, dp(360)).apply { topMargin = dp(14) }
        preview.setBackgroundColor(Color.BLACK)
        Thread {
            val bmp = decodeUriOriented(uri, 900)
            runOnUiThread { if (bmp != null) preview.setImageBitmap(bmp) }
        }.start()
        body.addView(preview)
        val qLabel = text("Quality $quality", 14f, Color.WHITE, true)
        qLabel.setPadding(0, dp(16), 0, dp(4)); body.addView(qLabel)
        val seek = SeekBar(this); seek.max = 95; seek.progress = quality
        seek.setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
            override fun onProgressChanged(sb: SeekBar?, p: Int, fromUser: Boolean) {
                quality = max(10, p); compQuality = quality; qLabel.text = "Quality $quality"
            }
            override fun onStartTrackingTouch(sb: SeekBar?) {}
            override fun onStopTrackingTouch(sb: SeekBar?) {}
        })
        body.addView(seek)
        body.addView(text("Max size", 14f, Color.WHITE, true).apply { setPadding(0, dp(14), 0, dp(8)) })
        val dimRow = row()
        listOf(800, 1280, 1920, 3000).forEach { d ->
            val b = pill("${d}px", d == maxDim, dark = true); b.textSize = 13f
            b.layoutParams = lp(0, dp(44), 1f).apply { rightMargin = dp(8) }
            b.setOnClickListener { maxDim = d; compressImageScreen(uri) }
            dimRow.addView(b)
        }
        body.addView(dimRow)
        val btn = pill("Compress Kore Gallery-te Save", true)
        btn.layoutParams = lp(ViewGroup.LayoutParams.MATCH_PARENT, dp(54)).apply { topMargin = dp(18) }
        btn.setOnClickListener {
            Thread {
                try {
                    val bmp = decodeUriOriented(uri, maxDim)
                        ?: throw IllegalStateException("Photo pora jay nai")
                    val out = File(cacheDir, "compressed_${System.currentTimeMillis()}.jpg")
                    FileOutputStream(out).use { bmp.compress(Bitmap.CompressFormat.JPEG, quality, it) }
                    val ok = saveToMediaStore(out, out.name, "image/jpeg", "Pictures/ATLAS Scanner")
                    val kb = out.length() / 1024
                    runOnUiThread {
                        toast(if (ok) "Save hoise: $kb KB (Pictures/ATLAS Scanner)" else "Gallery save fail")
                        if (ok) showTools()
                    }
                } catch (e: Exception) {
                    runOnUiThread { toast("Compress fail: ${e.message}") }
                }
            }.start()
        }
        body.addView(btn)
        setContentView(darkRoot("Tools", body, fab = false))
    }
    private fun decodeUriOriented(uri: Uri, maxDim: Int): Bitmap? {
        val bounds = BitmapFactory.Options().apply { inJustDecodeBounds = true }
        contentResolver.openInputStream(uri)?.use { BitmapFactory.decodeStream(it, null, bounds) }
        var sample = 1
        while (max(bounds.outWidth, bounds.outHeight) / (sample * 2) >= maxDim && sample < 16) sample *= 2
        var bmp = contentResolver.openInputStream(uri)?.use {
            BitmapFactory.decodeStream(it, null, BitmapFactory.Options().apply { inSampleSize = sample })
        } ?: return null
        // EXIF rotation
        try {
            val exif = contentResolver.openInputStream(uri)?.use { ExifInterface(it) }
            val orientation = exif?.getAttributeInt(ExifInterface.TAG_ORIENTATION, ExifInterface.ORIENTATION_NORMAL)
            val degrees = when (orientation) {
                ExifInterface.ORIENTATION_ROTATE_90 -> 90f
                ExifInterface.ORIENTATION_ROTATE_180 -> 180f
                ExifInterface.ORIENTATION_ROTATE_270 -> 270f
                else -> 0f
            }
            if (degrees != 0f) {
                val m = Matrix().apply { postRotate(degrees) }
                bmp = Bitmap.createBitmap(bmp, 0, 0, bmp.width, bmp.height, m, true)
            }
        } catch (_: Exception) {}
        val longEdge = max(bmp.width, bmp.height)
        if (longEdge > maxDim) {
            val scale = maxDim.toFloat() / longEdge
            bmp = Bitmap.createScaledBitmap(bmp,
                max(1, (bmp.width * scale).toInt()), max(1, (bmp.height * scale).toInt()), true)
        }
        // flatten transparency on white
        val flat = Bitmap.createBitmap(bmp.width, bmp.height, Bitmap.Config.ARGB_8888)
        val c = Canvas(flat); c.drawColor(Color.WHITE); c.drawBitmap(bmp, 0f, 0f, null)
        return flat
    }

    // ---------- Lock / Unlock (PdfBox, correct password only) ----------
    private fun lockFlow() {
        val options = arrayOf("My Scan theke", "Phone theke PDF")
        AlertDialog.Builder(this).setTitle("Lock PDF — source select koro")
            .setItems(options) { _, which ->
                if (which == 0) {
                    pickScanOnly("Lock PDF") { item ->
                        lockDialog(File(item.dir, "doc.pdf"), item.name)
                    }
                } else {
                    pickPdfFile { file, name -> lockDialog(file, name.removeSuffix(".pdf")) }
                }
            }.show()
    }
    private fun lockDialog(src: File, name: String) {
        val layout = col(); layout.setPadding(dp(20), dp(10), dp(20), dp(10))
        layout.addView(text("Locked copy save hobe, original thakbe. Password bhule gele PDF ar khola jabe na.",
            13f, ink))
        val pw = EditText(this); pw.hint = "Password (kompokkhe 6 character)"
        pw.inputType = InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_VARIATION_PASSWORD
        val pw2 = EditText(this); pw2.hint = "Password abar dao"
        pw2.inputType = InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_VARIATION_PASSWORD
        layout.addView(pw); layout.addView(pw2)
        AlertDialog.Builder(this).setTitle("Lock PDF — $name").setView(layout)
            .setPositiveButton("Lock Koro") { _, _ ->
                val p1 = pw.text.toString(); val p2 = pw2.text.toString()
                if (p1.length < 6) { toast("Password kompokkhe 6 character dao"); return@setPositiveButton }
                if (p1 != p2) { toast("Password mile nai"); return@setPositiveButton }
                lockPdf(src, name, p1)
            }.setNegativeButton("Cancel", null).show()
    }
    private fun lockPdf(src: File, name: String, password: String) {
        toast("Lock hochhe...")
        Thread {
            val tmp = File(cacheDir, "locked_${System.currentTimeMillis()}.pdf")
            try {
                PDDocument.load(src, "", MemoryUsageSetting.setupTempFileOnly()).use { doc ->
                    val policy = StandardProtectionPolicy(password, password, AccessPermission())
                    policy.setEncryptionKeyLength(256)
                    policy.setPreferAES(true)
                    doc.protect(policy)
                    doc.save(tmp)
                }
                // verify: no-password must fail, password must open
                var verified = false
                try {
                    PDDocument.load(tmp, "", MemoryUsageSetting.setupTempFileOnly()).close()
                } catch (_: InvalidPasswordException) {
                    PDDocument.load(tmp, password, MemoryUsageSetting.setupTempFileOnly()).use {
                        verified = it.numberOfPages > 0
                    }
                }
                if (!verified) throw IllegalStateException("Lock verify fail")
                val ok = saveToMediaStore(tmp, "$name (Locked).pdf", "application/pdf", "Documents/ATLAS Scanner")
                runOnUiThread {
                    toast(if (ok) "Locked PDF save hoise: Documents/ATLAS Scanner" else "Save fail")
                }
            } catch (e: InvalidPasswordException) {
                runOnUiThread { toast("Ei PDF age thekei locked, age Unlock koro") }
            } catch (e: Exception) {
                runOnUiThread { toast("Lock fail: ${e.message}") }
            } finally { tmp.delete() }
        }.start()
    }
    private fun unlockFlow() {
        pickPdfFile { file, name -> unlockDialog(file, name.removeSuffix(".pdf")) }
    }
    private fun unlockDialog(src: File, name: String) {
        val pw = EditText(this); pw.hint = "PDF-er password dao"
        pw.inputType = InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_VARIATION_PASSWORD
        AlertDialog.Builder(this).setTitle("Unlock PDF — $name").setView(pw)
            .setPositiveButton("Unlock Koro") { _, _ ->
                val password = pw.text.toString()
                if (password.isEmpty()) { toast("Password dao"); return@setPositiveButton }
                unlockPdf(src, name, password)
            }.setNegativeButton("Cancel", null).show()
    }
    private fun unlockPdf(src: File, name: String, password: String) {
        toast("Unlock hochhe...")
        Thread {
            val tmp = File(cacheDir, "unlocked_${System.currentTimeMillis()}.pdf")
            try {
                var wasEncrypted = false
                PDDocument.load(src, password, MemoryUsageSetting.setupTempFileOnly()).use { doc ->
                    wasEncrypted = doc.isEncrypted
                    if (wasEncrypted) doc.setAllSecurityToBeRemoved(true)
                    doc.save(tmp)
                }
                val ok = saveToMediaStore(tmp, "$name (Unlocked).pdf", "application/pdf", "Documents/ATLAS Scanner")
                runOnUiThread {
                    toast(when {
                        !ok -> "Save fail"
                        !wasEncrypted -> "Ei PDF locked chilo na, copy save hoise"
                        else -> "Unlocked PDF save hoise: Documents/ATLAS Scanner"
                    })
                }
            } catch (e: InvalidPasswordException) {
                runOnUiThread {
                    toast("Password vul, abar try koro")
                    unlockDialog(src, name)
                }
            } catch (e: Exception) {
                runOnUiThread { toast("Unlock fail: ${e.message}") }
            } finally { tmp.delete() }
        }.start()
    }

    // ---------- Pickers / import ----------
    private fun pickScanOnly(title: String, fn: (ScanItem) -> Unit) {
        val items = loadScans()
        if (items.isEmpty()) { toast("Age ekta scan koro"); return }
        AlertDialog.Builder(this).setTitle(title)
            .setItems(items.map { "${it.name} (${it.pages} page)" }.toTypedArray()) { _, w -> fn(items[w]) }
            .show()
    }
    private fun pickScanOrImport(title: String, fn: (ScanItem) -> Unit) {
        val options = arrayOf("My Scan theke", "Phone theke PDF import")
        AlertDialog.Builder(this).setTitle(title).setItems(options) { _, which ->
            if (which == 0) pickScanOnly(title, fn) else pickPdfImport(fn)
        }.show()
    }
    private fun pickPdfImport(fn: (ScanItem) -> Unit) {
        pendingImport = fn
        val intent = Intent(Intent.ACTION_OPEN_DOCUMENT).apply {
            type = "application/pdf"; addCategory(Intent.CATEGORY_OPENABLE)
        }
        try { startActivityForResult(intent, REQ_IMPORT_PDF) }
        catch (_: Exception) { toast("File picker khola jay nai") }
    }
    private fun pickPdfFile(fn: (File, String) -> Unit) {
        pendingPdfFile = fn
        val intent = Intent(Intent.ACTION_OPEN_DOCUMENT).apply {
            type = "application/pdf"; addCategory(Intent.CATEGORY_OPENABLE)
        }
        try { startActivityForResult(intent, REQ_FILE) }
        catch (_: Exception) { toast("File picker khola jay nai") }
    }
    private fun displayName(uri: Uri): String {
        var name = "Imported PDF"
        try {
            contentResolver.query(uri, null, null, null, null)?.use { cursor ->
                val idx = cursor.getColumnIndex(OpenableColumns.DISPLAY_NAME)
                if (idx >= 0 && cursor.moveToFirst()) name = cursor.getString(idx) ?: name
            }
        } catch (_: Exception) {}
        return name
    }
    private fun importPdf(uri: Uri, fn: (ScanItem) -> Unit) {
        toast("PDF import hochhe...")
        Thread {
            var importDir: File? = null
            var importTmp: File? = null
            try {
                val name = displayName(uri).removeSuffix(".pdf").removeSuffix(".PDF")
                val tmp = File(cacheDir, "import_${System.currentTimeMillis()}.pdf")
                contentResolver.openInputStream(uri)?.use { input ->
                    FileOutputStream(tmp).use { input.copyTo(it) }
                } ?: throw IllegalStateException("PDF pora jay nai")
                val appendDir = pendingAppendDir; pendingAppendDir = null
                val existing = if (appendDir != null) loadItem(appendDir) else null
                val dir = appendDir ?: newScanDir()
                importDir = if (existing == null) dir else null
                importTmp = tmp
                var pages = existing?.pages ?: 0
                val startPages = pages
                ParcelFileDescriptor.open(tmp, ParcelFileDescriptor.MODE_READ_ONLY).use { pfd ->
                    val renderer = PdfRenderer(pfd)
                    try {
                        for (i in 0 until renderer.pageCount) {
                            val page = renderer.openPage(i)
                            try {
                                val scale = min(3f, min(2000f / max(1, page.width), 2800f / max(1, page.height)))
                                val w = max(1, (page.width * scale).toInt())
                                val h = max(1, (page.height * scale).toInt())
                                val bmp = Bitmap.createBitmap(w, h, Bitmap.Config.ARGB_8888)
                                val c = Canvas(bmp); c.drawColor(Color.WHITE)
                                page.render(bmp, null, null, PdfRenderer.Page.RENDER_MODE_FOR_DISPLAY)
                                pages++
                                FileOutputStream(File(dir, "page_$pages.jpg")).use {
                                    bmp.compress(Bitmap.CompressFormat.JPEG, 92, it)
                                }
                                bmp.recycle()
                            } finally { page.close() }
                        }
                    } finally { renderer.close() }
                }
                tmp.delete()
                if (pages == startPages) throw IllegalStateException("PDF-te page nai")
                val pdfFile = File(dir, "doc.pdf")
                buildPdfFromPages(dir, pages, pdfFile)
                val outName = existing?.name ?: name
                saveToMediaStore(pdfFile, "$outName.pdf", "application/pdf", "Documents/ATLAS Scanner")
                writeMeta(dir, outName, pages)
                runOnUiThread {
                    toast("Import hoise: $name ($pages page)")
                    loadItem(dir)?.let { fn(it) } ?: showHome()
                }
            } catch (e: SecurityException) {
                importTmp?.delete(); importDir?.deleteRecursively()
                runOnUiThread { toast("Locked PDF — age Unlock PDF tool diye unlock koro") }
            } catch (e: Exception) {
                importTmp?.delete(); importDir?.deleteRecursively()
                runOnUiThread { toast("Import fail: ${e.message}") }
            }
        }.start()
    }

    // ---------- Scanning (ML Kit) ----------
    private fun startScan(prefix: String, pageLimit: Int) {
        pendingPrefix = prefix
        val options = GmsDocumentScannerOptions.Builder()
            .setGalleryImportAllowed(true)
            .setPageLimit(pageLimit)
            .setResultFormats(RESULT_FORMAT_JPEG, RESULT_FORMAT_PDF)
            .setScannerMode(SCANNER_MODE_FULL)
            .build()
        GmsDocumentScanning.getClient(options).getStartScanIntent(this)
            .addOnSuccessListener { intentSender ->
                try { startIntentSenderForResult(intentSender, REQ_SCAN, null, 0, 0, 0) }
                catch (e: Exception) { toast("Scanner khola jay nai: ${e.message}") }
            }
            .addOnFailureListener { e ->
                AlertDialog.Builder(this)
                    .setTitle("Scanner module update lagbe")
                    .setMessage("Auto edge-detect o shoja korar feature Google Play Services-er ekta module theke ashe. " +
                        "Eta phone-e nai/purono. Update korle auto-crop + straighten thik kaj korbe.\n\n(${e.message})")
                    .setPositiveButton("Play Store-e Play Services update koro") { _, _ ->
                        try {
                            startActivity(Intent(Intent.ACTION_VIEW,
                                Uri.parse("market://details?id=com.google.android.gms")))
                        } catch (ex: Exception) {
                            startActivity(Intent(Intent.ACTION_VIEW,
                                Uri.parse("https://play.google.com/store/apps/details?id=com.google.android.gms")))
                        }
                    }
                    .setNegativeButton("Bad", null)
                    .show()
            }
    }
    private fun saveResult(result: GmsDocumentScanningResult) {
        val pdf = result.pdf
        val pages = result.pages ?: emptyList()
        if (pdf == null && pages.isEmpty()) { toast("Kichu scan hoy nai"); return }
        toast("Save hochhe...")
        Thread {
            try {
                val appendDir = pendingAppendDir; pendingAppendDir = null
                val retake = retakeTarget; retakeTarget = null
                if (retake != null && pages.isNotEmpty()) {
                    val f = File(retake.first.dir, "page_${retake.second}.jpg")
                    copyUri(pages[0].imageUri, f)
                    File(retake.first.dir, "page_${retake.second}_orig.jpg").delete()
                    rebuildPdf(retake.first)
                    runOnUiThread { toast("Page retake hoise")
                        editPage(loadItem(retake.first.dir) ?: retake.first, retake.second) }
                    return@Thread
                }
                val existing = if (appendDir != null) loadItem(appendDir) else null
                val dir = appendDir ?: newScanDir()
                val startPage = existing?.pages ?: 0
                val displayName = existing?.name ?: ("ATLAS Scanner " +
                    SimpleDateFormat("dd-MM-yyyy HH.mm", Locale.US).format(Date()))
                var pageCount = startPage
                pages.forEachIndexed { i, page ->
                    val out = File(dir, "page_${startPage + i + 1}.jpg")
                    copyUri(page.imageUri, out)
                    pageCount++
                    if (prefs().getBoolean("save_jpg", true)) {
                        saveToMediaStore(out, "${dir.name}_page_${startPage + i + 1}.jpg",
                            "image/jpeg", "Pictures/ATLAS Scanner")
                    }
                }
                val pdfFile = File(dir, "doc.pdf")
                if (pdf != null && pageCount == 0) copyUri(pdf.uri, pdfFile)
                else buildPdfFromPages(dir, pageCount, pdfFile)
                if (existing != null) {
                    writeMeta(dir, displayName, pageCount)
                    runOnUiThread { toast("Page add hoise ($pageCount page)")
                        loadItem(dir)?.let { showDoc(it) } ?: showHome() }
                    return@Thread
                }
                saveToMediaStore(pdfFile, "$displayName.pdf", "application/pdf", "Documents/ATLAS Scanner")
                writeMeta(dir, displayName, pageCount)
                runOnUiThread {
                    toast("Save hoise: $displayName ($pageCount page)")
                    loadItem(dir)?.let { if (it.pages > 0) editPage(it, 1) else showDoc(it) } ?: showHome()
                }
            } catch (e: Exception) {
                runOnUiThread { toast("Save fail: ${e.message}") }
            }
        }.start()
    }
    private fun copyUri(uri: Uri, out: File) {
        contentResolver.openInputStream(uri)?.use { input ->
            FileOutputStream(out).use { input.copyTo(it) }
        } ?: throw IllegalStateException("File pora jay nai")
    }

    // ---------- Image to PDF serial screen ----------
    private fun pickGalleryImages() {
        val intent = Intent(Intent.ACTION_GET_CONTENT).apply {
            type = "image/*"; putExtra(Intent.EXTRA_ALLOW_MULTIPLE, true)
        }
        try { startActivityForResult(Intent.createChooser(intent, "Photo select koro"), REQ_GALLERY) }
        catch (_: Exception) { toast("Gallery khola jay nai") }
    }
    private fun imageSerialScreen() {
        screen = "imageserial"
        val body = col(); body.setPadding(dp(16), dp(14), dp(16), dp(20))
        val top = row()
        val back = text("←", 24f, Color.WHITE, true); back.setOnClickListener { showTools() }
        top.addView(back); top.addView(text("  Image to PDF", 20f, Color.WHITE, true))
        body.addView(top)
        body.addView(text("Serial onujayi PDF hobe: 1 → 2 → 3. ↑ ↓ diye serial sajao.", 13f, greyTxt)
            .apply { setPadding(0, dp(8), 0, dp(12)) })
        imageQueue.forEachIndexed { idx, uri ->
            val r = row()
            r.background = bg(darkPanel, 12); r.setPadding(dp(10), dp(8), dp(10), dp(8))
            r.layoutParams = matchWrap().apply { bottomMargin = dp(8) }
            val badge = text("${idx + 1}", 15f, Color.WHITE, true)
            badge.gravity = Gravity.CENTER; badge.background = bg(teal, 999)
            badge.layoutParams = lp(dp(34), dp(34)).apply { rightMargin = dp(10) }
            badge.setOnClickListener {
                val input = EditText(this); input.inputType = android.text.InputType.TYPE_CLASS_NUMBER
                input.setText("${idx + 1}")
                AlertDialog.Builder(this).setTitle("Serial set koro (1-${imageQueue.size})")
                    .setView(input).setPositiveButton("Set") { _, _ ->
                        val target = (input.text.toString().toIntOrNull() ?: (idx + 1))
                            .coerceIn(1, imageQueue.size) - 1
                        val moved = imageQueue.removeAt(idx); imageQueue.add(target, moved)
                        imageSerialScreen()
                    }.setNegativeButton("Cancel", null).show()
            }
            r.addView(badge)
            val iv = ImageView(this); iv.scaleType = ImageView.ScaleType.CENTER_CROP
            iv.layoutParams = lp(dp(44), dp(56)).apply { rightMargin = dp(10) }
            Thread {
                val bmp = decodeUriOriented(uri, 200)
                runOnUiThread { if (bmp != null) iv.setImageBitmap(bmp) }
            }.start()
            r.addView(iv)
            val lbl = text("Photo ${idx + 1}", 15f, Color.WHITE, true)
            lbl.layoutParams = lp(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
            r.addView(lbl)
            fun mini(label: String, fn: () -> Unit): TextView {
                val b = text(label, 18f, Color.WHITE, true)
                b.setPadding(dp(7), dp(6), dp(7), dp(6)); b.setOnClickListener { fn() }
                return b
            }
            if (idx > 0) r.addView(mini("↑") {
                val tmp = imageQueue[idx - 1]; imageQueue[idx - 1] = imageQueue[idx]
                imageQueue[idx] = tmp; imageSerialScreen()
            })
            if (idx < imageQueue.size - 1) r.addView(mini("↓") {
                val tmp = imageQueue[idx + 1]; imageQueue[idx + 1] = imageQueue[idx]
                imageQueue[idx] = tmp; imageSerialScreen()
            })
            r.addView(mini("✕") { imageQueue.removeAt(idx); imageSerialScreen() })
            body.addView(r)
        }
        val addMore = pill("+ Aro Photo Add Koro", false, dark = true)
        addMore.layoutParams = matchWrap().apply { topMargin = dp(6) }
        addMore.setOnClickListener { pickGalleryImages() }
        body.addView(addMore)
        val btn = pill("PDF Banao (${imageQueue.size} photo)", imageQueue.isNotEmpty(), dark = true)
        btn.layoutParams = lp(ViewGroup.LayoutParams.MATCH_PARENT, dp(54)).apply { topMargin = dp(12) }
        btn.setOnClickListener { galleryToPdf() }
        body.addView(btn)
        setContentView(darkRoot("Tools", body, fab = false))
    }
    private fun galleryToPdf() {
        if (imageQueue.isEmpty()) { toast("Age photo select koro"); return }
        val uris = imageQueue.toList()
        toast("PDF banachhe...")
        Thread {
            try {
                val appendDir = pendingAppendDir; pendingAppendDir = null
                val existing = if (appendDir != null) loadItem(appendDir) else null
                val dir = appendDir ?: newScanDir()
                var n = existing?.pages ?: 0; var skipped = 0
                uris.forEach { uri ->
                    val bmp = decodeUriOriented(uri, 3000)
                    if (bmp == null) { skipped++; return@forEach }
                    n++
                    FileOutputStream(File(dir, "page_$n.jpg")).use {
                        bmp.compress(Bitmap.CompressFormat.JPEG, 92, it)
                    }
                    bmp.recycle()
                }
                if (n == 0) throw IllegalStateException("Photo pora jay nai")
                val pdfFile = File(dir, "doc.pdf")
                buildPdfFromPages(dir, n, pdfFile)
                val name = existing?.name ?: ("Gallery PDF " +
                    SimpleDateFormat("dd MMM yyyy, hh:mm a", Locale.US).format(Date()))
                saveToMediaStore(pdfFile, "$name.pdf", "application/pdf", "Documents/ATLAS Scanner")
                writeMeta(dir, name, n)
                runOnUiThread {
                    imageQueue.clear()
                    toast("Save hoise: $name ($n page)" + if (skipped > 0) " · $skipped photo bad" else "")
                    loadItem(dir)?.let { showDoc(it) } ?: showHome()
                }
            } catch (e: Exception) {
                runOnUiThread { toast("Fail: ${e.message}") }
            }
        }.start()
    }

    // ---------- PDF engine ----------
    private fun buildPdfFromPages(dir: File, pageCount: Int, pdfFile: File) {
        // PDFBox: page JPG direct embed — A4 full page, ghola na, real size
        val doc = PDDocument()
        try {
            for (i in 1..pageCount) {
                val f = File(dir, "page_$i.jpg")
                if (!f.exists()) continue
                val bounds = BitmapFactory.Options().apply { inJustDecodeBounds = true }
                BitmapFactory.decodeFile(f.absolutePath, bounds)
                val landscape = bounds.outWidth > bounds.outHeight
                val rect = if (landscape)
                    com.tom_roush.pdfbox.pdmodel.common.PDRectangle(841.89f, 595.28f)
                else com.tom_roush.pdfbox.pdmodel.common.PDRectangle.A4
                val page = com.tom_roush.pdfbox.pdmodel.PDPage(rect)
                doc.addPage(page)
                val img = com.tom_roush.pdfbox.pdmodel.graphics.image.PDImageXObject
                    .createFromFile(f.absolutePath, doc)
                val cs = com.tom_roush.pdfbox.pdmodel.PDPageContentStream(doc, page)
                val imgRatio = bounds.outHeight.toFloat() / max(bounds.outWidth, 1)
                val pageRatio = rect.height / rect.width
                val w: Float; val h: Float
                if (kotlin.math.abs(imgRatio - pageRatio) < 0.06f) {
                    w = rect.width; h = rect.height
                } else if (imgRatio > pageRatio) {
                    h = rect.height; w = h / imgRatio
                } else {
                    w = rect.width; h = w * imgRatio
                }
                cs.drawImage(img, (rect.width - w) / 2, (rect.height - h) / 2, w, h)
                cs.close()
            }
            doc.save(pdfFile)
        } finally { doc.close() }
    }
    private fun rebuildPdf(item: ScanItem) {
        val pdfFile = File(item.dir, "doc.pdf")
        buildPdfFromPages(item.dir, item.pages, pdfFile)
        saveToMediaStore(pdfFile, "${item.name}.pdf", "application/pdf", "Documents/ATLAS Scanner")
    }
    private fun saveToMediaStore(file: File, name: String, mime: String, relPath: String): Boolean {
        return try {
            val safeName = name.replace("/", "-").replace(":", "-")
            val values = ContentValues().apply {
                put(MediaStore.MediaColumns.DISPLAY_NAME, safeName)
                put(MediaStore.MediaColumns.MIME_TYPE, mime)
                put(MediaStore.MediaColumns.RELATIVE_PATH, relPath)
                put(MediaStore.MediaColumns.IS_PENDING, 1)
            }
            val collection = if (mime.startsWith("image/")) {
                MediaStore.Images.Media.EXTERNAL_CONTENT_URI
            } else {
                MediaStore.Files.getContentUri("external")
            }
            val uri = contentResolver.insert(collection, values) ?: return false
            var written = 0L
            contentResolver.openOutputStream(uri)?.use { out ->
                file.inputStream().use { input ->
                    val buf = ByteArray(8192)
                    while (true) {
                        val read = input.read(buf)
                        if (read <= 0) break
                        out.write(buf, 0, read); written += read
                    }
                }
            }
            if (written != file.length()) {
                contentResolver.delete(uri, null, null); return false
            }
            val done = ContentValues().apply { put(MediaStore.MediaColumns.IS_PENDING, 0) }
            contentResolver.update(uri, done, null, null)
            true
        } catch (_: Exception) { false }
    }
    private fun writeMeta(dir: File, name: String, pages: Int) {
        val meta = JSONObject()
        meta.put("name", name); meta.put("pages", pages)
        meta.put("created", System.currentTimeMillis())
        File(dir, "meta.json").writeText(meta.toString())
    }
    private data class ScanItem(val dir: File, val name: String, val pages: Int,
                                val created: Long, val sizeKb: Long)
    private fun loadScans(applySearch: Boolean = false): List<ScanItem> {
        val items = mutableListOf<ScanItem>()
        scansDir().listFiles()?.filter { it.isDirectory &&
            (File(it, "meta.json").exists() || File(it, "page_1.jpg").exists()) }?.forEach { dir ->
            try {
                val metaFile = File(dir, "meta.json")
                val meta = if (metaFile.exists()) JSONObject(metaFile.readText()) else JSONObject()
                val pdf = File(dir, "doc.pdf")
                items.add(ScanItem(dir, meta.optString("name", dir.name),
                    meta.optInt("pages", 0), meta.optLong("created", dir.lastModified()),
                    if (pdf.exists()) pdf.length() / 1024 else 0))
            } catch (_: Exception) {}
        }
        return items
            .filter { !applySearch || searchQuery.isEmpty() || it.name.lowercase(Locale.ROOT).contains(searchQuery) }
            .sortedByDescending { it.created }
    }
    private fun rewritePages(item: ScanItem, order: List<Int>) {
        val tmp = File(item.dir, "tmp_${System.currentTimeMillis()}").apply { mkdirs() }
        order.forEachIndexed { idx, page ->
            File(item.dir, "page_$page.jpg").copyTo(File(tmp, "page_${idx + 1}.jpg"), overwrite = true)
        }
        // verify tmp complete before deleting originals
        val ok = order.indices.all { File(tmp, "page_${it + 1}.jpg").length() > 0 }
        if (!ok) { tmp.deleteRecursively(); throw IllegalStateException("Page copy fail") }
        for (i in 1..item.pages) {
            File(item.dir, "page_$i.jpg").delete()
            File(item.dir, "page_${i}_orig.jpg").delete()
        }
        order.indices.forEach { idx ->
            File(tmp, "page_${idx + 1}.jpg").copyTo(File(item.dir, "page_${idx + 1}.jpg"), overwrite = true)
        }
        tmp.deleteRecursively()
        val metaFile = File(item.dir, "meta.json")
        val meta = if (metaFile.exists()) JSONObject(metaFile.readText()) else JSONObject()
        meta.put("pages", order.size)
        metaFile.writeText(meta.toString())
        buildPdfFromPages(item.dir, order.size, File(item.dir, "doc.pdf"))
        saveToMediaStore(File(item.dir, "doc.pdf"), "${item.name}.pdf",
            "application/pdf", "Documents/ATLAS Scanner")
    }

    // ---------- Compress / Rotate / PDF to Images / Page numbers ----------
    private fun compressDialog(item: ScanItem) {
        val levels = arrayOf("Low — chhoto size (1200px, q50)", "Medium (1600px, q65)", "High (2000px, q80)")
        AlertDialog.Builder(this).setTitle("Compress — ${item.name} (${item.sizeKb} KB)")
            .setItems(levels) { _, which ->
                val (maxW, q) = when (which) { 0 -> 1200 to 50; 1 -> 1600 to 65; else -> 2000 to 80 }
                compressScan(item, maxW, q)
            }.show()
    }
    private fun compressScan(item: ScanItem, maxW: Int, quality: Int) {
        toast("Compress hochhe...")
        Thread {
            try {
                val beforeKb = File(item.dir, "doc.pdf").length() / 1024
                val dir = newScanDir()
                for (i in 1..item.pages) {
                    val src = File(item.dir, "page_$i.jpg")
                    if (!src.exists()) continue
                    var bmp = BitmapFactory.decodeFile(src.absolutePath) ?: continue
                    if (bmp.width > maxW) {
                        val h = bmp.height * maxW / bmp.width
                        val scaled = Bitmap.createScaledBitmap(bmp, maxW, h, true)
                        bmp.recycle(); bmp = scaled
                    }
                    FileOutputStream(File(dir, "page_$i.jpg")).use {
                        bmp.compress(Bitmap.CompressFormat.JPEG, quality, it)
                    }
                    bmp.recycle()
                }
                val pdfFile = File(dir, "doc.pdf")
                buildPdfFromPages(dir, item.pages, pdfFile)
                val name = "${item.name} (compressed)"
                saveToMediaStore(pdfFile, "$name.pdf", "application/pdf", "Documents/ATLAS Scanner")
                writeMeta(dir, name, item.pages)
                val afterKb = pdfFile.length() / 1024
                runOnUiThread {
                    toast("Compress hoise: $beforeKb KB → $afterKb KB (original ache)")
                    loadItem(dir)?.let { showDoc(it) } ?: showHome()
                }
            } catch (e: Exception) {
                runOnUiThread { toast("Compress fail: ${e.message}") }
            }
        }.start()
    }
    private fun rotatePages(item: ScanItem) {
        Thread {
            try {
                for (i in 1..item.pages) {
                    val f = File(item.dir, "page_$i.jpg")
                    if (!f.exists()) continue
                    val bmp = BitmapFactory.decodeFile(f.absolutePath) ?: continue
                    val matrix = Matrix().apply { postRotate(90f) }
                    val rotated = Bitmap.createBitmap(bmp, 0, 0, bmp.width, bmp.height, matrix, true)
                    FileOutputStream(f).use { rotated.compress(Bitmap.CompressFormat.JPEG, 92, it) }
                    File(item.dir, "page_${i}_orig.jpg").delete()
                    bmp.recycle(); rotated.recycle()
                }
                rebuildPdf(item)
                runOnUiThread { toast("Rotate hoise"); showDoc(loadItem(item.dir) ?: item) }
            } catch (e: Exception) {
                runOnUiThread { toast("Rotate fail: ${e.message}") }
            }
        }.start()
    }
    private fun pdfToImages(item: ScanItem) {
        Thread {
            try {
                var saved = 0; var total = 0
                for (i in 1..item.pages) {
                    val f = File(item.dir, "page_$i.jpg")
                    if (f.exists()) {
                        total++
                        if (saveToMediaStore(f, "${item.name}_page_$i.jpg",
                                "image/jpeg", "Pictures/ATLAS Scanner")) saved++
                    }
                }
                runOnUiThread {
                    toast(if (total == 0) "Page nai, image save hoy nai"
                    else "$saved/$total page JPG gallery-te save hoise (Pictures/ATLAS Scanner)")
                }
            } catch (e: Exception) {
                runOnUiThread { toast("Fail: ${e.message}") }
            }
        }.start()
    }
    private fun addPageNumbers(item: ScanItem) {
        Thread {
            try {
                for (i in 1..item.pages) {
                    val f = File(item.dir, "page_$i.jpg")
                    if (!f.exists()) continue
                    val src = BitmapFactory.decodeFile(f.absolutePath) ?: continue
                    val bmp = src.copy(Bitmap.Config.ARGB_8888, true); src.recycle()
                    val canvas = Canvas(bmp)
                    val paint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
                        color = ink; textSize = bmp.width / 28f
                        typeface = Typeface.DEFAULT_BOLD; textAlign = Paint.Align.CENTER
                    }
                    val label = "$i / ${item.pages}"
                    val tw = paint.measureText(label)
                    val bgPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
                        color = Color.argb(200, 255, 255, 255)
                    }
                    canvas.drawRoundRect(bmp.width / 2f - tw / 2 - 24,
                        bmp.height - paint.textSize - 44, bmp.width / 2f + tw / 2 + 24,
                        bmp.height - 16f, 24f, 24f, bgPaint)
                    canvas.drawText(label, bmp.width / 2f, bmp.height - 28f, paint)
                    FileOutputStream(f).use { bmp.compress(Bitmap.CompressFormat.JPEG, 92, it) }
                    bmp.recycle()
                }
                rebuildPdf(item)
                runOnUiThread { toast("Page number bosano hoise"); showDoc(loadItem(item.dir) ?: item) }
            } catch (e: Exception) {
                runOnUiThread { toast("Fail: ${e.message}") }
            }
        }.start()
    }

    // ---------- Share sheet (video) ----------
    private fun pdfFileName(item: ScanItem): String {
        val base = item.name.trim().removeSuffix(".pdf").removeSuffix(".PDF")
            .replace("/", "-").replace(":", ".").ifEmpty { "ATLAS Scanner" }
        return "$base.pdf"
    }
    private fun pdfUri(item: ScanItem): Uri? {
        val pdf = File(item.dir, "doc.pdf")
        if (!pdf.exists()) { toast("PDF file nai"); return null }
        // Send korar somoy file name hobe "<doc name>.pdf"
        val shareDir = File(cacheDir, "updates/share").apply { mkdirs() }
        val named = File(shareDir, pdfFileName(item))
        try { pdf.copyTo(named, overwrite = true) } catch (_: Exception) {
            return FileProvider.getUriForFile(this, "com.atlas.scanner.fileprovider", pdf)
        }
        return FileProvider.getUriForFile(this, "com.atlas.scanner.fileprovider", named)
    }
    private fun shareSheet(item: ScanItem) {
        screen = "share"
        // Confirm-then-save: user review grid dekhe Share-e asholeই ekhane
        // PDF+JPG public gallery/Documents-e save hobe (ekbar-i, flag diye double-save rokhte).
        if (!publiclySaved.contains(item.dir.name)) {
            publiclySaved.add(item.dir.name)
            val displayName = item.name
            val pdfFile = File(item.dir, "doc.pdf")
            Thread {
                try {
                    saveToMediaStore(pdfFile, "$displayName.pdf", "application/pdf", "Documents/ATLAS Scanner")
                    if (prefs().getBoolean("save_jpg", true)) {
                        for (n in 1..item.pages) {
                            saveToMediaStore(File(item.dir, "page_$n.jpg"),
                                "${displayName}_page_$n.jpg", "image/jpeg", "Pictures/ATLAS Scanner")
                        }
                    }
                } catch (_: Exception) {}
            }.start()
        }
        val body = col(); body.setPadding(dp(16), dp(14), dp(16), dp(20))
        val top = row(); top.gravity = Gravity.CENTER_VERTICAL
        val title = text(item.name + "  ✎", 17f, Color.WHITE, true)
        title.maxLines = 1; title.ellipsize = android.text.TextUtils.TruncateAt.END
        title.layoutParams = lp(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
        title.setOnClickListener { rename(item) { shareSheet(loadItem(item.dir) ?: item) } }
        top.addView(title)
        val close = icon(R.drawable.ic_close, 22, Color.WHITE)
        close.layoutParams = lp(dp(38), dp(38)); close.setPadding(dp(8), dp(8), dp(8), dp(8))
        close.background = bg(darkCard, 999)
        close.setOnClickListener { showDoc(item) }
        top.addView(close)
        body.addView(top)
        val preview = ImageView(this); preview.scaleType = ImageView.ScaleType.FIT_CENTER
        preview.layoutParams = lp(ViewGroup.LayoutParams.MATCH_PARENT, dp(300)).apply {
            topMargin = dp(16); bottomMargin = dp(16)
        }
        decodeSampled(File(item.dir, "page_1.jpg"), 900)?.let { preview.setImageBitmap(it) }
        body.addView(preview)

        val shareCard = col(); shareCard.background = bg(darkPanel, 12)
        shareCard.setPadding(dp(14), dp(12), dp(14), dp(14))
        val shHead = row()
        val shLabel = text("Share", 14f, greyTxt)
        shLabel.layoutParams = lp(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
        shHead.addView(shLabel)
        shHead.addView(text("PDF name: " + pdfFileName(item), 12f, teal))
        shareCard.addView(shHead)
        val apps = row(); apps.setPadding(0, dp(14), 0, 0)
        fun app(label: String, letter: String, color: String, fn: () -> Unit): LinearLayout {
            val c = col(); c.gravity = Gravity.CENTER_HORIZONTAL
            c.layoutParams = lp(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
            val tile = FrameLayout(this)
            tile.background = bg(Color.WHITE, 12)
            tile.layoutParams = lp(dp(56), dp(56))
            val l = text(letter, 22f, Color.parseColor(color), true)
            l.gravity = Gravity.CENTER
            tile.addView(l, FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT))
            c.addView(tile)
            c.addView(text(label, 12f, Color.WHITE).apply {
                gravity = Gravity.CENTER; setPadding(0, dp(6), 0, 0) })
            c.setOnClickListener { fn() }
            return c
        }
        apps.addView(app("WhatsApp", "W", "#25D366") { sharePdfTo(item, "com.whatsapp") })
        apps.addView(app("Gmail", "M", "#EA4335") { sharePdfTo(item, "com.google.android.gm") })
        apps.addView(app("Send to PC", "PC", "#E5484D") { sharePdf(item) })
        apps.addView(app("Copy Link", "∞", "#4A93EF") {
            toast("Cloud link nai — PDF share koro, file phone-ei ache") })
        shareCard.addView(apps)
        body.addView(shareCard)

        body.addView(text("More Sharing Options", 15f, greyTxt).apply {
            setPadding(0, dp(20), 0, dp(8)) })
        val moreCard = col(); moreCard.background = bg(darkPanel, 12)
        fun opt(res: Int, label: String, fn: () -> Unit) {
            val r = row(); r.gravity = Gravity.CENTER_VERTICAL
            r.setPadding(dp(16), dp(16), dp(16), dp(16))
            val g = icon(res, 24, Color.WHITE)
            g.layoutParams = lp(dp(30), dp(30)).apply { rightMargin = dp(14) }
            r.addView(g)
            r.addView(text(label, 16f, Color.WHITE))
            r.setOnClickListener { fn() }
            moreCard.addView(r)
        }
        opt(R.drawable.ic_pdf, "Share as PDF") { sharePdf(item) }
        opt(R.drawable.ic_word, "Share as Word") { ocrToWord(item) }
        opt(R.drawable.ic_image, "Share as Images") { shareJpgs(item) }
        opt(R.drawable.ic_import_images, "Share as Long Image") { shareLongImage(item) }
        opt(R.drawable.ic_import, "Save to Gallery") { pdfToImages(item) }
        body.addView(moreCard)
        setContentView(darkRoot("Files", body, fab = false, nav = false))
    }
    private fun sharePdfTo(item: ScanItem, pkg: String) {
        val uri = pdfUri(item) ?: return
        val intent = Intent(Intent.ACTION_SEND).apply {
            type = "application/pdf"; setPackage(pkg)
            putExtra(Intent.EXTRA_STREAM, uri)
            putExtra(Intent.EXTRA_SUBJECT, pdfFileName(item))
            putExtra(Intent.EXTRA_TITLE, pdfFileName(item))
            addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION)
        }
        try { startActivity(intent) } catch (_: Exception) { sharePdf(item) }
    }
    private fun sharePdf(item: ScanItem) {
        val uri = pdfUri(item) ?: return
        val intent = Intent(Intent.ACTION_SEND).apply {
            type = "application/pdf"
            putExtra(Intent.EXTRA_STREAM, uri)
            putExtra(Intent.EXTRA_SUBJECT, pdfFileName(item))
            putExtra(Intent.EXTRA_TITLE, pdfFileName(item))
            addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION)
        }
        startActivity(Intent.createChooser(intent, "Share PDF"))
    }
    private fun openPdf(item: ScanItem) {
        val uri = pdfUri(item) ?: return
        val intent = Intent(Intent.ACTION_VIEW).apply {
            setDataAndType(uri, "application/pdf")
            addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION)
        }
        try { startActivity(intent) } catch (_: Exception) { toast("PDF kholar app nai phone-e") }
    }
    private fun shareJpgs(item: ScanItem) {
        val uris = ArrayList<Uri>()
        for (i in 1..item.pages) {
            val f = File(item.dir, "page_$i.jpg")
            if (f.exists()) uris.add(FileProvider.getUriForFile(this, "com.atlas.scanner.fileprovider", f))
        }
        if (uris.isEmpty()) { toast("Page JPG nai"); return }
        val intent = Intent(Intent.ACTION_SEND_MULTIPLE).apply {
            type = "image/jpeg"
            putParcelableArrayListExtra(Intent.EXTRA_STREAM, uris)
            addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION)
        }
        startActivity(Intent.createChooser(intent, "Share pages"))
    }
    private fun shareLongImage(item: ScanItem) {
        Thread {
            try {
                val pages = (1..item.pages).mapNotNull {
                    decodeSampled(File(item.dir, "page_$it.jpg"), 1080)
                }
                if (pages.isEmpty()) throw IllegalStateException("Page nai")
                val width = pages.maxOf { it.width }
                val scaled = pages.map {
                    if (it.width == width) it
                    else Bitmap.createScaledBitmap(it, width, it.height * width / it.width, true)
                }
                val totalH = min(30000, scaled.sumOf { it.height })
                val longBmp = Bitmap.createBitmap(width, totalH, Bitmap.Config.ARGB_8888)
                val canvas = Canvas(longBmp); canvas.drawColor(Color.WHITE)
                var y = 0
                for (p in scaled) {
                    if (y >= totalH) break
                    canvas.drawBitmap(p, 0f, y.toFloat(), null); y += p.height
                }
                val out = File(cacheDir, "updates").apply { mkdirs() }
                val file = File(out, "long_${System.currentTimeMillis()}.jpg")
                FileOutputStream(file).use { longBmp.compress(Bitmap.CompressFormat.JPEG, 90, it) }
                val uri = FileProvider.getUriForFile(this, "com.atlas.scanner.fileprovider", file)
                runOnUiThread {
                    val intent = Intent(Intent.ACTION_SEND).apply {
                        type = "image/jpeg"
                        putExtra(Intent.EXTRA_STREAM, uri)
                        addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION)
                    }
                    startActivity(Intent.createChooser(intent, "Share Long Image"))
                }
            } catch (e: Exception) {
                runOnUiThread { toast("Long image fail: ${e.message}") }
            }
        }.start()
    }

    // ---------- More / rename / delete ----------
    private fun showMore(item: ScanItem) {
        val options = arrayOf("Open", "Edit Pages (filter)", "Rename", "Share", "OCR / Extract Text",
            "Page Manager", "Watermark", "Fill & Sign", "Compress", "Rotate Pages",
            "PDF to Images", "Page Numbers", "Lock PDF", "Delete")
        AlertDialog.Builder(this).setTitle(item.name).setItems(options) { _, which ->
            when (which) {
                0 -> showDoc(item)
                1 -> if (item.pages > 0) editPage(item, 1)
                2 -> rename(item) { showHome() }
                3 -> shareSheet(item)
                4 -> runOcr(item)
                5 -> pageManager(item)
                6 -> watermarkScreen(item)
                7 -> fillSign(item)
                8 -> compressDialog(item)
                9 -> rotatePages(item)
                10 -> pdfToImages(item)
                11 -> addPageNumbers(item)
                12 -> lockDialog(File(item.dir, "doc.pdf"), item.name)
                13 -> confirmDelete(item)
            }
        }.show()
    }
    private fun rename(item: ScanItem, done: () -> Unit) {
        val input = EditText(this)
        input.setText(item.name); input.setSelection(item.name.length)
        AlertDialog.Builder(this).setTitle("Title").setView(input)
            .setNeutralButton("Settings") { _, _ ->
                val fmt = prefs().getString("name_format", "date")
                AlertDialog.Builder(this).setTitle("Naming format")
                    .setSingleChoiceItems(arrayOf("Prefix + date", "Prefix + serial"),
                        if (fmt == "serial") 1 else 0) { d, w ->
                        prefs().edit().putString("name_format",
                            if (w == 1) "serial" else "date").apply(); d.dismiss()
                    }.show()
            }
            .setPositiveButton("Save") { _, _ ->
                val newName = input.text.toString().trim()
                if (newName.isNotEmpty()) {
                    try {
                        val metaFile = File(item.dir, "meta.json")
                        val meta = if (metaFile.exists()) JSONObject(metaFile.readText()) else JSONObject()
                        meta.put("name", newName)
                        metaFile.writeText(meta.toString())
                    } catch (_: Exception) {}
                    done()
                }
            }.setNegativeButton("Cancel", null).show()
    }
    private fun confirmDelete(item: ScanItem) {
        AlertDialog.Builder(this).setTitle("Delete scan?")
            .setMessage("${item.name} delete hobe. Documents/ATLAS Scanner-er PDF copy theke jabe.")
            .setPositiveButton("Delete") { _, _ ->
                item.dir.deleteRecursively(); toast("Delete hoise"); showHome()
            }.setNegativeButton("Cancel", null).show()
    }

    // ---------- OCR / To Word ----------
    private fun ocrText(item: ScanItem, done: (String) -> Unit) {
        Thread {
            try {
                val recognizer = TextRecognition.getClient(TextRecognizerOptions.DEFAULT_OPTIONS)
                val sb = StringBuilder()
                for (i in 1..item.pages) {
                    val f = File(item.dir, "page_$i.jpg")
                    if (!f.exists()) continue
                    val image = InputImage.fromFilePath(this, Uri.fromFile(f))
                    val result = Tasks.await(recognizer.process(image))
                    if (item.pages > 1) sb.append("--- Page $i ---\n")
                    sb.append(result.text).append("\n\n")
                }
                recognizer.close()
                runOnUiThread { done(sb.toString().trim()) }
            } catch (e: Exception) {
                runOnUiThread { toast("OCR fail: ${e.message}") }
            }
        }.start()
    }
    private fun runOcr(item: ScanItem) {
        if (item.pages == 0) { toast("Page nai, OCR hobe na"); return }
        toast("OCR hochhe...")
        ocrText(item) { showOcrText(item, it) }
    }
    private fun ocrToWord(item: ScanItem) {
        if (item.pages == 0) { toast("Page nai"); return }
        toast("Word file banachhe (OCR)...")
        ocrText(item) { text ->
            try {
                val dir = File(cacheDir, "updates").apply { mkdirs() }
                val file = File(dir, "${item.name.replace("/", "-")}.doc")
                file.writeText(text)
                val uri = FileProvider.getUriForFile(this, "com.atlas.scanner.fileprovider", file)
                val intent = Intent(Intent.ACTION_SEND).apply {
                    type = "application/msword"
                    putExtra(Intent.EXTRA_STREAM, uri)
                    addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION)
                }
                startActivity(Intent.createChooser(intent, "Share as Word"))
            } catch (e: Exception) {
                toast("Word fail: ${e.message}")
            }
        }
    }
    private fun showOcrText(item: ScanItem, ocrText: String) {
        val shown = if (ocrText.isEmpty()) {
            "Text pawa jay nai. (OCR English/print text-e best; Bangla handwriting-e durbol.)"
        } else ocrText
        val tv = TextView(this)
        tv.text = shown; tv.textSize = 14f; tv.setTextColor(ink)
        tv.setPadding(dp(20), dp(12), dp(20), dp(12)); tv.setTextIsSelectable(true)
        val scroll = ScrollView(this); scroll.addView(tv)
        AlertDialog.Builder(this).setTitle("OCR Text — ${item.name}").setView(scroll)
            .setPositiveButton("Copy") { _, _ ->
                val cm = getSystemService(Context.CLIPBOARD_SERVICE) as ClipboardManager
                cm.setPrimaryClip(ClipData.newPlainText("ATLAS Scanner OCR", ocrText))
                toast("Copy hoise")
            }
            .setNeutralButton("Share") { _, _ ->
                val intent = Intent(Intent.ACTION_SEND).apply {
                    type = "text/plain"; putExtra(Intent.EXTRA_TEXT, ocrText)
                }
                startActivity(Intent.createChooser(intent, "Share text"))
            }
            .setNegativeButton("Close", null).show()
    }

    // ---------- QR ----------
    private fun pickQrImage() {
        val options = arrayOf("Camera diye photo", "Gallery theke photo")
        AlertDialog.Builder(this).setTitle("QR / Barcode").setItems(options) { _, which ->
            val intent = if (which == 0) Intent(MediaStore.ACTION_IMAGE_CAPTURE)
            else Intent(Intent.ACTION_GET_CONTENT).apply { type = "image/*" }
            try { startActivityForResult(intent, REQ_QR) } catch (_: Exception) { toast("Khola jay nai") }
        }.show()
    }
    private fun decodeQr(data: Intent?) {
        Thread {
            try {
                val bmp: Bitmap? = when {
                    data?.data != null -> contentResolver.openInputStream(data.data!!)?.use {
                        BitmapFactory.decodeStream(it)
                    }
                    else -> @Suppress("DEPRECATION") data?.extras?.get("data") as? Bitmap
                }
                if (bmp == null) { runOnUiThread { toast("Photo pawa jay nai") }; return@Thread }
                val scanner = BarcodeScanning.getClient()
                val barcodes = Tasks.await(scanner.process(InputImage.fromBitmap(bmp, 0)))
                scanner.close()
                runOnUiThread {
                    if (barcodes.isEmpty()) toast("QR/barcode pawa jay nai, clear photo dao")
                    else showQrResult(barcodes)
                }
            } catch (e: Exception) {
                runOnUiThread { toast("QR fail: ${e.message}") }
            }
        }.start()
    }
    private fun showQrResult(barcodes: List<Barcode>) {
        val value = barcodes.first().rawValue ?: barcodes.first().displayValue ?: ""
        AlertDialog.Builder(this).setTitle("QR / Barcode result").setMessage(value)
            .setPositiveButton("Copy") { _, _ ->
                val cm = getSystemService(Context.CLIPBOARD_SERVICE) as ClipboardManager
                cm.setPrimaryClip(ClipData.newPlainText("ATLAS Scanner QR", value))
                toast("Copy hoise")
            }
            .setNeutralButton("Open") { _, _ ->
                try { startActivity(Intent(Intent.ACTION_VIEW, Uri.parse(value))) }
                catch (_: Exception) { toast("Link khola jay nai") }
            }
            .setNegativeButton("Close", null).show()
    }

    // ---------- Activity result ----------
    @Deprecated("Deprecated in Java")
    override fun onActivityResult(requestCode: Int, resultCode: Int, data: Intent?) {
        super.onActivityResult(requestCode, resultCode, data)
        if (resultCode != RESULT_OK || data == null) return
        when (requestCode) {
            REQ_GALLERY -> {
                val uris = mutableListOf<Uri>()
                data.clipData?.let { clip ->
                    for (i in 0 until clip.itemCount) uris.add(clip.getItemAt(i).uri)
                }
                if (uris.isEmpty()) data.data?.let { uris.add(it) }
                if (uris.isNotEmpty()) { imageQueue.addAll(uris); imageSerialScreen() }
            }
            REQ_QR -> decodeQr(data)
            REQ_IMPORT_PDF -> {
                val uri = data.data ?: return
                val fn = pendingImport; pendingImport = null
                importPdf(uri) { item -> fn?.invoke(item) ?: showDoc(item) }
            }
            REQ_FILE -> {
                val uri = data.data ?: return
                val fn = pendingPdfFile; pendingPdfFile = null
                val name = displayName(uri)
                Thread {
                    try {
                        val tmp = File(cacheDir, "picked_${System.currentTimeMillis()}")
                        contentResolver.openInputStream(uri)?.use { input ->
                            FileOutputStream(tmp).use { input.copyTo(it) }
                        } ?: throw IllegalStateException("File pora jay nai")
                        runOnUiThread { fn?.invoke(tmp, name) }
                    } catch (e: Exception) {
                        runOnUiThread { toast("File fail: ${e.message}") }
                    }
                }.start()
            }
            REQ_COMPRESS_IMG -> data.data?.let { compressImageScreen(it) }
            REQ_RETAKE -> {
                val uri = data.data ?: return
                val target = retakeTarget ?: return
                retakeTarget = null
                Thread {
                    try {
                        val bmp = decodeUriOriented(uri, 3000)
                            ?: throw IllegalStateException("Photo pora jay nai")
                        val f = File(target.first.dir, "page_${target.second}.jpg")
                        FileOutputStream(f).use { bmp.compress(Bitmap.CompressFormat.JPEG, 92, it) }
                        File(target.first.dir, "page_${target.second}_orig.jpg").delete()
                        rebuildPdf(target.first)
                        runOnUiThread {
                            toast("Page replace hoise")
                            editPage(loadItem(target.first.dir) ?: target.first, target.second)
                        }
                    } catch (e: Exception) {
                        runOnUiThread { toast("Retake fail: ${e.message}") }
                    }
                }.start()
            }
            REQ_SCAN -> {
                val result = GmsDocumentScanningResult.fromActivityResultIntent(data) ?: return
                saveResult(result)
            }
        }
    }

    // ---------- Update check ----------
    private fun checkForUpdate(manual: Boolean = false) {
        if (manual) runOnUiThread { toast("Checking...") }
        Thread {
            try {
                val conn = URL("https://atlascourses.com/app-update/atlas-scanner.json?t=" + System.currentTimeMillis())
                    .openConnection() as HttpURLConnection
                conn.connectTimeout = 8000; conn.readTimeout = 8000
                conn.requestMethod = "GET"
                conn.setRequestProperty("User-Agent", "ATLASScanner")
                val code = conn.responseCode
                if (code !in 200..299) throw Exception("HTTP $code")
                val json = JSONObject(conn.inputStream.bufferedReader().readText())
                val latest = json.optInt("versionCode", 0)
                val apkUrl = json.optString("apkUrl", "")
                runOnUiThread {
                    val cur = try { packageManager.getPackageInfo(packageName, 0).longVersionCode.toInt() } catch (_: Exception) { 0 }
                    if (latest > cur && apkUrl.isNotEmpty()) {
                        showUpdateDialog(json.optString("versionName"), apkUrl)
                    } else if (manual) {
                        toast("Latest version-ei acho (" + (try { packageManager.getPackageInfo(packageName, 0).versionName } catch (_: Exception) { "" }) + ")")
                    }
                }
            } catch (e: Exception) {
                android.util.Log.e("ATLAS_UPDATE", "checkForUpdate failed", e)
                if (manual) runOnUiThread { toast("Update check fail: ${e.javaClass.simpleName}: ${e.message}") }
            }
        }.start()
    }

    private fun showUpdateDialog(versionName: String, apkUrl: String) {
        val pad = dp(24)
        val root = col(); root.setPadding(pad, pad, pad, dp(12))
        val icon = ImageView(this); icon.setImageResource(R.mipmap.ic_launcher)
        icon.layoutParams = lp(dp(56), dp(56)).apply { bottomMargin = dp(14) }
        root.addView(icon)
        val title = text("Notun Update Available", 19f, Color.WHITE, true)
        title.setPadding(0, 0, 0, dp(6)); root.addView(title)
        val msg = text("ATLAS Scanner $versionName ready ache. Ekhoni update kore niche —\nnotun feature o bug fix thakbe.", 14f, Color.parseColor("#BDBDBD"))
        msg.setPadding(0, 0, 0, dp(18)); root.addView(msg)
        val progressRow = row(); progressRow.visibility = View.GONE
        val progressBar = android.widget.ProgressBar(this, null, android.R.attr.progressBarStyleHorizontal)
        progressBar.max = 100; progressBar.layoutParams = lp(0, dp(6), 1f)
        progressBar.progressTintList = android.content.res.ColorStateList.valueOf(teal)
        progressBar.progressBackgroundTintList = android.content.res.ColorStateList.valueOf(Color.parseColor("#3A3A3C"))
        progressRow.addView(progressBar)
        val progressTxt = text("0%", 12f, Color.parseColor("#BDBDBD"))
        progressTxt.setPadding(dp(8), 0, 0, 0); progressRow.addView(progressTxt)
        progressRow.setPadding(0, 0, 0, dp(12)); root.addView(progressRow)

        val dialog = AlertDialog.Builder(this, android.R.style.Theme_Material_Dialog_Alert).setView(root).setCancelable(true).create()
        dialog.window?.setBackgroundDrawableResource(android.R.color.transparent)

        val btnRow = row(); btnRow.gravity = Gravity.END
        val later = text("Pore", 15f, Color.parseColor("#BDBDBD"), true)
        later.setPadding(dp(16), dp(10), dp(16), dp(10))
        later.setOnClickListener { dialog.dismiss() }
        val update = text("Update Koro", 15f, Color.WHITE, true)
        update.background = bg(teal, 8); update.setPadding(dp(20), dp(10), dp(20), dp(10))
        update.setOnClickListener {
            update.isEnabled = false; update.alpha = 0.6f; later.visibility = View.GONE
            progressRow.visibility = View.VISIBLE
            downloadAndInstallApk(apkUrl) { pct ->
                runOnUiThread { progressBar.progress = pct; progressTxt.text = "$pct%" }
            }
        }
        btnRow.addView(later); val sp = View(this); sp.layoutParams = lp(dp(8), dp(1)); btnRow.addView(sp)
        btnRow.addView(update)
        root.addView(btnRow)
        root.background = bg(Color.parseColor("#1C1C1E"), 16)
        dialog.show()
    }

    private fun downloadAndInstallApk(apkUrl: String, onProgress: (Int) -> Unit) {
        Thread {
            try {
                val conn = URL(apkUrl).openConnection() as HttpURLConnection
                conn.connectTimeout = 15000; conn.readTimeout = 15000
                conn.instanceFollowRedirects = true
                val total = conn.contentLength
                val outFile = File(cacheDir, "update.apk")
                conn.inputStream.use { input ->
                    FileOutputStream(outFile).use { output ->
                        val buf = ByteArray(8192); var read: Int; var done = 0L
                        while (input.read(buf).also { read = it } != -1) {
                            output.write(buf, 0, read); done += read
                            if (total > 0) onProgress((done * 100 / total).toInt())
                        }
                    }
                }
                runOnUiThread {
                    val uri = FileProvider.getUriForFile(this, "com.atlas.scanner.fileprovider", outFile)
                    val intent = Intent(Intent.ACTION_VIEW).apply {
                        setDataAndType(uri, "application/vnd.android.package-archive")
                        addFlags(Intent.FLAG_ACTIVITY_NEW_TASK or Intent.FLAG_GRANT_READ_URI_PERMISSION)
                    }
                    try { startActivity(intent) }
                    catch (e: Exception) { toast("Install khola jay nai: ${e.message}") }
                }
            } catch (e: Exception) {
                runOnUiThread { toast("Download fail: ${e.message}") }
            }
        }.start()
    }

    companion object {
        private const val REQ_SCAN = 1001
        private const val REQ_GALLERY = 1002
        private const val REQ_QR = 1003
        private const val REQ_IMPORT_PDF = 1004
        private const val REQ_FILE = 1005
        private const val REQ_COMPRESS_IMG = 1006
        private const val REQ_RETAKE = 1007
        private const val REQ_CAMERA_PERM = 1008
    }
}
