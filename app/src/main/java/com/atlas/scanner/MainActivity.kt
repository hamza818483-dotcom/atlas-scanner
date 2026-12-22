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
import android.graphics.Matrix
import android.graphics.Paint
import android.graphics.Path
import android.graphics.Color
import android.graphics.Typeface
import android.graphics.drawable.GradientDrawable
import android.net.Uri
import android.os.Bundle
import android.provider.MediaStore
import android.text.Editable
import android.text.TextWatcher
import android.view.Gravity
import android.view.View
import android.view.ViewGroup
import android.widget.Button
import android.widget.EditText
import android.widget.ImageView
import android.widget.LinearLayout
import android.widget.ScrollView
import android.widget.Switch
import android.widget.TextView
import android.widget.Toast
import androidx.core.content.FileProvider
import com.google.android.gms.tasks.Tasks
import com.google.mlkit.vision.common.InputImage
import com.google.mlkit.vision.documentscanner.GmsDocumentScannerOptions
import com.google.mlkit.vision.documentscanner.GmsDocumentScannerOptions.RESULT_FORMAT_JPEG
import com.google.mlkit.vision.documentscanner.GmsDocumentScannerOptions.RESULT_FORMAT_PDF
import com.google.mlkit.vision.documentscanner.GmsDocumentScannerOptions.SCANNER_MODE_FULL
import com.google.mlkit.vision.documentscanner.GmsDocumentScanning
import com.google.mlkit.vision.documentscanner.GmsDocumentScanningResult
import com.google.mlkit.vision.text.TextRecognition
import com.google.mlkit.vision.text.latin.TextRecognizerOptions
import com.google.mlkit.vision.barcode.BarcodeScanning
import com.google.mlkit.vision.barcode.common.Barcode
import org.json.JSONObject
import java.io.File
import java.io.FileOutputStream
import java.net.HttpURLConnection
import java.net.URL
import java.text.SimpleDateFormat
import java.util.Date
import java.util.Locale

class MainActivity : Activity() {

    private val green = Color.parseColor("#0B6B4F")
    private val ink = Color.parseColor("#0F172A")
    private val muted = Color.parseColor("#64748B")
    private val bgGrey = Color.parseColor("#EBEBEB")
    private val border = Color.parseColor("#E2E8F0")

    private lateinit var listLayout: LinearLayout
    private lateinit var countText: TextView
    private var pendingPrefix = "Scan"
    private var searchQuery = ""

    private fun dp(v: Int) = (v * resources.displayMetrics.density).toInt()
    private fun prefs() = getSharedPreferences("atlas_scanner", Context.MODE_PRIVATE)
    private fun scansDir(): File = File(filesDir, "scans").apply { mkdirs() }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        buildUi()
        refreshList()
        checkForUpdate()
    }

    override fun onResume() {
        super.onResume()
        if (::listLayout.isInitialized) refreshList()
    }

    // ---------------- UI ----------------

    private fun card(): LinearLayout {
        val l = LinearLayout(this)
        l.orientation = LinearLayout.VERTICAL
        val bg = GradientDrawable()
        bg.setColor(Color.WHITE)
        bg.cornerRadius = dp(16).toFloat()
        bg.setStroke(1, border)
        l.background = bg
        l.setPadding(dp(16), dp(14), dp(16), dp(14))
        val lp = LinearLayout.LayoutParams(
            ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT
        )
        lp.bottomMargin = dp(10)
        l.layoutParams = lp
        return l
    }

    private fun text(s: String, size: Float, color: Int, bold: Boolean = false): TextView {
        val t = TextView(this)
        t.text = s
        t.textSize = size
        t.setTextColor(color)
        if (bold) t.typeface = Typeface.DEFAULT_BOLD
        return t
    }

    private fun pillButton(label: String, filled: Boolean): Button {
        val b = Button(this)
        b.text = label
        b.textSize = 14f
        b.isAllCaps = false
        b.typeface = Typeface.DEFAULT_BOLD
        val bg = GradientDrawable()
        bg.cornerRadius = dp(999).toFloat()
        if (filled) {
            bg.setColor(green)
            b.setTextColor(Color.WHITE)
        } else {
            bg.setColor(Color.parseColor("#F1F5F9"))
            bg.setStroke(1, border)
            b.setTextColor(ink)
        }
        b.background = bg
        b.setPadding(dp(16), dp(8), dp(16), dp(8))
        return b
    }

    private fun buildUi() {
        val root = LinearLayout(this)
        root.orientation = LinearLayout.VERTICAL
        root.setBackgroundColor(bgGrey)

        // Header (white)
        val header = LinearLayout(this)
        header.orientation = LinearLayout.HORIZONTAL
        header.gravity = Gravity.CENTER_VERTICAL
        header.setBackgroundColor(Color.WHITE)
        header.setPadding(dp(16), dp(14), dp(16), dp(14))
        val logo = ImageView(this)
        logo.setImageResource(R.drawable.atlas_scanner_logo)
        logo.layoutParams = LinearLayout.LayoutParams(dp(42), dp(42))
        header.addView(logo)
        val titleCol = LinearLayout(this)
        titleCol.orientation = LinearLayout.VERTICAL
        titleCol.setPadding(dp(12), 0, 0, 0)
        titleCol.addView(text("ATLAS Scanner", 20f, ink, true))
        titleCol.addView(text("Document scan, PDF, OCR", 12f, muted))
        header.addView(titleCol)
        root.addView(header)

        val scroll = ScrollView(this)
        val body = LinearLayout(this)
        body.orientation = LinearLayout.VERTICAL
        body.setPadding(dp(14), dp(14), dp(14), dp(24))

        // Scan card
        val scanCard = card()
        scanCard.addView(text("Scan", 16f, ink, true))
        val hint = text(
            "Auto page detect, auto capture, crop, filter, shadow clean — ekbare onek page, ek PDF.",
            13f, muted
        )
        hint.setPadding(0, dp(4), 0, dp(12))
        scanCard.addView(hint)

        val scanBtn = pillButton("Scan Document", true)
        scanBtn.layoutParams = LinearLayout.LayoutParams(
            ViewGroup.LayoutParams.MATCH_PARENT, dp(52)
        )
        scanBtn.textSize = 16f
        scanBtn.setOnClickListener { startScan("Scan", 100) }
        scanCard.addView(scanBtn)

        val row = LinearLayout(this)
        row.orientation = LinearLayout.HORIZONTAL
        row.setPadding(0, dp(10), 0, 0)
        val idBtn = pillButton("ID Card", false)
        idBtn.layoutParams = LinearLayout.LayoutParams(0, dp(44), 1f).apply { rightMargin = dp(6) }
        idBtn.setOnClickListener { startScan("ID Card", 2) }
        val bookBtn = pillButton("Book / Notes", false)
        bookBtn.layoutParams = LinearLayout.LayoutParams(0, dp(44), 1f).apply { leftMargin = dp(6) }
        bookBtn.setOnClickListener { startScan("Notes", 100) }
        row.addView(idBtn)
        row.addView(bookBtn)
        scanCard.addView(row)

        val jpgRow = LinearLayout(this)
        jpgRow.orientation = LinearLayout.HORIZONTAL
        jpgRow.gravity = Gravity.CENTER_VERTICAL
        jpgRow.setPadding(0, dp(12), 0, 0)
        val jpgLabel = text("Page JPG-o gallery-te save", 13f, ink)
        jpgLabel.layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
        jpgRow.addView(jpgLabel)
        val jpgSwitch = Switch(this)
        jpgSwitch.isChecked = prefs().getBoolean("save_jpg", true)
        jpgSwitch.setOnCheckedChangeListener { _, checked ->
            prefs().edit().putBoolean("save_jpg", checked).apply()
        }
        jpgRow.addView(jpgSwitch)
        scanCard.addView(jpgRow)
        body.addView(scanCard)


        // PDF24-style toolbox grid
        val toolsCard = card()
        toolsCard.addView(text("PDF Tools", 16f, ink, true))
        val toolsHint = text("Merge, split, compress, OCR, sign — sob tool ek jaygay.", 12f, muted)
        toolsHint.setPadding(0, dp(2), 0, dp(4))
        toolsCard.addView(toolsHint)
        fun toolRow(vararg tools: Pair<String, () -> Unit>) {
            val rowL = LinearLayout(this)
            rowL.orientation = LinearLayout.HORIZONTAL
            rowL.setPadding(0, dp(8), 0, 0)
            tools.forEach { (label, fn) ->
                val b = pillButton(label, false)
                b.textSize = 12f
                b.layoutParams = LinearLayout.LayoutParams(0, dp(48), 1f).apply { rightMargin = dp(6) }
                b.setOnClickListener { fn() }
                rowL.addView(b)
            }
            toolsCard.addView(rowL)
        }
        toolRow(
            "Images to PDF" to { pickGalleryImages() },
            "Merge PDF" to { mergeDialog() },
            "Split PDF" to { pickScan("Split PDF") { extractPageDialog(it) } }
        )
        toolRow(
            "Compress PDF" to { pickScan("Compress PDF") { compressScan(it) } },
            "Rotate PDF" to { pickScan("Rotate PDF") { rotatePages(it) } },
            "OCR PDF" to { pickScan("OCR PDF") { runOcr(it) } }
        )
        toolRow(
            "Watermark" to { pickScan("Watermark") { watermarkDialog(it) } },
            "Sign PDF" to { pickScan("Sign PDF") { signatureDialog(it) } },
            "QR / Barcode" to { pickQrImage() }
        )
        toolRow(
            "PDF to Images" to { pickScan("PDF to Images") { pdfToImages(it) } },
            "Page Numbers" to { pickScan("Page Numbers") { addPageNumbers(it) } },
            "Rearrange" to { pickScan("Rearrange Pages") { rearrangeDialog(it) } }
        )
        body.addView(toolsCard)

        // My scans header + search
        val headRow = LinearLayout(this)
        headRow.orientation = LinearLayout.HORIZONTAL
        headRow.gravity = Gravity.CENTER_VERTICAL
        headRow.setPadding(dp(2), dp(4), dp(2), dp(8))
        val head = text("My Scans", 16f, ink, true)
        head.layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
        headRow.addView(head)
        countText = text("", 13f, muted)
        headRow.addView(countText)
        body.addView(headRow)

        val search = EditText(this)
        search.hint = "Search scans"
        search.textSize = 14f
        search.setSingleLine(true)
        val sBg = GradientDrawable()
        sBg.setColor(Color.WHITE)
        sBg.cornerRadius = dp(999).toFloat()
        sBg.setStroke(1, border)
        search.background = sBg
        search.setPadding(dp(16), dp(10), dp(16), dp(10))
        val sLp = LinearLayout.LayoutParams(
            ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT
        )
        sLp.bottomMargin = dp(10)
        search.layoutParams = sLp
        search.addTextChangedListener(object : TextWatcher {
            override fun afterTextChanged(s: Editable?) {
                searchQuery = s?.toString()?.trim()?.lowercase(Locale.ROOT) ?: ""
                refreshList()
            }
            override fun beforeTextChanged(s: CharSequence?, a: Int, b: Int, c: Int) {}
            override fun onTextChanged(s: CharSequence?, a: Int, b: Int, c: Int) {}
        })
        body.addView(search)

        listLayout = LinearLayout(this)
        listLayout.orientation = LinearLayout.VERTICAL
        body.addView(listLayout)

        scroll.addView(body)
        root.addView(scroll)
        setContentView(root)
    }

    // ---------------- Scanning ----------------

    private fun startScan(prefix: String, pageLimit: Int) {
        pendingPrefix = prefix
        val options = GmsDocumentScannerOptions.Builder()
            .setGalleryImportAllowed(true)
            .setPageLimit(pageLimit)
            .setResultFormats(RESULT_FORMAT_JPEG, RESULT_FORMAT_PDF)
            .setScannerMode(SCANNER_MODE_FULL)
            .build()
        val scanner = GmsDocumentScanning.getClient(options)
        scanner.getStartScanIntent(this)
            .addOnSuccessListener { intentSender ->
                try {
                    startIntentSenderForResult(intentSender, REQ_SCAN, null, 0, 0, 0)
                } catch (e: Exception) {
                    toast("Scanner khola jay nai: ${e.message}")
                }
            }
            .addOnFailureListener { e ->
                toast("Scanner ready na (Play services update lagte pare): ${e.message}")
            }
    }

    @Deprecated("Deprecated in Java")
    override fun onActivityResult(requestCode: Int, resultCode: Int, data: Intent?) {
        super.onActivityResult(requestCode, resultCode, data)
        if (resultCode != RESULT_OK) return
        if (requestCode == REQ_GALLERY) { galleryToPdf(data); return }
        if (requestCode == REQ_QR) { decodeQr(data); return }
        if (requestCode != REQ_SCAN) return
        val result = GmsDocumentScanningResult.fromActivityResultIntent(data) ?: return
        saveResult(result)
    }

    private fun saveResult(result: GmsDocumentScanningResult) {
        val pdf = result.pdf
        val pages = result.pages ?: emptyList()
        if (pdf == null && pages.isEmpty()) {
            toast("Kichu scan hoy nai")
            return
        }
        toast("Save hochhe...")
        Thread {
            try {
                val stamp = SimpleDateFormat("yyyyMMdd_HHmmss", Locale.US).format(Date())
                val id = "scan_$stamp"
                val dir = File(scansDir(), id).apply { mkdirs() }
                val displayName = "$pendingPrefix " +
                    SimpleDateFormat("dd MMM yyyy, hh:mm a", Locale.US).format(Date())

                var pageCount = 0
                pages.forEachIndexed { i, page ->
                    val out = File(dir, "page_${i + 1}.jpg")
                    copyUri(page.imageUri, out)
                    pageCount++
                    if (prefs().getBoolean("save_jpg", true)) {
                        saveToMediaStore(
                            out, "${id}_page_${i + 1}.jpg", "image/jpeg",
                            "Pictures/ATLAS Scanner"
                        )
                    }
                }

                val pdfFile = File(dir, "doc.pdf")
                if (pdf != null) {
                    copyUri(pdf.uri, pdfFile)
                } else {
                    buildPdfFromPages(dir, pageCount, pdfFile)
                }
                saveToMediaStore(
                    pdfFile, "$displayName.pdf", "application/pdf",
                    "Documents/ATLAS Scanner"
                )

                val meta = JSONObject()
                meta.put("name", displayName)
                meta.put("pages", pageCount)
                meta.put("created", System.currentTimeMillis())
                File(dir, "meta.json").writeText(meta.toString())

                runOnUiThread {
                    refreshList()
                    toast("Save hoise: $displayName ($pageCount page) — Documents/ATLAS Scanner")
                }
            } catch (e: Exception) {
                runOnUiThread { toast("Save fail: ${e.message}") }
            }
        }.start()
    }

    private fun copyUri(uri: Uri, out: File) {
        contentResolver.openInputStream(uri)?.use { input ->
            FileOutputStream(out).use { output -> input.copyTo(output) }
        } ?: throw IllegalStateException("File pora jay nai")
    }

    private fun buildPdfFromPages(dir: File, pageCount: Int, pdfFile: File) {
        val doc = android.graphics.pdf.PdfDocument()
        for (i in 1..pageCount) {
            val bmp = BitmapFactory.decodeFile(File(dir, "page_$i.jpg").absolutePath) ?: continue
            val pageInfo = android.graphics.pdf.PdfDocument.PageInfo
                .Builder(bmp.width, bmp.height, i).create()
            val page = doc.startPage(pageInfo)
            page.canvas.drawBitmap(bmp, 0f, 0f, null)
            doc.finishPage(page)
            bmp.recycle()
        }
        FileOutputStream(pdfFile).use { doc.writeTo(it) }
        doc.close()
    }

    private fun saveToMediaStore(file: File, name: String, mime: String, relPath: String) {
        try {
            val values = ContentValues().apply {
                put(MediaStore.MediaColumns.DISPLAY_NAME, name)
                put(MediaStore.MediaColumns.MIME_TYPE, mime)
                put(MediaStore.MediaColumns.RELATIVE_PATH, relPath)
            }
            val collection = if (mime.startsWith("image/")) {
                MediaStore.Images.Media.EXTERNAL_CONTENT_URI
            } else {
                MediaStore.Files.getContentUri("external")
            }
            val uri = contentResolver.insert(collection, values) ?: return
            contentResolver.openOutputStream(uri)?.use { out ->
                file.inputStream().use { it.copyTo(out) }
            }
        } catch (_: Exception) {
            // App-internal copy thakbei; MediaStore fail holeo scan hariye jabe na.
        }
    }

    // ---------------- List ----------------

    private data class ScanItem(
        val dir: File, val name: String, val pages: Int, val created: Long, val sizeKb: Long
    )

    private fun loadScans(): List<ScanItem> {
        val items = mutableListOf<ScanItem>()
        scansDir().listFiles()?.filter { it.isDirectory }?.forEach { dir ->
            try {
                val metaFile = File(dir, "meta.json")
                val meta = if (metaFile.exists()) JSONObject(metaFile.readText()) else JSONObject()
                val pdf = File(dir, "doc.pdf")
                items.add(
                    ScanItem(
                        dir = dir,
                        name = meta.optString("name", dir.name),
                        pages = meta.optInt("pages", 0),
                        created = meta.optLong("created", dir.lastModified()),
                        sizeKb = if (pdf.exists()) pdf.length() / 1024 else 0
                    )
                )
            } catch (_: Exception) {
            }
        }
        return items
            .filter { searchQuery.isEmpty() || it.name.lowercase(Locale.ROOT).contains(searchQuery) }
            .sortedByDescending { it.created }
    }

    private fun refreshList() {
        if (!::listLayout.isInitialized) return
        listLayout.removeAllViews()
        val items = loadScans()
        countText.text = if (items.isEmpty()) "" else "${items.size} scan"
        if (items.isEmpty()) {
            val empty = card()
            empty.addView(text("No scans yet.", 14f, muted))
            empty.addView(text("Uporer Scan Document chap diye prothom scan koro.", 13f, muted))
            listLayout.addView(empty)
            return
        }
        val fmt = SimpleDateFormat("dd MMM yyyy, hh:mm a", Locale.US)
        items.forEach { item ->
            val c = card()
            val top = LinearLayout(this)
            top.orientation = LinearLayout.HORIZONTAL
            top.gravity = Gravity.CENTER_VERTICAL
            val thumbFile = File(item.dir, "page_1.jpg")
            if (thumbFile.exists()) {
                val thumb = ImageView(this)
                val bmp = BitmapFactory.decodeFile(thumbFile.absolutePath)
                if (bmp != null) thumb.setImageBitmap(bmp)
                thumb.scaleType = ImageView.ScaleType.CENTER_CROP
                thumb.layoutParams = LinearLayout.LayoutParams(dp(46), dp(60)).apply {
                    rightMargin = dp(12)
                }
                top.addView(thumb)
            }
            val col = LinearLayout(this)
            col.orientation = LinearLayout.VERTICAL
            col.layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
            col.addView(text(item.name, 15f, ink, true))
            col.addView(
                text(
                    "${fmt.format(Date(item.created))} · ${item.pages} page · ${item.sizeKb} KB",
                    12f, muted
                )
            )
            top.addView(col)
            c.addView(top)

            val actions = LinearLayout(this)
            actions.orientation = LinearLayout.HORIZONTAL
            actions.setPadding(0, dp(10), 0, 0)
            fun action(label: String, fn: () -> Unit): Button {
                val b = pillButton(label, false)
                b.textSize = 13f
                b.layoutParams = LinearLayout.LayoutParams(0, dp(40), 1f).apply {
                    rightMargin = dp(6)
                }
                b.setOnClickListener { fn() }
                return b
            }
            actions.addView(action("Open") { openPdf(item) })
            actions.addView(action("Share") { sharePdf(item) })
            actions.addView(action("OCR") { runOcr(item) })
            val more = pillButton("More", false)
            more.textSize = 13f
            more.layoutParams = LinearLayout.LayoutParams(0, dp(40), 1f)
            more.setOnClickListener { showMore(item) }
            actions.addView(more)
            c.addView(actions)
            listLayout.addView(c)
        }
    }

    private fun pdfUri(item: ScanItem): Uri? {
        val pdf = File(item.dir, "doc.pdf")
        if (!pdf.exists()) {
            toast("PDF file nai")
            return null
        }
        return FileProvider.getUriForFile(this, "com.atlas.scanner.fileprovider", pdf)
    }

    private fun openPdf(item: ScanItem) {
        val uri = pdfUri(item) ?: return
        val intent = Intent(Intent.ACTION_VIEW).apply {
            setDataAndType(uri, "application/pdf")
            addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION)
        }
        try {
            startActivity(intent)
        } catch (_: Exception) {
            toast("PDF kholar app nai phone-e")
        }
    }

    private fun sharePdf(item: ScanItem) {
        val uri = pdfUri(item) ?: return
        val intent = Intent(Intent.ACTION_SEND).apply {
            type = "application/pdf"
            putExtra(Intent.EXTRA_STREAM, uri)
            putExtra(Intent.EXTRA_SUBJECT, item.name)
            addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION)
        }
        startActivity(Intent.createChooser(intent, "Share PDF"))
    }

    private fun showMore(item: ScanItem) {
        val options = arrayOf("Rename", "Share page JPGs", "Extract page (split)", "Compress PDF", "Rotate pages 90\u00B0", "Watermark", "Signature stamp", "PDF to Images", "Page Numbers", "Delete Page", "Rearrange Pages", "Delete")
        AlertDialog.Builder(this)
            .setTitle(item.name)
            .setItems(options) { _, which ->
                when (which) {
                    0 -> rename(item)
                    1 -> shareJpgs(item)
                    2 -> extractPageDialog(item)
                    3 -> compressScan(item)
                    4 -> rotatePages(item)
                    5 -> watermarkDialog(item)
                    6 -> signatureDialog(item)
                    7 -> pdfToImages(item)
                    8 -> addPageNumbers(item)
                    9 -> deletePageDialog(item)
                    10 -> rearrangeDialog(item)
                    11 -> confirmDelete(item)
                }
            }
            .show()
    }

    private fun rename(item: ScanItem) {
        val input = EditText(this)
        input.setText(item.name)
        input.setSelection(item.name.length)
        AlertDialog.Builder(this)
            .setTitle("Rename")
            .setView(input)
            .setPositiveButton("Save") { _, _ ->
                val newName = input.text.toString().trim()
                if (newName.isNotEmpty()) {
                    try {
                        val metaFile = File(item.dir, "meta.json")
                        val meta = if (metaFile.exists()) {
                            JSONObject(metaFile.readText())
                        } else JSONObject()
                        meta.put("name", newName)
                        metaFile.writeText(meta.toString())
                    } catch (_: Exception) {
                    }
                    refreshList()
                }
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun shareJpgs(item: ScanItem) {
        val uris = ArrayList<Uri>()
        for (i in 1..item.pages) {
            val f = File(item.dir, "page_$i.jpg")
            if (f.exists()) {
                uris.add(FileProvider.getUriForFile(this, "com.atlas.scanner.fileprovider", f))
            }
        }
        if (uris.isEmpty()) {
            toast("Page JPG nai")
            return
        }
        val intent = Intent(Intent.ACTION_SEND_MULTIPLE).apply {
            type = "image/jpeg"
            putParcelableArrayListExtra(Intent.EXTRA_STREAM, uris)
            addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION)
        }
        startActivity(Intent.createChooser(intent, "Share pages"))
    }

    private fun confirmDelete(item: ScanItem) {
        AlertDialog.Builder(this)
            .setTitle("Delete scan?")
            .setMessage("${item.name} delete hobe. Documents/ATLAS Scanner-er PDF copy theke jabe.")
            .setPositiveButton("Delete") { _, _ ->
                item.dir.deleteRecursively()
                refreshList()
                toast("Delete hoise")
            }
            .setNegativeButton("Cancel", null)
            .show()
    }


    // ---------------- Tools ----------------

    private fun pickGalleryImages() {
        val intent = Intent(Intent.ACTION_GET_CONTENT).apply {
            type = "image/*"
            putExtra(Intent.EXTRA_ALLOW_MULTIPLE, true)
        }
        try {
            startActivityForResult(Intent.createChooser(intent, "Photo select koro"), REQ_GALLERY)
        } catch (_: Exception) { toast("Gallery khola jay nai") }
    }

    private fun galleryToPdf(data: Intent?) {
        val uris = mutableListOf<Uri>()
        data?.clipData?.let { clip ->
            for (i in 0 until clip.itemCount) uris.add(clip.getItemAt(i).uri)
        }
        if (uris.isEmpty()) data?.data?.let { uris.add(it) }
        if (uris.isEmpty()) return
        toast("PDF banachhe...")
        Thread {
            try {
                val stamp = SimpleDateFormat("yyyyMMdd_HHmmss", Locale.US).format(Date())
                val dir = File(scansDir(), "scan_$stamp").apply { mkdirs() }
                var n = 0
                uris.forEach { uri ->
                    val bmp = contentResolver.openInputStream(uri)?.use {
                        BitmapFactory.decodeStream(it)
                    } ?: return@forEach
                    n++
                    FileOutputStream(File(dir, "page_$n.jpg")).use {
                        bmp.compress(Bitmap.CompressFormat.JPEG, 90, it)
                    }
                    bmp.recycle()
                }
                if (n == 0) throw IllegalStateException("Photo pora jay nai")
                val pdfFile = File(dir, "doc.pdf")
                buildPdfFromPages(dir, n, pdfFile)
                val name = "Gallery PDF " +
                    SimpleDateFormat("dd MMM yyyy, hh:mm a", Locale.US).format(Date())
                saveToMediaStore(pdfFile, "$name.pdf", "application/pdf", "Documents/ATLAS Scanner")
                val meta = JSONObject()
                meta.put("name", name); meta.put("pages", n)
                meta.put("created", System.currentTimeMillis())
                File(dir, "meta.json").writeText(meta.toString())
                runOnUiThread { refreshList(); toast("Save hoise: $name ($n page)") }
            } catch (e: Exception) {
                runOnUiThread { toast("Fail: ${e.message}") }
            }
        }.start()
    }

    private fun mergeDialog() {
        val items = loadScans()
        if (items.size < 2) { toast("Merge-er jonno kompokkhe 2ta scan lagbe"); return }
        val names = items.map { it.name }.toTypedArray()
        val checked = BooleanArray(items.size)
        AlertDialog.Builder(this)
            .setTitle("Kon scan gula merge korba?")
            .setMultiChoiceItems(names, checked) { _, which, isChecked -> checked[which] = isChecked }
            .setPositiveButton("Merge") { _, _ ->
                val chosen = items.filterIndexed { i, _ -> checked[i] }
                if (chosen.size < 2) toast("2ta ba beshi select koro") else mergeScans(chosen)
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun mergeScans(chosen: List<ScanItem>) {
        toast("Merge hochhe...")
        Thread {
            try {
                val stamp = SimpleDateFormat("yyyyMMdd_HHmmss", Locale.US).format(Date())
                val dir = File(scansDir(), "scan_$stamp").apply { mkdirs() }
                var n = 0
                chosen.forEach { item ->
                    for (i in 1..item.pages) {
                        val src = File(item.dir, "page_$i.jpg")
                        if (src.exists()) { n++; src.copyTo(File(dir, "page_$n.jpg"), overwrite = true) }
                    }
                }
                if (n == 0) throw IllegalStateException("Page pawa jay nai")
                val pdfFile = File(dir, "doc.pdf")
                buildPdfFromPages(dir, n, pdfFile)
                val name = "Merged PDF " +
                    SimpleDateFormat("dd MMM yyyy, hh:mm a", Locale.US).format(Date())
                saveToMediaStore(pdfFile, "$name.pdf", "application/pdf", "Documents/ATLAS Scanner")
                val meta = JSONObject()
                meta.put("name", name); meta.put("pages", n)
                meta.put("created", System.currentTimeMillis())
                File(dir, "meta.json").writeText(meta.toString())
                runOnUiThread { refreshList(); toast("Merge save hoise ($n page)") }
            } catch (e: Exception) {
                runOnUiThread { toast("Merge fail: ${e.message}") }
            }
        }.start()
    }

    private fun extractPageDialog(item: ScanItem) {
        if (item.pages == 0) { toast("Page nai"); return }
        val names = (1..item.pages).map { "Page $it" }.toTypedArray()
        AlertDialog.Builder(this)
            .setTitle("Kon page alada korba?")
            .setItems(names) { _, which -> extractPage(item, which + 1) }
            .show()
    }

    private fun extractPage(item: ScanItem, page: Int) {
        Thread {
            try {
                val stamp = SimpleDateFormat("yyyyMMdd_HHmmss", Locale.US).format(Date())
                val dir = File(scansDir(), "scan_$stamp").apply { mkdirs() }
                File(item.dir, "page_$page.jpg").copyTo(File(dir, "page_1.jpg"), overwrite = true)
                val pdfFile = File(dir, "doc.pdf")
                buildPdfFromPages(dir, 1, pdfFile)
                val name = "${item.name} - Page $page"
                saveToMediaStore(pdfFile, "$name.pdf", "application/pdf", "Documents/ATLAS Scanner")
                val meta = JSONObject()
                meta.put("name", name); meta.put("pages", 1)
                meta.put("created", System.currentTimeMillis())
                File(dir, "meta.json").writeText(meta.toString())
                runOnUiThread { refreshList(); toast("Alada save hoise: $name") }
            } catch (e: Exception) {
                runOnUiThread { toast("Fail: ${e.message}") }
            }
        }.start()
    }

    private fun rebuildPdf(item: ScanItem) {
        val pdfFile = File(item.dir, "doc.pdf")
        buildPdfFromPages(item.dir, item.pages, pdfFile)
        saveToMediaStore(pdfFile, "${item.name}.pdf", "application/pdf", "Documents/ATLAS Scanner")
    }

    private fun compressScan(item: ScanItem) {
        toast("Compress hochhe...")
        Thread {
            try {
                for (i in 1..item.pages) {
                    val f = File(item.dir, "page_$i.jpg")
                    if (!f.exists()) continue
                    var bmp = BitmapFactory.decodeFile(f.absolutePath) ?: continue
                    if (bmp.width > 1600) {
                        val h = bmp.height * 1600 / bmp.width
                        val scaled = Bitmap.createScaledBitmap(bmp, 1600, h, true)
                        bmp.recycle(); bmp = scaled
                    }
                    FileOutputStream(f).use { bmp.compress(Bitmap.CompressFormat.JPEG, 60, it) }
                    bmp.recycle()
                }
                rebuildPdf(item)
                runOnUiThread { refreshList(); toast("Compress hoise") }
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
                    FileOutputStream(f).use { rotated.compress(Bitmap.CompressFormat.JPEG, 90, it) }
                    bmp.recycle(); rotated.recycle()
                }
                rebuildPdf(item)
                runOnUiThread { refreshList(); toast("Rotate hoise") }
            } catch (e: Exception) {
                runOnUiThread { toast("Rotate fail: ${e.message}") }
            }
        }.start()
    }

    private fun watermarkDialog(item: ScanItem) {
        val input = EditText(this)
        input.hint = "Watermark text (jemon: ATLAS)"
        AlertDialog.Builder(this)
            .setTitle("Watermark")
            .setView(input)
            .setPositiveButton("Bosao") { _, _ ->
                val txt = input.text.toString().trim()
                if (txt.isNotEmpty()) applyWatermark(item, txt)
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun applyWatermark(item: ScanItem, txt: String) {
        Thread {
            try {
                for (i in 1..item.pages) {
                    val f = File(item.dir, "page_$i.jpg")
                    if (!f.exists()) continue
                    val src = BitmapFactory.decodeFile(f.absolutePath) ?: continue
                    val bmp = src.copy(Bitmap.Config.ARGB_8888, true)
                    src.recycle()
                    val canvas = Canvas(bmp)
                    val paint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
                        color = Color.argb(70, 11, 107, 79)
                        textSize = bmp.width / 8f
                        typeface = Typeface.DEFAULT_BOLD
                        textAlign = Paint.Align.CENTER
                    }
                    canvas.save()
                    canvas.rotate(-30f, bmp.width / 2f, bmp.height / 2f)
                    canvas.drawText(txt, bmp.width / 2f, bmp.height / 2f, paint)
                    canvas.restore()
                    FileOutputStream(f).use { bmp.compress(Bitmap.CompressFormat.JPEG, 90, it) }
                    bmp.recycle()
                }
                rebuildPdf(item)
                runOnUiThread { refreshList(); toast("Watermark bosano hoise") }
            } catch (e: Exception) {
                runOnUiThread { toast("Watermark fail: ${e.message}") }
            }
        }.start()
    }

    private inner class SignaturePad(context: Context) : View(context) {
        val path = Path()
        private val paint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.BLACK; style = Paint.Style.STROKE
            strokeWidth = 6f; strokeCap = Paint.Cap.ROUND; strokeJoin = Paint.Join.ROUND
        }
        init { setBackgroundColor(Color.WHITE) }
        override fun onTouchEvent(event: android.view.MotionEvent): Boolean {
            when (event.action) {
                android.view.MotionEvent.ACTION_DOWN -> path.moveTo(event.x, event.y)
                android.view.MotionEvent.ACTION_MOVE -> path.lineTo(event.x, event.y)
                else -> return super.onTouchEvent(event)
            }
            invalidate()
            return true
        }
        override fun onDraw(canvas: Canvas) { super.onDraw(canvas); canvas.drawPath(path, paint) }
        fun toBitmap(): Bitmap {
            val bmp = Bitmap.createBitmap(width.coerceAtLeast(1), height.coerceAtLeast(1), Bitmap.Config.ARGB_8888)
            val c = Canvas(bmp)
            c.drawColor(Color.TRANSPARENT)
            c.drawPath(path, paint)
            return bmp
        }
    }

    private fun signatureDialog(item: ScanItem) {
        if (item.pages == 0) { toast("Page nai"); return }
        val pad = SignaturePad(this)
        pad.layoutParams = ViewGroup.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, dp(220))
        AlertDialog.Builder(this)
            .setTitle("Signature dao (sesh page-e bosbe)")
            .setView(pad)
            .setPositiveButton("Bosao") { _, _ -> stampSignature(item, pad.toBitmap()) }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun stampSignature(item: ScanItem, sig: Bitmap) {
        Thread {
            try {
                val f = File(item.dir, "page_${item.pages}.jpg")
                val src = BitmapFactory.decodeFile(f.absolutePath)
                    ?: throw IllegalStateException("Sesh page nai")
                val bmp = src.copy(Bitmap.Config.ARGB_8888, true)
                src.recycle()
                val canvas = Canvas(bmp)
                val targetW = bmp.width / 3
                val targetH = sig.height * targetW / sig.width.coerceAtLeast(1)
                val scaled = Bitmap.createScaledBitmap(sig, targetW, targetH.coerceAtLeast(1), true)
                canvas.drawBitmap(
                    scaled,
                    (bmp.width - targetW - dp(24)).toFloat(),
                    (bmp.height - targetH - dp(24)).toFloat(),
                    null
                )
                FileOutputStream(f).use { bmp.compress(Bitmap.CompressFormat.JPEG, 90, it) }
                bmp.recycle(); scaled.recycle(); sig.recycle()
                rebuildPdf(item)
                runOnUiThread { refreshList(); toast("Signature bosano hoise") }
            } catch (e: Exception) {
                runOnUiThread { toast("Signature fail: ${e.message}") }
            }
        }.start()
    }

    private fun pickQrImage() {
        val options = arrayOf("Camera diye photo", "Gallery theke photo")
        AlertDialog.Builder(this)
            .setTitle("QR / Barcode")
            .setItems(options) { _, which ->
                val intent = if (which == 0) {
                    Intent(MediaStore.ACTION_IMAGE_CAPTURE)
                } else {
                    Intent(Intent.ACTION_GET_CONTENT).apply { type = "image/*" }
                }
                try {
                    startActivityForResult(intent, REQ_QR)
                } catch (_: Exception) { toast("Khola jay nai") }
            }
            .show()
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
                if (bmp == null) {
                    runOnUiThread { toast("Photo pawa jay nai") }
                    return@Thread
                }
                val image = InputImage.fromBitmap(bmp, 0)
                val scanner = BarcodeScanning.getClient()
                val barcodes = Tasks.await(scanner.process(image))
                scanner.close()
                runOnUiThread {
                    if (barcodes.isEmpty()) {
                        toast("QR/barcode pawa jay nai, clear photo dao")
                    } else {
                        showQrResult(barcodes)
                    }
                }
            } catch (e: Exception) {
                runOnUiThread { toast("QR fail: ${e.message}") }
            }
        }.start()
    }

    private fun showQrResult(barcodes: List<Barcode>) {
        val first = barcodes.first()
        val value = first.rawValue ?: first.displayValue ?: ""
        AlertDialog.Builder(this)
            .setTitle("QR / Barcode result")
            .setMessage(value)
            .setPositiveButton("Copy") { _, _ ->
                val cm = getSystemService(Context.CLIPBOARD_SERVICE) as ClipboardManager
                cm.setPrimaryClip(ClipData.newPlainText("ATLAS Scanner QR", value))
                toast("Copy hoise")
            }
            .setNeutralButton("Open") { _, _ ->
                try {
                    startActivity(Intent(Intent.ACTION_VIEW, Uri.parse(value)))
                } catch (_: Exception) { toast("Link khola jay nai") }
            }
            .setNegativeButton("Close", null)
            .show()
    }


    private fun pickScan(title: String, fn: (ScanItem) -> Unit) {
        val items = loadScans()
        if (items.isEmpty()) { toast("Age ekta scan koro"); return }
        AlertDialog.Builder(this)
            .setTitle(title)
            .setItems(items.map { it.name }.toTypedArray()) { _, which -> fn(items[which]) }
            .show()
    }

    private fun pdfToImages(item: ScanItem) {
        Thread {
            try {
                var n = 0
                for (i in 1..item.pages) {
                    val f = File(item.dir, "page_$i.jpg")
                    if (f.exists()) {
                        saveToMediaStore(f, "${item.name}_page_$i.jpg", "image/jpeg", "Pictures/ATLAS Scanner")
                        n++
                    }
                }
                runOnUiThread { toast("$n page JPG gallery-te save hoise (Pictures/ATLAS Scanner)") }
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
                    val bmp = src.copy(Bitmap.Config.ARGB_8888, true)
                    src.recycle()
                    val canvas = Canvas(bmp)
                    val paint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
                        color = Color.parseColor("#0F172A")
                        textSize = bmp.width / 28f
                        typeface = Typeface.DEFAULT_BOLD
                        textAlign = Paint.Align.CENTER
                    }
                    val label = "$i / ${item.pages}"
                    val bgPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
                        color = Color.argb(200, 255, 255, 255)
                    }
                    val tw = paint.measureText(label)
                    canvas.drawRoundRect(
                        bmp.width / 2f - tw / 2 - 24, bmp.height - paint.textSize - 44,
                        bmp.width / 2f + tw / 2 + 24, bmp.height - 16f,
                        24f, 24f, bgPaint
                    )
                    canvas.drawText(label, bmp.width / 2f, bmp.height - 28f, paint)
                    FileOutputStream(f).use { bmp.compress(Bitmap.CompressFormat.JPEG, 90, it) }
                    bmp.recycle()
                }
                rebuildPdf(item)
                runOnUiThread { refreshList(); toast("Page number bosano hoise") }
            } catch (e: Exception) {
                runOnUiThread { toast("Fail: ${e.message}") }
            }
        }.start()
    }

    private fun deletePageDialog(item: ScanItem) {
        if (item.pages <= 1) { toast("Ek page-er scan, page delete hobe na"); return }
        AlertDialog.Builder(this)
            .setTitle("Kon page delete korba?")
            .setItems((1..item.pages).map { "Page $it" }.toTypedArray()) { _, which ->
                deletePage(item, which + 1)
            }
            .show()
    }

    private fun rewritePages(item: ScanItem, order: List<Int>) {
        val tmp = File(item.dir, "tmp").apply { mkdirs() }
        order.forEachIndexed { idx, page ->
            File(item.dir, "page_$page.jpg").copyTo(File(tmp, "page_${idx + 1}.jpg"), overwrite = true)
        }
        for (i in 1..item.pages) File(item.dir, "page_$i.jpg").delete()
        order.indices.forEach { idx ->
            File(tmp, "page_${idx + 1}.jpg").copyTo(File(item.dir, "page_${idx + 1}.jpg"), overwrite = true)
        }
        tmp.deleteRecursively()
        val metaFile = File(item.dir, "meta.json")
        val meta = if (metaFile.exists()) JSONObject(metaFile.readText()) else JSONObject()
        meta.put("pages", order.size)
        metaFile.writeText(meta.toString())
        buildPdfFromPages(item.dir, order.size, File(item.dir, "doc.pdf"))
        saveToMediaStore(File(item.dir, "doc.pdf"), "${item.name}.pdf", "application/pdf", "Documents/ATLAS Scanner")
    }

    private fun deletePage(item: ScanItem, page: Int) {
        Thread {
            try {
                val order = (1..item.pages).filter { it != page }
                rewritePages(item, order)
                runOnUiThread { refreshList(); toast("Page $page delete hoise") }
            } catch (e: Exception) {
                runOnUiThread { toast("Fail: ${e.message}") }
            }
        }.start()
    }

    private fun rearrangeDialog(item: ScanItem) {
        if (item.pages < 2) { toast("Rearrange-er jonno 2+ page lagbe"); return }
        AlertDialog.Builder(this)
            .setTitle("Rearrange Pages")
            .setItems((1..item.pages).map { "Page $it upore nao" }.toTypedArray()) { _, which ->
                val page = which + 1
                if (page == 1) { toast("Page 1 already sobar upore"); return@setItems }
                Thread {
                    try {
                        val order = (1..item.pages).toMutableList()
                        order.remove(page)
                        order.add(page - 2, page)
                        rewritePages(item, order)
                        runOnUiThread { refreshList(); toast("Page $page upore neya hoise") }
                    } catch (e: Exception) {
                        runOnUiThread { toast("Fail: ${e.message}") }
                    }
                }.start()
            }
            .show()
    }

    // ---------------- OCR ----------------

    private fun runOcr(item: ScanItem) {
        if (item.pages == 0) {
            toast("Page nai, OCR hobe na")
            return
        }
        toast("OCR hochhe...")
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
                val text = sb.toString().trim()
                runOnUiThread { showOcrText(item, text) }
            } catch (e: Exception) {
                runOnUiThread { toast("OCR fail: ${e.message}") }
            }
        }.start()
    }

    private fun showOcrText(item: ScanItem, ocrText: String) {
        val shown = if (ocrText.isEmpty()) {
            "Text pawa jay nai. (OCR English/print text-e best; Bangla handwriting-e durbol.)"
        } else ocrText
        val tv = TextView(this)
        tv.text = shown
        tv.textSize = 14f
        tv.setTextColor(ink)
        tv.setPadding(dp(20), dp(12), dp(20), dp(12))
        tv.setTextIsSelectable(true)
        val scroll = ScrollView(this)
        scroll.addView(tv)
        AlertDialog.Builder(this)
            .setTitle("OCR Text — ${item.name}")
            .setView(scroll)
            .setPositiveButton("Copy") { _, _ ->
                val cm = getSystemService(Context.CLIPBOARD_SERVICE) as ClipboardManager
                cm.setPrimaryClip(ClipData.newPlainText("ATLAS Scanner OCR", ocrText))
                toast("Copy hoise")
            }
            .setNeutralButton("Share") { _, _ ->
                val intent = Intent(Intent.ACTION_SEND).apply {
                    type = "text/plain"
                    putExtra(Intent.EXTRA_TEXT, ocrText)
                }
                startActivity(Intent.createChooser(intent, "Share text"))
            }
            .setNegativeButton("Close", null)
            .show()
    }

    // ---------------- Update check ----------------

    private fun checkForUpdate() {
        Thread {
            try {
                val conn = URL("https://atlascourses.com/app-update/atlas-scanner.json")
                    .openConnection() as HttpURLConnection
                conn.connectTimeout = 8000
                conn.readTimeout = 8000
                val body = conn.inputStream.bufferedReader().readText()
                val json = JSONObject(body)
                val latest = json.optInt("versionCode", 0)
                val apkUrl = json.optString("apkUrl", "")
                if (latest > CURRENT_VERSION_CODE && apkUrl.isNotEmpty()) {
                    runOnUiThread {
                        AlertDialog.Builder(this)
                            .setTitle("Update available")
                            .setMessage("ATLAS Scanner ${json.optString("versionName")} ready. Update korba?")
                            .setPositiveButton("Update") { _, _ ->
                                startActivity(Intent(Intent.ACTION_VIEW, Uri.parse(apkUrl)))
                            }
                            .setNegativeButton("Pore", null)
                            .show()
                    }
                }
            } catch (_: Exception) {
            }
        }.start()
    }

    private fun toast(msg: String) {
        Toast.makeText(this, msg, Toast.LENGTH_LONG).show()
    }

    companion object {
        private const val REQ_SCAN = 1001
        private const val REQ_GALLERY = 1002
        private const val REQ_QR = 1003
        private const val CURRENT_VERSION_CODE = 1
    }
}
