# OpenCV (native + reflection-accessed classes)
-keep class org.opencv.** { *; }
-dontwarn org.opencv.**

# ML Kit document scanner / text recognition / barcode (dynamic modules use reflection)
-keep class com.google.mlkit.** { *; }
-keep class com.google.android.gms.internal.mlkit_vision_document_scanner.** { *; }
-dontwarn com.google.mlkit.**

# PDFBox-android
-keep class com.tom_roush.pdfbox.** { *; }
-keep class com.tom_roush.fontbox.** { *; }
-dontwarn com.tom_roush.**

# CameraX
-keep class androidx.camera.** { *; }
-dontwarn androidx.camera.**

# Keep our own app classes (reflection via FileProvider etc.)
-keep class com.atlas.scanner.** { *; }

# Standard Android
-keepattributes *Annotation*
-keepattributes SourceFile,LineNumberTable
