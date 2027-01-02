// Application module Gradle configuration for DropPass Android (ai.droppass.mobile).
// Uses pinned Invar host (dev.invar.MainActivity + dev.invar.edge=true + GLESv3).
plugins {
    id("com.android.application")
}

val invarDirPath: String = (project.findProperty("invarDir") as String?)
    ?: System.getenv("INVAR_DIR")
    ?: ""
val droppassMobileLibPath: String = (project.findProperty("droppassMobileLib") as String?)
    ?: System.getenv("DROPPASS_MOBILE_LIB")
    ?: "${rootDir}/../out/android/libs/libdroppass_mobile_native.a"
val pionRtObjPath: String = (project.findProperty("pionRtObj") as String?)
    ?: System.getenv("PION_RT_OBJ")
    ?: "${rootDir}/../out/android/libs/pion_rt.o"
val pionRtIoObjPath: String = (project.findProperty("pionRtIoObj") as String?)
    ?: System.getenv("PION_RT_IO_OBJ")
    ?: "${rootDir}/../out/android/libs/pion_io.o"
val pionRtMathObjPath: String = (project.findProperty("pionRtMathObj") as String?)
    ?: System.getenv("PION_RT_MATH_OBJ")
    ?: "${rootDir}/../out/android/libs/pion_math.o"
val pionRtBudgetObjPath: String = (project.findProperty("pionRtBudgetObj") as String?)
    ?: System.getenv("PION_RT_BUDGET_OBJ")
    ?: "${rootDir}/../out/android/libs/pion_budget_stub.o"

val skipNativeBuild: Boolean = (project.findProperty("skipNativeBuild") as String?)
    ?.toBooleanStrictOrNull()
    ?: false
val installedNdkVersion: String? = (project.findProperty("ndkVersion") as String?)
    ?: System.getenv("ANDROID_NDK_HOME")?.takeIf { it.isNotBlank() }?.let { File(it).name }

android {
    namespace = "ai.droppass.mobile"
    compileSdk = 35
    if (!installedNdkVersion.isNullOrBlank()) {
        ndkVersion = installedNdkVersion
    }

    defaultConfig {
        applicationId = "ai.droppass.mobile"
        minSdk = 26
        targetSdk = 35
        versionCode = 1
        versionName = "0.1.0"

        ndk {
            abiFilters += listOf("arm64-v8a")
        }

        if (!skipNativeBuild) {
            externalNativeBuild {
                cmake {
                    arguments += listOf(
                        "-DANDROID_STL=c++_static",
                        "-DINVAR_DIR=$invarDirPath",
                        "-DDROPPASS_MOBILE_LIB=$droppassMobileLibPath",
                        "-DPION_RT_OBJ=$pionRtObjPath",
                        "-DPION_RT_IO_OBJ=$pionRtIoObjPath",
                        "-DPION_RT_MATH_OBJ=$pionRtMathObjPath",
                        "-DPION_RT_BUDGET_OBJ=$pionRtBudgetObjPath",
                    )
                }
            }
        }
    }

    sourceSets {
        getByName("main") {
            manifest.srcFile("../AndroidManifest.xml")
            java.srcDirs("src/main/java")
            if (invarDirPath.isNotEmpty()) {
                java.srcDirs(
                    "$invarDirPath/android/app/src/main/java",
                    "$invarDirPath/android/jzlib/src",
                )
                res.srcDirs("$invarDirPath/android/app/src/main/res")
            }
        }
    }

    if (!skipNativeBuild) {
        externalNativeBuild {
            cmake {
                path = file("src/main/cpp/CMakeLists.txt")
                version = "3.22.1"
            }
        }
    }

    buildTypes {
        release {
            isMinifyEnabled = false
        }
    }

    compileOptions {
        sourceCompatibility = JavaVersion.VERSION_17
        targetCompatibility = JavaVersion.VERSION_17
    }
}

dependencies {
    // Full runtime dependency set for pinned Invar host (dev.invar.*):
    // - Folds.java: Jetpack WindowManager (window, window-core, window-java) + androidx.core.util.Consumer
    // - NativeViews.java: AndroidX WebKit + Media3 (common, datasource, exoplayer, extractor) + androidx.annotation
    // - Kotlin stdlib & coroutines runtime required transitively by androidx.window and androidx.core
    implementation("androidx.annotation:annotation:1.9.1")
    implementation("androidx.annotation:annotation-experimental:1.4.1")
    implementation("androidx.core:core:1.16.0")
    implementation("androidx.media3:media3-common:1.8.0")
    implementation("androidx.media3:media3-datasource:1.8.0")
    implementation("androidx.media3:media3-exoplayer:1.8.0")
    implementation("androidx.media3:media3-extractor:1.8.0")
    implementation("androidx.webkit:webkit:1.14.0")
    implementation("androidx.window:window:1.5.1")
    implementation("androidx.window:window-core:1.5.1")
    implementation("androidx.window:window-java:1.5.1")
    implementation("org.jetbrains.kotlin:kotlin-stdlib:2.2.10")
    implementation("org.jetbrains.kotlinx:kotlinx-coroutines-android:1.10.2")
}

// Export the complete resolved transitive runtime classpath (JARs and AARs) for
// build-android.sh --build-apk so both Gradle and shell APK pipelines share one
// dependency declaration without hand-maintained JAR lists.
tasks.register("exportDebugRuntimeDeps") {
    doLast {
        val outFilePath = (project.findProperty("depsOutFile") as String?)
            ?: "${layout.buildDirectory.get().asFile}/runtime-deps/deps.tsv"
        val outFile = file(outFilePath)
        outFile.parentFile.mkdirs()

        val resolved = configurations.getByName("debugRuntimeClasspath").resolve()
        val lines = resolved
            .filter { f ->
                val lower = f.name.lowercase()
                lower.endsWith(".jar") || lower.endsWith(".aar")
            }
            .sortedBy { it.name }
            .map { f ->
                val kind = if (f.name.lowercase().endsWith(".aar")) "aar" else "jar"
                "$kind\t${f.name}\t${f.absolutePath}"
            }
        outFile.writeText(lines.joinToString("\n") + if (lines.isNotEmpty()) "\n" else "")
    }
}
