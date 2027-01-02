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

android {
    namespace = "ai.droppass.mobile"
    compileSdk = 35

    defaultConfig {
        applicationId = "ai.droppass.mobile"
        minSdk = 26
        targetSdk = 35
        versionCode = 1
        versionName = "0.1.0"

        ndk {
            abiFilters += listOf("arm64-v8a")
        }

        externalNativeBuild {
            cmake {
                arguments += listOf(
                    "-DANDROID_STL=c++_static",
                    "-DINVAR_DIR=$invarDirPath",
                    "-DDROPPASS_MOBILE_LIB=$droppassMobileLibPath",
                    "-DPION_RT_OBJ=$pionRtObjPath",
                )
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
                    "$invarDirPath/android/jzlib/src/main/java",
                )
            }
        }
    }

    externalNativeBuild {
        cmake {
            path = file("src/main/cpp/CMakeLists.txt")
            version = "3.22.1"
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
