// Gradle configuration skeleton for DropPass Android (ai.droppass.mobile).
// Uses pinned Invar host (dev.invar.MainActivity + dev.invar.edge=true + GLESv3).
plugins {
    id("com.android.application")
}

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
                arguments += listOf("-DANDROID_STL=c++_static")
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
