package ai.droppass.mobile;

import android.Manifest;
import android.app.Activity;
import android.content.Context;
import android.content.Intent;
import android.content.pm.PackageManager;
import android.net.Uri;
import android.os.Build;
import android.util.Log;

import dev.invar.Native;

import org.json.JSONException;
import org.json.JSONObject;

import java.io.File;
import java.lang.ref.WeakReference;
import java.util.concurrent.atomic.AtomicReference;

/**
 * Process-wide bridge invoked by JNI (`droppass_android_bridge.c`) and {@link MainActivity}.
 */
public final class DropPassBridge {
    private static final String TAG = "DropPass";
    private static final int REQ_POST_NOTIFICATIONS = 4102;
    private static final String OAUTH_SCHEME = "droppass";
    private static final String OAUTH_HOST = "auth";
    private static final String OAUTH_PATH = "/callback";

    private static volatile Context appContext;
    private static volatile WeakReference<Activity> activityRef = new WeakReference<>(null);
    private static final AtomicReference<String> pendingOAuthUrl = new AtomicReference<>();
    private static volatile boolean nativeReady;

    private DropPassBridge() {}

    private static native void nativeInit();

    public static synchronized void init(Context context, Activity activity) {
        if (context != null) {
            appContext = context.getApplicationContext();
        }
        if (activity != null) {
            activityRef = new WeakReference<>(activity);
        }
        if (!nativeReady) {
            System.loadLibrary("invar_android");
            nativeInit();
            nativeReady = true;
        }
    }

    public static String storagePath() {
        Context ctx = appContext;
        if (ctx == null) return "";
        File dir = new File(ctx.getNoBackupFilesDir(), "droppass");
        if (!dir.exists() && !dir.mkdirs()) {
            return "";
        }
        return new File(dir, "vault.dp").getAbsolutePath();
    }

    public static byte[] readOrCreateKeyBundle() throws Exception {
        Context ctx = appContext;
        if (ctx == null) {
            throw new IllegalStateException("应用上下文尚未初始化");
        }
        return DropPassKeystore.readOrCreateVaultKeyBundle(ctx);
    }

    public static boolean authCheck() {
        Activity activity = activityRef.get();
        return DropPassAuth.authenticateSync(
                activity,
                "验证身份",
                "用于解锁 DropPass 密钥库或批准授权请求");
    }

    public static boolean registerPush() {
        Activity activity = activityRef.get();
        if (activity == null || activity.isFinishing()) return false;
        if (Build.VERSION.SDK_INT >= 33) {
            if (activity.checkSelfPermission(Manifest.permission.POST_NOTIFICATIONS)
                    != PackageManager.PERMISSION_GRANTED) {
                activity.runOnUiThread(() -> {
                    if (!activity.isFinishing() && !activity.isDestroyed()) {
                        activity.requestPermissions(
                                new String[]{Manifest.permission.POST_NOTIFICATIONS},
                                REQ_POST_NOTIFICATIONS);
                    }
                });
            }
        }
        return true;
    }

    /**
     * Handles `droppass://auth/callback?...` intents in both cold launch (`onCreate`) and
     * warm launch (`onNewIntent`). Strips intent data immediately and never logs query strings.
     */
    public static boolean handleOAuthIntent(Intent intent) {
        if (intent == null || !Intent.ACTION_VIEW.equals(intent.getAction())) return false;
        Uri data = intent.getData();
        if (data == null) return false;
        String scheme = data.getScheme();
        String host = data.getHost();
        String path = data.getPath();
        if (!OAUTH_SCHEME.equalsIgnoreCase(scheme)
                || !OAUTH_HOST.equalsIgnoreCase(host)
                || !OAUTH_PATH.equals(path)) {
            return false;
        }
        String url = data.toString();
        intent.setData(null);
        pendingOAuthUrl.set(url);
        Log.i(TAG, "received OAuth callback droppass://auth/callback");
        if (nativeReady) {
            try {
                String json = new JSONObject().put("link", url).toString();
                Native.post("system", json);
            } catch (JSONException ignored) {
            }
        }
        return true;
    }

    public static String takePendingOAuthUrl() {
        String url = pendingOAuthUrl.getAndSet(null);
        return url == null ? "" : url;
    }

    public static void logError(String msg) {
        if (msg != null && !msg.isEmpty()) {
            Log.e(TAG, msg);
        }
    }
}
