package ai.droppass.mobile;

import android.app.Activity;
import android.hardware.biometrics.BiometricManager;
import android.hardware.biometrics.BiometricPrompt;
import android.os.Build;
import android.os.CancellationSignal;
import android.os.Looper;

import java.util.concurrent.CountDownLatch;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicBoolean;

/**
 * Native {@link BiometricPrompt} authentication bridge with device credential fallback.
 * Must be invoked from Pion's logic/worker thread (never blocks the Android UI thread).
 * Fails closed on API &lt; 28, unavailable authenticators, cancellation, timeout, or errors.
 */
public final class DropPassAuth {
    private static final long AUTH_TIMEOUT_SEC = 60L;

    private DropPassAuth() {}

    @SuppressWarnings("deprecation")
    public static boolean authenticateSync(Activity activity, String title, String subtitle) {
        if (activity == null || activity.isFinishing() || activity.isDestroyed()) {
            return false;
        }
        if (Build.VERSION.SDK_INT < Build.VERSION_CODES.P) {
            return false;
        }
        if (Looper.myLooper() == Looper.getMainLooper()) {
            // Avoid deadlocking the UI thread where BiometricPrompt delivers callbacks.
            return false;
        }

        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
            BiometricManager bm = activity.getSystemService(BiometricManager.class);
            if (bm == null) return false;
            int allowed = BiometricManager.Authenticators.BIOMETRIC_STRONG
                    | BiometricManager.Authenticators.DEVICE_CREDENTIAL;
            if (bm.canAuthenticate(allowed) != BiometricManager.BIOMETRIC_SUCCESS) {
                return false;
            }
        }

        final CountDownLatch latch = new CountDownLatch(1);
        final AtomicBoolean passed = new AtomicBoolean(false);
        final CancellationSignal cancel = new CancellationSignal();

        activity.runOnUiThread(() -> {
            try {
                BiometricPrompt.Builder builder = new BiometricPrompt.Builder(activity)
                        .setTitle(title != null && !title.isEmpty() ? title : "验证身份")
                        .setSubtitle(subtitle != null ? subtitle : "解锁 DropPass 密钥库或批准授权请求");
                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
                    builder.setAllowedAuthenticators(
                            BiometricManager.Authenticators.BIOMETRIC_STRONG
                                    | BiometricManager.Authenticators.DEVICE_CREDENTIAL);
                } else {
                    builder.setDeviceCredentialAllowed(true);
                }
                BiometricPrompt prompt = builder.build();
                prompt.authenticate(cancel, activity.getMainExecutor(),
                        new BiometricPrompt.AuthenticationCallback() {
                            @Override
                            public void onAuthenticationSucceeded(BiometricPrompt.AuthenticationResult result) {
                                passed.set(true);
                                latch.countDown();
                            }

                            @Override
                            public void onAuthenticationError(int errorCode, CharSequence errString) {
                                passed.set(false);
                                latch.countDown();
                            }

                            @Override
                            public void onAuthenticationFailed() {
                                // Keep waiting until user cancels or succeeds / errors out.
                            }
                        });
            } catch (RuntimeException e) {
                passed.set(false);
                latch.countDown();
            }
        });

        try {
            if (!latch.await(AUTH_TIMEOUT_SEC, TimeUnit.SECONDS)) {
                cancel.cancel();
                return false;
            }
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            cancel.cancel();
            return false;
        }
        return passed.get();
    }
}
