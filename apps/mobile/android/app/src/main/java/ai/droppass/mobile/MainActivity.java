package ai.droppass.mobile;

import android.content.Intent;
import android.os.Bundle;

import dev.invar.Natives;

/**
 * DropPass Android entrypoint extending Invar's {@link dev.invar.MainActivity}.
 * Wires Keystore/storage initialization before {@code super.onCreate} triggers {@code Native.start()},
 * intercepts {@code droppass://auth/callback} deep links across cold and warm launches, and
 * registers native call handlers for biometric verification and notification permissions.
 */
public class MainActivity extends dev.invar.MainActivity {
    @Override
    protected void onCreate(Bundle saved) {
        DropPassBridge.init(getApplicationContext(), this);
        Natives.put("droppass.auth.check", (params, reply) -> new Thread(() -> {
            boolean ok = DropPassBridge.authCheck();
            if (ok) {
                reply.ok("{\"ok\":true}");
            } else {
                reply.fail("authentication failed");
            }
        }, "droppass-auth").start());
        Natives.put("droppass.push.register", (params, reply) -> {
            boolean ok = DropPassBridge.registerPush();
            if (ok) {
                reply.ok("{\"requested\":true}");
            } else {
                reply.fail("push registration unavailable");
            }
        });
        DropPassBridge.handleOAuthIntent(getIntent());
        super.onCreate(saved);
    }

    @Override
    protected void onNewIntent(Intent intent) {
        setIntent(intent);
        DropPassBridge.handleOAuthIntent(intent);
        super.onNewIntent(intent);
    }

    @Override
    protected void onDestroy() {
        Natives.remove("droppass.auth.check");
        Natives.remove("droppass.push.register");
        super.onDestroy();
    }
}
