package ai.droppass.mobile;

import android.content.Context;
import android.security.keystore.KeyGenParameterSpec;
import android.security.keystore.KeyProperties;

import java.io.File;
import java.io.FileInputStream;
import java.io.FileOutputStream;
import java.io.IOException;
import java.security.GeneralSecurityException;
import java.security.KeyStore;
import java.security.SecureRandom;
import java.util.Arrays;

import javax.crypto.Cipher;
import javax.crypto.KeyGenerator;
import javax.crypto.SecretKey;
import javax.crypto.spec.GCMParameterSpec;

/**
 * Hardware-backed Android Keystore wrapper protecting DropPass Mobile's device-bound
 * secrets inside {@code noBackupFilesDir}:
 * - 96-byte vault key bundle (`core::VAULT_KEY_BUNDLE_BYTES` = metadata + blob + sync)
 * - 32-byte Profile 4 device identity seed
 *
 * Fails closed on any corrupt file length or decryption error; never overwrites an
 * existing sealed key file.
 */
public final class DropPassKeystore {
    public static final int VAULT_KEY_BUNDLE_BYTES = 96;
    public static final int DEVICE_SEED_BYTES = 32;

    private static final String ANDROID_KEYSTORE = "AndroidKeyStore";
    private static final String MASTER_KEY_ALIAS = "droppass_vault_master_v1";
    private static final String VAULT_BUNDLE_FILE = "vault.key.enc";
    private static final String DEVICE_SEED_FILE = "device.seed.enc";
    private static final byte FORMAT_VERSION = 1;
    private static final int GCM_IV_BYTES = 12;
    private static final int GCM_TAG_BITS = 128;
    private static final int GCM_TAG_BYTES = GCM_TAG_BITS / 8;

    private DropPassKeystore() {}

    public static synchronized byte[] readOrCreateVaultKeyBundle(Context context)
            throws IOException, GeneralSecurityException {
        return readOrCreateSecret(context, VAULT_BUNDLE_FILE, VAULT_KEY_BUNDLE_BYTES);
    }

    public static synchronized byte[] readOrCreateDeviceSeed(Context context)
            throws IOException, GeneralSecurityException {
        return readOrCreateSecret(context, DEVICE_SEED_FILE, DEVICE_SEED_BYTES);
    }

    private static SecretKey getOrCreateMasterKey() throws IOException, GeneralSecurityException {
        KeyStore ks = KeyStore.getInstance(ANDROID_KEYSTORE);
        ks.load(null);
        if (ks.containsAlias(MASTER_KEY_ALIAS)) {
            SecretKey existing = (SecretKey) ks.getKey(MASTER_KEY_ALIAS, null);
            if (existing == null) {
                throw new GeneralSecurityException("Keystore master key entry is null");
            }
            return existing;
        }
        KeyGenerator gen = KeyGenerator.getInstance(KeyProperties.KEY_ALGORITHM_AES, ANDROID_KEYSTORE);
        KeyGenParameterSpec spec = new KeyGenParameterSpec.Builder(
                MASTER_KEY_ALIAS,
                KeyProperties.PURPOSE_ENCRYPT | KeyProperties.PURPOSE_DECRYPT)
                .setBlockModes(KeyProperties.BLOCK_MODE_GCM)
                .setEncryptionPaddings(KeyProperties.ENCRYPTION_PADDING_NONE)
                .setKeySize(256)
                .setRandomizedEncryptionRequired(true)
                .build();
        gen.init(spec);
        return gen.generateKey();
    }

    private static byte[] readOrCreateSecret(Context context, String fileName, int expectedLen)
            throws IOException, GeneralSecurityException {
        if (context == null) {
            throw new IllegalStateException("Android application context is not initialized");
        }
        File dir = context.getNoBackupFilesDir();
        if (!dir.exists() && !dir.mkdirs()) {
            throw new IOException("Unable to create no-backup key directory");
        }
        File target = new File(dir, fileName);
        if (target.exists()) {
            return unsealFile(target, expectedLen);
        }

        byte[] plain = new byte[expectedLen];
        try {
            new SecureRandom().nextBytes(plain);
            sealFileAtomic(dir, target, plain);
            return Arrays.copyOf(plain, plain.length);
        } finally {
            Arrays.fill(plain, (byte) 0);
        }
    }

    private static void sealFileAtomic(File dir, File target, byte[] plain)
            throws IOException, GeneralSecurityException {
        SecretKey key = getOrCreateMasterKey();
        Cipher cipher = Cipher.getInstance("AES/GCM/NoPadding");
        cipher.init(Cipher.ENCRYPT_MODE, key);
        byte[] iv = cipher.getIV();
        if (iv == null || iv.length != GCM_IV_BYTES) {
            throw new GeneralSecurityException("Unexpected GCM IV length");
        }
        byte[] ciphertext = cipher.doFinal(plain);
        File tmp = new File(dir, target.getName() + ".tmp");
        try (FileOutputStream fos = new FileOutputStream(tmp)) {
            fos.write(FORMAT_VERSION);
            fos.write(iv.length);
            fos.write(iv);
            fos.write(ciphertext);
            fos.getFD().sync();
        } catch (IOException e) {
            //noinspection ResultOfMethodCallIgnored
            tmp.delete();
            throw e;
        }
        if (!tmp.renameTo(target)) {
            //noinspection ResultOfMethodCallIgnored
            tmp.delete();
            throw new IOException("Atomic rename failed for wrapped key file");
        }
    }

    private static byte[] unsealFile(File target, int expectedLen)
            throws IOException, GeneralSecurityException {
        int expectedFileLen = 2 + GCM_IV_BYTES + expectedLen + GCM_TAG_BYTES;
        long fileLen = target.length();
        if (fileLen != expectedFileLen) {
            throw new IOException("本机密钥文件长度异常，已拒绝覆盖现有数据");
        }
        byte[] raw = new byte[expectedFileLen];
        try (FileInputStream fis = new FileInputStream(target)) {
            int offset = 0;
            while (offset < raw.length) {
                int n = fis.read(raw, offset, raw.length - offset);
                if (n < 0) {
                    throw new IOException("Unexpected EOF reading wrapped key file");
                }
                offset += n;
            }
        }
        if (raw[0] != FORMAT_VERSION || raw[1] != GCM_IV_BYTES) {
            throw new IOException("本机密钥文件格式不受支持");
        }
        byte[] iv = Arrays.copyOfRange(raw, 2, 2 + GCM_IV_BYTES);
        byte[] ciphertext = Arrays.copyOfRange(raw, 2 + GCM_IV_BYTES, raw.length);
        SecretKey key = getOrCreateMasterKey();
        Cipher cipher = Cipher.getInstance("AES/GCM/NoPadding");
        cipher.init(Cipher.DECRYPT_MODE, key, new GCMParameterSpec(GCM_TAG_BITS, iv));
        byte[] plain = cipher.doFinal(ciphertext);
        if (plain.length != expectedLen) {
            Arrays.fill(plain, (byte) 0);
            throw new IOException("解密后的本机密钥长度异常");
        }
        return plain;
    }
}
