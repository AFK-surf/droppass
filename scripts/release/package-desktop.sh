#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
helper="$(cd "${1:?pass the staged Farview helper directory}" && pwd)"
output="${2:?pass the release output directory}"
version="${DROPPASS_VERSION:?set DROPPASS_VERSION to the release version without v}"
mkdir -p "$output"
output="$(cd "$output" && pwd)"
stage="$(mktemp -d)"
trap 'rm -rf "$stage"' EXIT

case "$(uname -s)-$(uname -m)" in
    Darwin-arm64)
        platform=macos-arm64
        app="$stage/Droppass.app"
        dest="$app/Contents/MacOS"
        binary=droppass-vault
        ;;
    Linux-x86_64)
        platform=linux-x64
        dest="$stage/droppass-desktop-$platform"
        binary=droppass-vault
        ;;
    MINGW*-x86_64 | MSYS*-x86_64)
        platform=windows-x64
        dest="$stage/droppass-desktop-$platform"
        binary=droppass-vault.exe
        ;;
    *) echo "Unsupported release host" >&2; exit 1 ;;
esac

suffix=""
if [[ "$platform" == windows-x64 ]]; then suffix=.exe; fi
test -f "$helper/pion-host$suffix"
test -f "$helper/pion-app$suffix"
test -f "$helper/LICENSE"
test -f "$helper/THIRD_PARTY_NOTICES.md"
mkdir -p "$dest/farview"
python3 "$root/scripts/release/distribution.py" desktop "$version" "$dest/DROPPASS_RELEASE.json"
cp -R "$helper/." "$dest/farview/"
(cd "$root" && "${PIONC:-pionc}" build --release apps/vault -o "$dest/$binary")

case "$platform" in
    macos-arm64)
        resources="$app/Contents/Resources"
        mkdir -p "$resources/farview"
        mv "$dest/DROPPASS_RELEASE.json" "$resources/"
        ln -s ../Resources/DROPPASS_RELEASE.json "$dest/DROPPASS_RELEASE.json"
        mv "$dest/farview/LICENSE" "$dest/farview/THIRD_PARTY_NOTICES.md" "$resources/farview/"
        if [[ -d "$dest/farview/LICENSES" ]]; then
            mv "$dest/farview/LICENSES" "$resources/farview/"
        fi
        : "${FARVIEW_SOURCE:?pass the checked-out pinned Farview source}"
        mac_archive="Droppass-$version-$platform"
        if [[ "${DROPPASS_MAC_AD_HOC:-}" == 1 ]]; then
            if [[ "${GITHUB_REF_TYPE:-}" == tag ]]; then
                echo "Tag builds require Developer ID signing and notarization" >&2
                exit 1
            fi
            mac_archive="$mac_archive-unsigned"
            python3 "$root/scripts/release/macos-metadata.py" "$app/Contents/Info.plist" "$version"
            signing=(--force --sign -)
            app_entitlements=()
        else
            : "${DROPPASS_MAC_PROFILE:?pass the Developer ID provisioning profile path}"
            : "${FV_SIGN_KEYCHAIN:?import the company signing keychain}"
            : "${FV_SIGN_IDENTITY:?import the company Developer ID identity}"
            ditto "$DROPPASS_MAC_PROFILE" "$app/Contents/embedded.provisionprofile"
            security cms -D -i "$app/Contents/embedded.provisionprofile" -o "$stage/profile.plist"
            python3 "$root/scripts/release/macos-metadata.py" "$app/Contents/Info.plist" "$version" \
                "$stage/Droppass.entitlements" "$stage/profile.plist"
            signing=(--force --options runtime --timestamp --keychain "$FV_SIGN_KEYCHAIN" --sign "$FV_SIGN_IDENTITY")
            app_entitlements=(--entitlements "$stage/Droppass.entitlements")
        fi
        cat > "$stage/FarviewHost.entitlements" <<'PLIST'
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0">
<dict>
    <key>com.apple.security.cs.allow-jit</key><true/>
    <key>com.apple.security.cs.allow-unsigned-executable-memory</key><true/>
</dict>
</plist>
PLIST
        while IFS= read -r -d '' file; do
            if file -b "$file" | grep -q 'Mach-O'; then
                entitlements=()
                if [[ "$file" == "$dest/farview/bin/host" ]]; then
                    entitlements=(--entitlements "$stage/FarviewHost.entitlements")
                fi
                codesign "${signing[@]}" ${entitlements[@]+"${entitlements[@]}"} "$file"
            fi
        done < <(find "$dest/farview" -type f -print0)
        codesign "${signing[@]}" ${app_entitlements[@]+"${app_entitlements[@]}"} "$app"
        codesign --verify --deep --strict "$app"
        archive="$mac_archive.dmg"
        if [[ "${DROPPASS_MAC_AD_HOC:-}" == 1 ]]; then
            mkdir "$stage/dmg"
            mv "$app" "$stage/dmg/"
            app="$stage/dmg/Droppass.app"
            ln -s /Applications "$stage/dmg/Applications"
            source "$FARVIEW_SOURCE/tools/hdiutil_retry.sh"
            hdiutil_retry create -volname Droppass \
                -srcfolder "$stage/dmg" -format UDZO "$output/$archive"
        else
            cp "$FARVIEW_SOURCE/tools/hdiutil_retry.sh" "$stage/"
            sed 's/"Farview"/"Droppass"/; s/Farview.zip/Droppass.zip/g' \
                "$FARVIEW_SOURCE/tools/mac_signing.sh" > "$stage/mac_signing.sh"
            bash "$stage/mac_signing.sh" notarize "$app" "$output/$archive"
        fi
        ditto -c -k --sequesterRsrc --keepParent "$app" "$output/$mac_archive.app.zip"
        ;;
    linux-x64)
        archive="droppass-desktop-$platform.tar.gz"
        tar -C "$stage" -czf "$output/$archive" "$(basename "$dest")"
        ;;
    windows-x64)
        archive="droppass-desktop-$platform.zip"
        : "${DROPPASS_WINDOWS_RUNTIME_DIR:?pass the UCRT runtime directory}"
        scan="$dest/$binary"
        for object in "$scan" "$DROPPASS_WINDOWS_RUNTIME_DIR/libsqlite3-0.dll"; do
            while IFS= read -r library; do
                if [[ -f "$DROPPASS_WINDOWS_RUNTIME_DIR/$library" ]]; then
                    install -m 644 "$DROPPASS_WINDOWS_RUNTIME_DIR/$library" "$dest/$library"
                fi
            done < <(objdump -p "$object" | sed -n 's/^[[:space:]]*DLL Name: //p')
        done
        DROPPASS_DESKTOP_DIR="$(cygpath -aw "$dest")" DROPPASS_DESKTOP_ARCHIVE="$(cygpath -aw "$output/$archive")" \
            pwsh -NoProfile -Command 'Compress-Archive -LiteralPath $env:DROPPASS_DESKTOP_DIR -DestinationPath $env:DROPPASS_DESKTOP_ARCHIVE -Force'
        ;;
esac

(
    cd "$output"
    if [[ "$platform" == macos-arm64 ]]; then
        shasum -a 256 "$archive" "$mac_archive.app.zip" > "$archive.sha256"
    else
        sha256sum "$archive" > "$archive.sha256"
    fi
)
