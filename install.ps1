param(
    [string]$SourceDir,
    [string]$Destination = (Join-Path $env:LOCALAPPDATA 'Droppass/bin')
)
$ErrorActionPreference = 'Stop'

$archive = 'droppass-cli-windows-x64.zip'
$downloadBase = '@DROPPASS_DOWNLOAD_BASE@'
$expected = '@DROPPASS_CLI_WINDOWS_SHA256@'
if (-not $SourceDir -and $PSScriptRoot -and (Test-Path -LiteralPath (Join-Path $PSScriptRoot $archive))) {
    $SourceDir = $PSScriptRoot
}
$stage = Join-Path ([System.IO.Path]::GetTempPath()) ([guid]::NewGuid().ToString())
New-Item $stage -ItemType Directory | Out-Null
try {
    $zip = Join-Path $stage $archive
    if ($SourceDir) {
        Copy-Item -LiteralPath (Join-Path $SourceDir $archive) -Destination $zip
        if ($expected -notmatch '^[0-9a-fA-F]{64}$') {
            $expected = ((Get-Content -LiteralPath (Join-Path $SourceDir "$archive.sha256") -Raw).Trim() -split '\s+')[0]
        }
    } else {
        if (-not $downloadBase.StartsWith('https://') -or $expected -notmatch '^[0-9a-fA-F]{64}$') {
            throw 'No download base is configured. Pass a directory containing the archive and its checksum.'
        }
        Invoke-WebRequest -Uri "$downloadBase/$archive" -OutFile $zip
    }
    $actual = (Get-FileHash -LiteralPath $zip -Algorithm SHA256).Hash
    if ($expected -notmatch '^[0-9a-fA-F]{64}$' -or $actual -ne $expected) {
        throw 'Droppass archive checksum mismatch.'
    }
    Expand-Archive -LiteralPath $zip -DestinationPath $stage
    New-Item $Destination -ItemType Directory -Force | Out-Null
    Copy-Item -LiteralPath (Join-Path $stage 'droppass.exe') -Destination $Destination -Force
    Write-Output "Installed $(Join-Path $Destination 'droppass.exe')"
} finally {
    Remove-Item -LiteralPath $stage -Recurse -Force
}
