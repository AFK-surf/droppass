param(
    [Parameter(Mandatory = $true)][string]$SourceDir,
    [Parameter(Mandatory = $true)][string]$Toolchain,
    [Parameter(Mandatory = $true)][string]$Destination
)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $true
$source = (Resolve-Path $SourceDir).Path
$pion = (Resolve-Path $Toolchain).Path
$destination = [IO.Path]::GetFullPath($Destination)
$llvm = Join-Path $env:ProgramFiles 'LLVM/bin'
$vswhere = Join-Path ${env:ProgramFiles(x86)} 'Microsoft Visual Studio/Installer/vswhere.exe'
$vs = & $vswhere -latest -version '[17.0,18.0)' -requires Microsoft.VisualStudio.Component.VC.Tools.x86.x64 -property installationPath
if (-not $vs) { throw 'Visual Studio 2022 x64 tools are required.' }
$vcvars = Join-Path $vs 'VC/Auxiliary/Build/vcvars64.bat'

$revision = git -C $pion rev-parse HEAD
if ((Get-Content "$source/tools/deps.env") -cnotcontains "PION_REV=$revision") {
    throw 'The Pion checkout does not match the pinned Farview compiler.'
}
Push-Location $source
try {
    $env:Path = "$llvm;$env:Path"
    & './tools/deps_pion_win.ps1'
    $setup = Join-Path ([IO.Path]::GetTempPath()) ("droppass-vcvars-" + [guid]::NewGuid().ToString() + ".cmd")
    try {
        @("call `"$vcvars`" >nul", 'if errorlevel 1 exit /b 1', 'set') | Set-Content -LiteralPath $setup -Encoding Ascii
        $vars = & $env:ComSpec /d /c $setup
    } finally {
        Remove-Item -LiteralPath $setup -Force
    }
    foreach ($line in $vars) {
        if ($line -match '^([^=]+)=(.*)$') {
            [Environment]::SetEnvironmentVariable($Matches[1], $Matches[2], 'Process')
        }
    }
    $env:PATH = "$llvm;$source/deps/node/lib;$env:Path"
    $env:CC = Join-Path $llvm 'clang.exe'
    $env:CXX = Join-Path $llvm 'clang++.exe'
    $env:PION_WIN_ABI = 'msvc'
    $env:PION_SRC = $pion
    $env:PION_QBE = Join-Path $pion 'out/qbe.exe'
    $env:PION_RT_LIB = ''
    $env:CPATH = Join-Path $pion 'runtime'
    $env:PION_CACHE_DIR = Join-Path $source '.pion-cas'
    $compiler = Join-Path $pion 'out/pionc_win.exe'
    New-Item out -ItemType Directory -Force | Out-Null
    foreach ($component in 'host', 'app', 'agent') {
        & $compiler build --jobs 4 -o "out/pion-$component.exe" "pion/cmd/$component"
    }
    Copy-Item -LiteralPath 'deps/node/lib/libnode.dll' -Destination 'out/libnode.dll'
    $version = '0.1.0'
    & './tools/package_win_app.ps1' -Version $version -PrebuiltDir out
    $stage = Join-Path ([IO.Path]::GetTempPath()) ([guid]::NewGuid().ToString())
    try {
        Expand-Archive -LiteralPath "dist/Farview-$version-windows-x64.zip" -DestinationPath $stage
        $package = Join-Path $stage "Farview-$version-windows-x64"
        New-Item $destination -ItemType Directory -Force | Out-Null
        foreach ($item in 'pion-host.exe', 'pion-app.exe', 'libnode.dll', 'LICENSE', 'LICENSES', 'THIRD_PARTY_NOTICES.md') {
            Copy-Item -LiteralPath (Join-Path $package $item) -Destination $destination -Recurse -Force
        }
        # libnode.dll loads the VS 2022 redistributable CRT beside the host.
        $crt = Join-Path $env:VCToolsRedistDir 'x64/Microsoft.VC143.CRT'
        foreach ($name in 'msvcp140.dll', 'msvcp140_atomic_wait.dll', 'vcruntime140.dll', 'vcruntime140_1.dll') {
            Copy-Item -LiteralPath (Join-Path $crt $name) -Destination $destination -Force
        }
    } finally {
        if (Test-Path -LiteralPath $stage) { Remove-Item -LiteralPath $stage -Recurse -Force }
    }
} finally {
    Pop-Location
}
