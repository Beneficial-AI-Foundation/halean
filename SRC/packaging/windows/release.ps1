<#
.SYNOPSIS
  Builds, checks and packs the Windows x86_64 release of HALean, offline and reproducibly.
.DESCRIPTION
  -Deps holds the three files pinned below (and in [platform.windows-x86_64] of
  veriapps-build.toml): the Lean toolchain, an embeddable Python that runs the checks, and the
  PyYAML source the scenario suites read their cases with. Nothing of Python or PyYAML is shipped.
  Needs only what Windows brings: PowerShell 5.1 and tar.exe. HALean has no Lake dependencies and
  no C code; Lean's own clang links the executables. SOURCE_DATE_EPOCH must be set.
.EXAMPLE
  powershell -ExecutionPolicy Bypass -File SRC\packaging\windows\release.ps1 -Deps C:\deps -Out C:\out
#>
param(
    [Parameter(Mandatory = $true)] [string] $Deps,
    [Parameter(Mandatory = $true)] [string] $Out
)
$ErrorActionPreference = 'Stop'
$ProgressPreference = 'SilentlyContinue'

$LeanZip = 'lean-4.36.0-windows.zip'
$PythonZip = 'python-3.12.10-embed-amd64.zip'
$PyYaml = 'pyyaml-6.0.5.tar.gz'
$Pinned = [ordered]@{
    $LeanZip   = '5af5f955df6cfe37082d71c56c7d47fe620faa9f59e14b917b43976c08dc676b'
    $PythonZip = '4acbed6dd1c744b0376e3b1cf57ce906f9dc9e95e68824584c8099a63025a3c3'
    $PyYaml    = '0a4ff1cc504d5eb9d6b29df2b701379809d9a98a6d30c09a0ae135feb9b3b5f4'
}
$Exes = 'halean-automation', 'halean-script'

function Step([string] $Message) { Write-Host "==> $Message" }
# Runs a program; only its exit status counts (programs may write progress to stderr).
function Invoke-Checked([string] $What, [scriptblock] $Block) {
    $saved = $ErrorActionPreference
    $ErrorActionPreference = 'Continue'
    try { & $Block 2>&1 | ForEach-Object { "$_" } } finally { $ErrorActionPreference = $saved }
    if ($LASTEXITCODE -ne 0) { throw "$What failed with exit status $LASTEXITCODE" }
}

if (-not $env:SOURCE_DATE_EPOCH) { throw 'SOURCE_DATE_EPOCH must be set' }
$Root = Split-Path -Parent (Split-Path -Parent (Split-Path -Parent $PSScriptRoot))
$Deps = (Resolve-Path $Deps).Path
New-Item -ItemType Directory -Force $Out | Out-Null
$Zip = Join-Path (Resolve-Path $Out).Path 'HALean-windows-x86_64.zip'

Step 'Checking the pinned inputs'
foreach ($name in $Pinned.Keys) {
    $hash = (Get-FileHash -Algorithm SHA256 -LiteralPath (Join-Path $Deps $name)).Hash.ToLower()
    if ($hash -ne $Pinned[$name]) { throw "SHA-256 mismatch for ${name}: $hash, expected $($Pinned[$name])" }
}

$Work = Join-Path ([IO.Path]::GetTempPath()) ('halean-' + [Guid]::NewGuid().ToString('N').Substring(0, 8))
New-Item -ItemType Directory -Force $Work | Out-Null
try {
    Step 'Unpacking Lean, Python and PyYAML'
    $Tar = Join-Path $env:SystemRoot 'System32\tar.exe'
    $Lean = Join-Path $Work 'lean'
    $Python = Join-Path $Work 'python'
    New-Item -ItemType Directory -Force $Lean, $Python | Out-Null
    Invoke-Checked 'Lean unpack' { & $Tar -xf (Join-Path $Deps $LeanZip) -C $Lean --strip-components=1 }
    Invoke-Checked 'Python unpack' { & $Tar -xf (Join-Path $Deps $PythonZip) -C $Python }
    Invoke-Checked 'PyYAML unpack' { & $Tar -xf (Join-Path $Deps $PyYaml) -C $Work }
    # The embeddable Python takes its module path from this file only. PyYAML's path is relative
    # to the file's folder, so that it stays ASCII whatever the temporary folder is called.
    $Yaml = '..\' + ($PyYaml -replace '\.tar\.gz$', '\lib')
    Set-Content -Encoding ascii (Join-Path $Python 'python312._pth') @('python312.zip', '.', $Yaml)
    $Py = Join-Path $Python 'python.exe'

    # A fixed environment: only Lean and Windows itself on the PATH.
    $env:PATH = "$Lean\bin;$env:SystemRoot\System32;$env:SystemRoot"
    $env:TZ = 'UTC'
    $env:PYTHONDONTWRITEBYTECODE = '1'
    foreach ($v in 'LEAN_CC', 'LEAN_PATH', 'LEAN_SYSROOT', 'ELAN_TOOLCHAIN', 'CC', 'CFLAGS', 'LDFLAGS') {
        Remove-Item "Env:$v" -ErrorAction SilentlyContinue
    }
    $want = ((Get-Content -Raw (Join-Path $Root 'SRC\LEAN\lean-toolchain')) -replace '.*:v', '').Trim()
    $have = & "$Lean\bin\lean.exe" --version
    if ("$have" -notmatch [regex]::Escape("version $want,")) { throw "$LeanZip is not Lean $want ($have)" }

    Step 'Building the libraries (every proof) and the two executables'
    Push-Location (Join-Path $Root 'SRC\LEAN')
    try {
        $log = Join-Path $Work 'build.log'
        Invoke-Checked 'lake build' { lake build } | Tee-Object -FilePath $log
        Invoke-Checked 'lake build (executables)' { lake build @Exes }
        if (Select-String -Quiet -Path $log -Pattern 'declaration uses .?sorry') { throw 'sorry in the build' }

        # The axiom audit of specs.csv, the axiom audit of every theorem in the project, and the
        # engine's scenario suites (no Home Assistant needed).
        Step 'Checking the axioms'
        Invoke-Checked 'check_axioms.py' { & $Py -X utf8 "$Root\SRC\packaging\check_axioms.py" "$Root\specs.csv" HALeanProofs PROOF.HALeanProofs }
        Invoke-Checked 'Axioms.lean' { lake env lean ..\TOOLS\Axioms.lean }
    } finally { Pop-Location }

    Step 'Staging the same files as in the Linux release'
    $Dist = Join-Path $Work 'dist\HALean'
    New-Item -ItemType Directory -Force "$Dist\bin", "$Dist\bridge" | Out-Null
    foreach ($e in $Exes) { Copy-Item "$Root\SRC\LEAN\.lake\build\bin\$e.exe" "$Dist\bin" }
    Copy-Item "$Root\SRC\bridge\bridge.py", "$Root\SRC\bridge\protocol.py" "$Dist\bridge"
    Copy-Item "$Root\LICENSE", "$Root\NOTICE" $Dist
    Copy-Item -Recurse "$Root\LICENSES" "$Dist\LICENSES"
    Copy-Item -Recurse "$Root\SRC\packaging\examples" "$Dist\examples"
    $readme = @'
HALean (windows-x86_64)

HALean runs your Home Assistant automations in an engine written in Lean, next
to Home Assistant. It is a proof of concept: start with a dry run.

bin\halean-automation.exe  the automation engine (JSON lines on stdin/stdout)
bin\halean-script.exe      the same engine with scripts (--scripts)
bridge\bridge.py           connects the engine to a running Home Assistant
examples\                  a sample automations.yaml and a recorded engine input

You need a running Home Assistant, a long-lived access token of an admin user,
and Python 3.13 or later; uv installs the rest. The bridge finds the engine in
bin\ next to it. Without uv: python -m venv venv, then venv\Scripts\pip install
pyyaml "websockets>=13" tzdata, and use venv\Scripts\python instead of uv run.

1. Dry run: the bridge loads your automations and only logs the service calls
   it would make. In PowerShell, from this folder (the second line waits for
   you to paste the token and press Enter; it is not shown):

     $env:HA_URL = "ws://homeassistant.local:8123/api/websocket"
     $t = Read-Host -AsSecureString "Long-lived access token"
     $env:HA_TOKEN = [Net.NetworkCredential]::new('', $t).Password
     uv run bridge\bridge.py C:\path\to\automations.yaml --dry-run

   At start it logs "engine running N of M automations" and names each one it
   does not run ("... stays in HA: <reason>"): keep those on in Home Assistant.
   Leave it running for a while and check the log for errors at run time. An
   automation that logs errors there (for example one whose template uses
   isdigit or isalpha on accented text) does not work in HALean; to keep it in
   Home Assistant, give it initial_state: true (the bridge leaves those in HA).

2. For each automation the engine runs, turn Home Assistant's own copy off
   (automation.turn_off) so it does not run twice. Then start the bridge
   without --dry-run. --scripts scripts.yaml runs those scripts in the engine
   too (remove them from Home Assistant's scripts.yaml); --status-entity
   input_text.<name> shows the engine's activity in Home Assistant.

3. When Home Assistant restarts, the bridge connects again by itself and starts
   over.

To stop using HALean, stop the bridge, turn Home Assistant's copies of the
automations back on, and put back any scripts you moved out of scripts.yaml.

The token gives full access to your Home Assistant: keep it out of
automations.yaml, shared scripts and files others can read.

To see the engine work without Home Assistant, give it the sample input; it
writes one reply line per input line:

     Get-Content examples\door.jsonl | bin\halean-automation.exe

Source and full documentation (supported automations, known gaps):
https://github.com/Beneficial-AI-Foundation/halean
'@
    [IO.File]::WriteAllText("$Dist\README.txt", ($readme -replace "`r`n", "`n") + "`n")

    # The suites run the executables of the build folder, which are the files staged above. Lean is
    # off the PATH by now: they must run with nothing but Windows' own libraries.
    Step 'Running the scenario suites'
    $env:PATH = "$env:SystemRoot\System32;$env:SystemRoot"
    Invoke-Checked 'run_scenarios.py' { & $Py -X utf8 "$Root\SRC\tests\run_scenarios.py" }
    Invoke-Checked 'run_script_scenarios.py' { & $Py -X utf8 "$Root\SRC\tests\run_script_scenarios.py" }

    Step 'Packing'
    Invoke-Checked 'pack_zip.py' { & $Py -X utf8 "$Root\SRC\packaging\pack_zip.py" $Dist $Zip }
    Write-Host ((Get-FileHash -Algorithm SHA256 -LiteralPath $Zip).Hash.ToLower() + "  $Zip")
} finally {
    Remove-Item -Recurse -Force $Work -ErrorAction SilentlyContinue
}
