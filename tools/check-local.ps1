param(
    [string[]]$Steps = @('R1.H2.R2.H2.R2.H3', 'R18.H2', 'R12.H2', 'R12.H3', 'R1.H2.R2.H2.R2.H2'),
    [switch]$Upstream
)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-Location (Split-Path -Parent $PSScriptRoot)
$env:Path = "C:\Program Files\Git\bin;C:\Program Files\GitHub CLI;$HOME\.elan\bin;$env:Path"
if (!$env:LEAN_NUM_THREADS) { $env:LEAN_NUM_THREADS = '1' }
$reports = if ($Upstream) { 'checks/upstream' } else { 'checks' }
New-Item -ItemType Directory -Force -Path $reports | Out-Null
$run = Get-Date -Format 'yyyyMMdd-HHmmss-fff'
$failed = $false
foreach ($step in $Steps) {
    if ($step -notmatch '^R[0-9]+(\.H[0-9]+\.R[0-9]+)*(\.H[0-9]+)?$') { throw 'Invalid step ID' }
    $id = "ComplexityTheory.P_ne_NP.$step"
    $folder = if ($step -match '(^|\.)R[0-9]+$') { 'reductions' } else { 'proofs' }
    $source = "$folder/$id.lean"
    $inputPath = $source
    if ($Upstream) {
        $inputPath = ".oma-upstream/$source"
        $commit = '0ef96307bebb118f2886696a0620199afdf0c5dc'
        git -C .oma-upstream cat-file -e "${commit}:$source"
        if ($LASTEXITCODE -ne 0) { throw "Not an upstream source at $commit" }
        git -C .oma-upstream diff --quiet $commit -- $source
        if ($LASTEXITCODE -ne 0) { throw "Upstream source differs from $commit" }
    }
    $hash = (Get-FileHash -LiteralPath $inputPath).Hash
    if ($hash -ne (Get-FileHash -LiteralPath ".oma-upstream/$source").Hash) {
        throw "Local source differs from checker copy for $id"
    }
    $path = ".oma-upstream/.oma/verdict.json"
    $previous = if (Test-Path $path) { (Get-Item $path).LastWriteTimeUtc }
    # Keep the exact prior reports available even if the next invocation fails.
    if (Test-Path "$reports/$step.log") {
        $archive = "$reports/history/before-$run"
        New-Item -ItemType Directory -Force -Path $archive | Out-Null
        foreach ($ext in 'log','json','sha256') {
            $prior = "$reports/$step.$ext"
            if (Test-Path -LiteralPath $prior) {
                Copy-Item -LiteralPath $prior -Destination $archive
            }
        }
    }
    Write-Output "Checking $id"
    bash tools/oma-local.sh check $id 2>&1 | Tee-Object -FilePath "$reports/$step.log"
    $code = $LASTEXITCODE
    if (!(Test-Path $path) -or (Get-Item $path).LastWriteTimeUtc -eq $previous) {
        throw "No fresh checker verdict for $id"
    }
    $report = Get-Content -LiteralPath $path -Raw -Encoding utf8 | ConvertFrom-Json
    if ($report.problem -ne $id) { throw "Unexpected result for $id" }
    if ($hash -ne (Get-FileHash -LiteralPath ".oma-upstream/$source").Hash -or
        $hash -ne (Get-FileHash -LiteralPath $inputPath).Hash) {
        throw "Source changed during the check of $id"
    }
    Copy-Item -LiteralPath $path -Destination "$reports/$step.json"
    Set-Content -LiteralPath "$reports/$step.sha256" -Value "$hash  $inputPath" -Encoding ascii
    if ($report.verdict -eq 'fault') { Write-Warning "Checker fault at $id. Inspect $reports/$step.json" }
    if ($code -ne 0 -or $report.verdict -ne 'accepted') { $failed = $true }
}
if ($failed) { exit 1 }
