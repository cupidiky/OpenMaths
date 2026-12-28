# A single stage per invocation keeps long runs interruptible between official checks.
param([ValidateSet("prepare","next","list")][string]$Action = "list")
$ErrorActionPreference = 'Stop'
Set-Location (Split-Path -Parent $PSScriptRoot)
$env:Path = "C:\Program Files\Git\bin;C:\Program Files\GitHub CLI;$HOME\.elan\bin;$env:Path"
$env:PYTHONUTF8 = "1"
$env:LEAN_NUM_THREADS = "1"
$records = Get-Content research/41d1bcab/counting-map.json -Raw | ConvertFrom-Json
$rows = foreach ($record in $records) {
    $file = $record.path
    if ((Get-FileHash -LiteralPath $file).Hash -ne $record.sha256 -or
        (Get-FileHash -LiteralPath ".local/current/$file").Hash -ne $record.sha256) {
        throw "Review changed file $file"
    }
    $step = [IO.Path]::GetFileNameWithoutExtension($file).Substring('ComplexityTheory.P_ne_NP.'.Length)
    if ($step -notmatch '^R2\.H3\.R2\.H1\.R4(\.H1\.R1)*(\.H[23])?$') { throw "Wrong route $step" }
    $report = "checks/41d1bcab/$step"
    $status = 'pending'
    if ((Test-Path "$report.json") -and (Test-Path "$report.sha256")) {
        $data = Get-Content "$report.json" -Encoding utf8 -Raw | ConvertFrom-Json
        if ($data.problem -ne "ComplexityTheory.P_ne_NP.$step" -or
            (Get-Content "$report.sha256" -Raw).Trim() -ne "$($record.sha256)  $file") {
            throw "Inconsistent saved check $step"
        }
        $status = $data.verdict
    }
    [PSCustomObject]@{Step=$step; Status=$status; Reduction=$file.StartsWith("reductions/")}
}
$ordered = @($rows | Sort-Object @{Expression="Reduction";Descending=$true},@{Expression={$_.Step.Length}},Step)
if ($ordered.Count -ne 16) { throw 'Expected 16 checked inputs' }
if ($Action -eq 'list') { $ordered | Format-Table -AutoSize; return }
if (Test-Path .local/dec27-batch-busy) { throw 'Shared compiler cache in use.' }
if ($Action -eq 'prepare') {
    $deepest = ($ordered | Where-Object Reduction | Select-Object -Last 1).Step
    # oma_stage visits the complete import closure of this reduction.
    New-Item -ItemType Directory -Force checks/41d1bcab | Out-Null
    $stamp = Get-Date -Format 'yyyyMMdd-HHmmss'
    bash tools/oma-local.sh current prepare $deepest 2>&1 | Tee-Object "checks/41d1bcab/prepare-$stamp.log"
    exit $LASTEXITCODE
}
$next = $ordered | Where-Object { $_.Status -ne "accepted" } | Select-Object -First 1
if ($null -eq $next) {
    python -X utf8 tools/audit-local.py --current
    exit $LASTEXITCODE
}
& ./tools/check-local.ps1 -Current -Steps @($next.Step)
if ($LASTEXITCODE) { exit $LASTEXITCODE }
python -X utf8 tools/audit-local.py --current $next.Step
exit $LASTEXITCODE
