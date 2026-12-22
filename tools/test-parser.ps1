# Diagnostic only. Use check-local.ps1 for the actual OMA target.
Set-Location (Split-Path -Parent $PSScriptRoot)
$env:ELAN_HOME="$PWD\.local\elan"
$env:MATHLIB_CACHE_DIR="$PWD\.local\mathlib-cache"
$env:Path = "$HOME\.elan\bin;$env:Path"
$env:LEAN_NUM_THREADS="1"
$env:PYTHONUTF8="1"
$env:PYTHONIOENCODING="utf-8"
$source=Get-Content -Raw -Encoding utf8 proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H2.lean
function Select-SourcePart([string]$start,[string]$end) {
 $a=$source.IndexOf($start)
 $b=$source.IndexOf($end,$a+1)
 if($a -lt 0 -or $b -le $a) {throw $start}
 $source.Substring($a,$b-$a)
}
$prelude="import Init`nlocal notation `"ℕ`" => Nat`nopen scoped Classical`nset_option autoImplicit false`nnamespace OpenMaths.SatPrefix`nprivate abbrev W := List Bool`n"
$code=$prelude+(Select-SourcePart 'private abbrev Lit ' 'private theorem emitted')+
"private def pin (p : W × W) : W := units 0 p.2 ++ p.1`nprivate theorem pin_eq (x w : W) : pin (x,w) = units 0 w ++ x := rfl`n"+
(Select-SourcePart 'private def triples' 'theorem driver')+
"#print axioms pin_spec`nend OpenMaths.SatPrefix`n"
Set-Content -Encoding utf8 -LiteralPath .local/parser-test.lean -Value $code
$compiler=Join-Path $env:ELAN_HOME 'toolchains\leanprover--lean4---v4.33.1\bin\lean.exe'
& $compiler .local/parser-test.lean 2>&1 | Tee-Object -FilePath .local/parser-test.log
exit $LASTEXITCODE
