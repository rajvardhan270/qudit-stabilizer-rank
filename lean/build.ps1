$ErrorActionPreference = "Stop"
$leanRoot = Split-Path -Parent $MyInvocation.MyCommand.Path
$repoRoot = Split-Path -Parent (Split-Path -Parent $leanRoot)
$pkgBase = Join-Path $repoRoot "graph-spectrum\lean\.lake\packages"
$buildLib = Join-Path $leanRoot ".lake\build\lib\lean"
New-Item -ItemType Directory -Force (Join-Path $buildLib "QuditStabilizerRank") | Out-Null

$depPaths = Get-ChildItem $pkgBase -Directory | ForEach-Object { Join-Path $_.FullName ".lake\build\lib\lean" } | Where-Object { Test-Path $_ }
$env:LEAN_PATH = (@($buildLib) + $depPaths) -join ";"
$leanExe = Join-Path $env:USERPROFILE ".elan\bin\lean.exe"

Write-Output "[1/7] Compiling QuditStabilizerRank/SymplecticCore.lean..."
& $leanExe --root="$leanRoot" (Join-Path $leanRoot "QuditStabilizerRank\SymplecticCore.lean") -o (Join-Path $buildLib "QuditStabilizerRank\SymplecticCore.olean")
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Output "[2/7] Compiling QuditStabilizerRank/FermatTorricelli.lean..."
& $leanExe --root="$leanRoot" (Join-Path $leanRoot "QuditStabilizerRank\FermatTorricelli.lean") -o (Join-Path $buildLib "QuditStabilizerRank\FermatTorricelli.olean")
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Output "[3/7] Compiling QuditStabilizerRank/TripartiteBFG.lean..."
& $leanExe --root="$leanRoot" (Join-Path $leanRoot "QuditStabilizerRank\TripartiteBFG.lean") -o (Join-Path $buildLib "QuditStabilizerRank\TripartiteBFG.olean")
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Output "[4/7] Compiling QuditStabilizerRank/SmallWitnesses.lean..."
& $leanExe --root="$leanRoot" (Join-Path $leanRoot "QuditStabilizerRank\SmallWitnesses.lean") -o (Join-Path $buildLib "QuditStabilizerRank\SmallWitnesses.olean")
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Output "[5/7] Compiling QuditStabilizerRank/StabilizerProjection.lean..."
& $leanExe --root="$leanRoot" (Join-Path $leanRoot "QuditStabilizerRank\StabilizerProjection.lean") -o (Join-Path $buildLib "QuditStabilizerRank\StabilizerProjection.olean")
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Output "[6/7] Compiling QuditStabilizerRank/EuclideanStarBridge.lean..."
& $leanExe --root="$leanRoot" (Join-Path $leanRoot "QuditStabilizerRank\EuclideanStarBridge.lean") -o (Join-Path $buildLib "QuditStabilizerRank\EuclideanStarBridge.olean")
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Host "[7/7] Checking QuditStabilizerRank.lean & printing axioms..."
& $leanExe --root="$leanRoot" (Join-Path $leanRoot "QuditStabilizerRank.lean") -o (Join-Path $buildLib "QuditStabilizerRank.olean")
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
Write-Output "BUILD_SUCCESS"
