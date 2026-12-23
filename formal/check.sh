#!/usr/bin/env bash
# Run in an environment in which Lean can import Mathlib.
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:${LEAN_PATH:-}"
lean --version
python3 - "$build" <<'PYTHON'
import re, sys, subprocess, tomllib
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

build = Path(sys.argv[1])
modules = tomllib.loads(Path('lakefile.toml').read_text())['lean_lib'][0]['roots']
assert set(modules) == {f.stem for f in Path('.').glob('*.lean')}
expected = set()
for m in modules:
    src = Path(m + '.lean').read_text()
    if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', src):
        raise SystemExit('Check source in ' + m)
    names = re.findall(r'^theorem\s+(\S+)\s', src, re.M)
    if names:
        ns, = set(re.findall(r'^namespace (\S+)', src, re.M))
        expected.update(ns + '.' + n for n in names)
    (build / (m + '.lean')).write_text(src)
with (build / 'Audit.lean').open('a') as f:
    for name in sorted(expected):
        print('#print axioms', name, file=f)

def compile_module(m):
    result = subprocess.run(['lean', '-j1' if m.startswith(('Batch','Row','Dim')) else '-j2', '-s65536', '-DwarningAsError=true',
        '-o', m + '.olean', m + '.lean'], cwd=build, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        raise SystemExit(result.stdout or f'{m} failed with status {result.returncode}')
    print(m, 'OK', flush=True)
    return result.stdout

def chain(group):
    for m in group.split():
        compile_module(m)

compile_module('Base')
groups = ['FiniteTrace Sampling KernelTrace PlaneWave Trial Variational Difference Lens',
          'Phase Gaussian Lower Heat Mass Bands Cells',
          'Envelope Tails Upper Coercive Passage']
extra = ['Projection Weights Arbitrary', 'Overlap Moments', 'Regularize']
heat = ['Smooth Steps HeatKernel HeatLimits Energies', 'Spline Edges LocalEnergy',
        'Fourth GaussSquare HeatRegularity']
lens = 'Midpoint ScaledLens RadialBall Shell Annulus Axis Enclosure LensTail Alternating BallMoments FiniteCover Truncated TaylorSums CellFloor LensReduction PolarSlice PolarLens CapSection'
caps = 'ArcDisk ArcBoundary ArcFlux SineCaps ArcChange ArcVolume CapRecurrence PositiveSum ScalarChecks'
polynomial = 'PackCode CapPolynomial CapAffine FiniteMajorants FiniteAnalytic Projective SignTest Radix Constants MomentsF Positive ProjectiveSound Dim02 Planar'
high = 'RadialFlux RadialMajorant HighMass WallisBound BallRatio HighLogs LogBudget Density HighSection SectionChange HighPolar Quadrant GaussMoments QuarticMoment HighIntegral BandReduction GaussTail Separated Monomial MomentShift ScalarBands'
dual = 'RadialForm PositiveGaussian HalfGaussian Remainder Schwarz LimitKernel Action WindowDual HalfLineDual DualWitness TraceEnergy TraceCeiling'
moving = 'MovingSignal SignalAverage ClipSeparation WeightedAverage ShiftWindow WindowBound CovIdentity CovEnergy CovStability StripeSeries ModelCalculus GaussianPair Taper BaseHeat Stripes UniformModel ModelTransfer'
gaussian = 'TranslatedTail TailFraction GlobalEnvelope RationalSeed SmoothChoice FactorCut PolarFour FromBlend RationalBands SquareWitness GlobalRows'
packed = "PackTest PackSound PackedProof Batch0 Row10 Row11 Row12 Row13 Row14 Row20 Row21 Row22 Row23 Row24 Row31 Row32 Row33 Row34 Batch3 HighClosed FinitePolynomial SquareTest Widen SquareSound Dim04 Dim05 Dim06 Dim07 Dim08 Dim09 Dim10 Dim11 Dim12 Dim13 Dim14 Dim15 Dim16 Dim17 Dim18 Dim19 Dim20 Dim21 Dim22 Dim23 Dim24 Dim25 Dim26 Dim27 Dim28 Dim29 Dim30 Dim31 Dim32 Dim33 Dim34 Dim35 Dim36 Dim37 Dim38 Dim39 Dim40 Dim41 LowerClosed NoiseWindow NoiseOverlap NoiseAverage BlurForm DensityTransfer AngularGamma RadialLimit RadialNorm SphereRows SphereSchur SphereCone SpherePolar SphereGamma AngularRow ShellKernel AngularLoss GaussianPositive ShellCoercive ShellSplit ShellProjection ProjectedLimit RadialMass HalfLineProjection GaussTilt BallPolar DepthJac BallSchur Freeze RawEnergy BallDepth DepthPair LiftDensity ShellProduct ModeTransfer FreezeEnergy RadialClosed LabelChoice RoundLabels PairCounts AllOffsets Discrepancy TileOverlap TileShift TileMean LocalLaw Realization CubeTiling BoxLimits BoxGeometry PieceCover StripeStage StripeAssembly Subcubes FieldKernel FieldSamples FieldTransfer FiniteBits StripeSlope PhaseSample ArcEnergy ArcIndicator PhaseFourier FieldClosed WeakCut L2Patch CompactUnion ConvexTransfer HalfChord Sweep PairFatou ChordLimit Blur Interior ChordInterior Poincare ConvexMesh CellSpan FiniteApprox RellichClosed ScaledDual ScoreBound ModeFactor Factors KernelTaylor ActionError MomentTarget DigitIntegral PackedIntegral TrialCode TrialNorm ActionCode ScoreCode ScoreSound LossSound WindowAdd MomentBridge ConvolutionCode RawMoments PolynomialRow PolynomialAction ActionFull KernelBatch0 KernelBatch1 KernelBatch2 ConvolutionCheck DualClosed TraceClosed"
assert sorted(' '.join(groups + extra + heat + [lens, caps, polynomial, high, dual, moving, 'Dim03 Three', gaussian, packed]).split() +
              ['Base', 'Domain', 'FourierLaw', 'OpenSet', 'Rescale', 'Target',
               'MinMax', 'Weak', 'Counting', 'TraceBound', 'TraceComparison', 'Threshold',
               'ResidualLimit', 'MeanLimit', 'HeatBound', 'Audit']) == sorted(modules)
with ThreadPoolExecutor(3) as pool:
    list(pool.map(chain, groups))
compile_module('Domain')
with ThreadPoolExecutor(3) as pool:
    list(pool.map(chain, extra))
chain('FourierLaw OpenSet Rescale Target')
with ThreadPoolExecutor(3) as pool:
    list(pool.map(chain, ['MinMax', 'Weak', 'TraceBound']))
compile_module('Counting')
with ThreadPoolExecutor(2) as pool:
    list(pool.map(chain, ['TraceComparison','Threshold']))
chain(heat[0])
with ThreadPoolExecutor(2) as pool:
    list(pool.map(chain, heat[1:]))
with ThreadPoolExecutor(2) as pool:
    list(pool.map(chain, ['ResidualLimit', 'MeanLimit']))
compile_module('HeatBound')
chain(lens)
chain(caps)
chain(polynomial)
chain(high)
chain(dual)
chain(moving)
chain('Dim03 Three')
chain(gaussian)
chain(packed)
out = compile_module('Audit')
print(out, end='')
checked=set()
for name,lst in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",out):
    if not set(lst.split(', '))<={'propext','Classical.choice','Quot.sound'}:
        raise SystemExit('Unexpected dependencies for '+name)
    checked.add(name)
checked.update(re.findall(r"'([^']+)' does not depend on any axioms",out))
if expected!=checked or len(checked)==0:raise SystemExit('Incomplete audit '+repr(expected^checked))
print('PASS. All',len(checked),'named theorems audited. Run check/Release.lean for the two exact target types.')
PYTHON
