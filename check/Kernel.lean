import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Replay
open Lean
set_option maxHeartbeats 0
run_cmd do
  let mods : List Name := [`Base, `Phase, `Gaussian, `Lower, `Heat, `Bands, `Mass, `Envelope, `Tails, `Upper, `Coercive, `Cells, `Passage, `FiniteTrace, `Sampling, `KernelTrace, `PlaneWave, `Trial, `Variational, `Difference, `Lens, `Domain, `Projection, `Overlap, `Regularize, `FourierLaw, `Weights, `Moments, `OpenSet, `Arbitrary, `Rescale, `Target, `MinMax, `Weak, `Counting, `TraceBound, `TraceComparison, `Threshold, `Smooth, `Steps, `HeatKernel, `HeatLimits, `Energies, `Spline, `Edges, `LocalEnergy, `Fourth, `GaussSquare, `HeatRegularity, `ResidualLimit, `MeanLimit, `HeatBound, `Midpoint, `ScaledLens, `RadialBall, `Shell, `Annulus, `Axis, `Enclosure, `LensTail, `Alternating, `BallMoments, `FiniteCover, `Truncated, `TaylorSums, `CellFloor, `LensReduction, `PolarSlice, `PolarLens, `CapSection, `ArcDisk, `ArcBoundary, `ArcFlux, `SineCaps, `ArcChange, `ArcVolume, `CapRecurrence, `PositiveSum, `ScalarChecks, `PackCode, `CapPolynomial, `CapAffine, `FiniteMajorants, `FiniteAnalytic, `Projective, `SignTest, `Radix, `Constants, `MomentsF, `Positive, `ProjectiveSound, `Dim02, `Planar, `RadialFlux, `RadialMajorant, `HighMass, `WallisBound, `BallRatio, `HighLogs, `LogBudget, `Density, `HighSection, `SectionChange, `HighPolar, `Quadrant, `GaussMoments, `QuarticMoment, `HighIntegral, `BandReduction, `GaussTail, `Separated, `Monomial, `MomentShift, `ScalarBands, `RadialForm, `PositiveGaussian, `HalfGaussian, `Remainder, `Schwarz, `LimitKernel, `Action, `WindowDual, `HalfLineDual, `DualWitness, `TraceEnergy, `TraceCeiling, `MovingSignal, `SignalAverage, `ClipSeparation, `WeightedAverage, `ShiftWindow, `WindowBound, `CovIdentity, `CovEnergy, `CovStability, `StripeSeries, `ModelCalculus, `GaussianPair, `Taper, `BaseHeat, `Stripes, `UniformModel, `ModelTransfer, `Dim03, `Three, `TranslatedTail, `TailFraction, `GlobalEnvelope, `RationalSeed, `SmoothChoice, `FactorCut, `PolarFour, `FromBlend, `RationalBands, `SquareWitness, `GlobalRows, `PackTest, `PackSound, `PackedProof, `Batch0, `Row10, `Row11, `Row12, `Row13, `Row14, `Row20, `Row21, `Row22, `Row23, `Row24, `Row31, `Row32, `Row33, `Row34, `Batch3, `HighClosed, `FinitePolynomial, `SquareTest, `Widen, `SquareSound, `Dim04, `Dim05, `Dim06, `Dim07, `Dim08, `Dim09, `Dim10, `Dim11, `Dim12, `Dim13, `Dim14, `Dim15, `Dim16, `Dim17, `Dim18, `Dim19, `Dim20, `Dim21, `Dim22, `Dim23, `Dim24, `Dim25, `Dim26, `Dim27, `Dim28, `Dim29, `Dim30, `Dim31, `Dim32, `Dim33, `Dim34, `Dim35, `Dim36, `Dim37, `Dim38, `Dim39, `Dim40, `Dim41, `LowerClosed, `NoiseWindow, `NoiseOverlap, `NoiseAverage, `BlurForm, `DensityTransfer, `AngularGamma, `RadialLimit, `RadialNorm, `SphereRows, `SphereSchur, `SphereCone, `SpherePolar, `SphereGamma, `AngularRow, `ShellKernel, `AngularLoss, `GaussianPositive, `ShellCoercive, `ShellSplit, `ShellProjection, `ProjectedLimit, `RadialMass, `HalfLineProjection, `GaussTilt, `BallPolar, `DepthJac, `BallSchur, `Freeze, `RawEnergy, `BallDepth, `DepthPair, `LiftDensity, `ShellProduct, `ModeTransfer, `FreezeEnergy, `RadialClosed, `LabelChoice, `RoundLabels, `PairCounts, `AllOffsets, `Discrepancy, `TileOverlap, `TileShift, `TileMean, `LocalLaw, `Realization, `CubeTiling, `BoxLimits, `BoxGeometry, `PieceCover, `StripeStage, `StripeAssembly, `Subcubes, `FieldKernel, `FieldSamples, `FieldTransfer, `FiniteBits, `StripeSlope, `PhaseSample, `ArcEnergy, `ArcIndicator, `PhaseFourier, `FieldClosed, `WeakCut, `L2Patch, `CompactUnion, `ConvexTransfer, `HalfChord, `Sweep, `PairFatou, `ChordLimit, `Blur, `Interior, `ChordInterior, `Poincare, `ConvexMesh, `CellSpan, `FiniteApprox, `RellichClosed, `ScaledDual, `ScoreBound, `ModeFactor, `Factors, `KernelTaylor, `ActionError, `MomentTarget, `DigitIntegral, `PackedIntegral, `TrialCode, `TrialNorm, `ActionCode, `ScoreCode, `ScoreSound, `LossSound, `WindowAdd, `MomentBridge, `ConvolutionCode, `RawMoments, `PolynomialRow, `PolynomialAction, `ActionFull, `KernelBatch0, `KernelBatch1, `KernelBatch2, `ConvolutionCheck, `DualClosed, `TraceClosed, `Audit]
  let mut env ← getEnv
  let mut safe := 0
  for m in mods do
    let mut cs : Std.HashMap Name ConstantInfo := {}
    let (data, _) ← readModuleData (← findOLean m)
    for ci in data.constants do
      if !ci.isUnsafe && !ci.isPartial then
        if let some prior := env.toKernelEnv.find? ci.name then
          let .thmInfo a := prior | throwError m!"Not a theorem {ci.name}"
          let .thmInfo b := ci | throwError m!"Not a theorem {ci.name}"
          unless (ci.name.getString! == "eq_1" || ci.name.getString! == "eq_2") && a == b do
            throwError m!"Conflicting declarations for {ci.name} in {m}"
          logInfo m!"Identical equation theorem in {m}: {ci.name}"
          continue
        safe := safe + 1
      cs := cs.insert ci.name ci
    let checked ← Environment.replay cs env
    for (name, ci) in cs.toList do
      if !ci.isUnsafe && !ci.isPartial && (checked.toKernelEnv.find? name).isNone then
        throwError m!"Missing declaration {name}"
    -- Preserve the entire checked kernel environment. Separate elaborator name
    -- indices keep identically named private match lemmas local to each module.
    env := Environment.ofKernelEnv checked.toKernelEnv
  logInfo m!"Kernel replay passed for {safe} safe nonpartial declarations in {mods.length} modules."
