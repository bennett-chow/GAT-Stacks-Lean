import Continuation.DiracResidualHeat.GraphBound
import Continuation.DiracDuhamelEndpoints.All
import Continuation.DiracChiralForcing.GaussianTimeFamily
import Continuation.DiracNativeApproximation.NativePairing
import Continuation.DiracEndpointKernel.All
import Continuation.DiracParametrixOperator.All
import Continuation.DiracDiagonalParametrix.All
import Continuation.DiracTraceContinuity.All
import Continuation.DiracIndexCoefficient.All
import Continuation.DiracSupertraceAlgebra.All
import Continuation.DiracCurvatureWedge.All
import Continuation.DiracCurvatureWedge.NativeTrace
import Continuation.DiracTangentTrace.All
import Continuation.DiracTangentTrace.NativePair
import Continuation.DiracCurvatureFrame.All
import Continuation.DiracCurvatureFrame.NativeFrame
import Continuation.DiracCurvatureSquare.All
import Continuation.DiracCurvatureSquare.NativeTrace
import Continuation.DiracSecondCoefficient.All
import Continuation.DiracSecondCoefficient.NativeSource
import Continuation.DiracFirstCurvatureJet.All
import Continuation.DiracFirstCurvatureJet.NativeCurvature
import Continuation.DiracEulerJet.All
import Continuation.DiracEulerJet.NativeRecurrence
import Continuation.DiracEulerJet.RecurrenceJet
import Continuation.DiracFirstCoefficient.All
import Continuation.DiracComplexGauge.All
import Continuation.DiracGaugeTrace.All
import Continuation.DiracQuadraticJet.All
import Continuation.DiracFixedFrame.All
import Continuation.DiracOffcenterSource.All
import Continuation.DiracLeadingGauge.All
import Continuation.DiracResidualTransport.All
import Continuation.DiracResidualContinuity.All

/-! The same original B/F/J/R/P/D family retains every previous field and gains
the original B2 graded trace in every original metric frame and in principal
tangent-curvature components, product traces and the genuine original curvature trace wedge. -/

noncomputable section

open Bundle Filter Set MeasureTheory IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open Smoothability.PositiveCliffordQuaternionic
open scoped Manifold ContDiff Topology Matrix NNReal

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [Nonempty M]
  {s : TangentSpinLift I M}

private abbrev consumerSpinorNorm (x : M) :
    NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
attribute [local instance] consumerSpinorNorm
private abbrev consumerSpinorRealSpace (x : M) :
    NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
attribute [local instance] consumerSpinorRealSpace
private local instance consumerSpinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance consumerSpinorTower (x : M) :
    IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) := inferInstanceAs (IsScalarTower ℝ ℂ S)
private local instance consumerSpinorFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)
private local instance consumerSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance consumerSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance consumerSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private local instance spinorChartMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
private local instance smoothConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
  s.spinConnection_contMDiff
private local instance smoothTangentConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.tangentMetricConnection ∞ :=
  s.tangentMetricConnection_contMDiff

private local instance residualH3Borel : MeasurableSpace M := borel M
private local instance residualH3BorelSpace : BorelSpace M := ⟨rfl⟩
attribute [local instance] energyResolventCompatibility_positive_norm
  energyResolventCompatibility_positive_inner energyResolventCompatibility_positive_real
  energyResolventCompatibility_negative_norm energyResolventCompatibility_negative_inner
  energyResolventCompatibility_negative_real
attribute [local instance] H1Compatibility_local_1 H1Compatibility_local_2
  H1Compatibility_local_3 H1Compatibility_local_4 H1Compatibility_local_5
  H1Compatibility_local_6 H1Compatibility_local_7 H1Compatibility_local_8
  H1Compatibility_local_9 H1Compatibility_local_10 H1Compatibility_local_11
  H1Compatibility_local_12 H1Compatibility_local_13 H1Compatibility_local_14
  H1Compatibility_local_15
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete
variable {J : Type*} [Fintype J]
  (ζ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ζ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ζ j) ⊆ s.smoothFrameLiftCover.cover (b j))
local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "W₊" => HermitianSectionH3.H3 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ζ a b ha hb
local notation "W₋" => HermitianSectionH3.H3 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ζ a b ha hb
local notation "e₊" => Spin4.positiveSmoothEmbedding Cₛ s.metric
local notation "e₋" => Spin4.negativeSmoothEmbedding Cₛ s.metric
local notation "j₊" => HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ζ a b ha hb
local notation "j₋" => HermitianSectionH3.inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ζ a b ha hb
private local instance consumerSpinorComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle


private local instance nativePositiveH3NormedAddCommGroup : NormedAddCommGroup W₊ :=
  inferInstance
private local instance nativePositiveH3SeminormedAddCommGroup : SeminormedAddCommGroup W₊ :=
  (nativePositiveH3NormedAddCommGroup ζ a b ha hb).toSeminormedAddCommGroup
private local instance nativePositiveH3BoundedSMul : IsBoundedSMul ℂ W₊ :=
  @NormedSpace.toIsBoundedSMul ℂ W₊ _
    (nativePositiveH3SeminormedAddCommGroup ζ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ζ a b ha hb)

private local instance nativeNegativeH3NormedAddCommGroup : NormedAddCommGroup W₋ :=
  inferInstance
private local instance nativeNegativeH3SeminormedAddCommGroup : SeminormedAddCommGroup W₋ :=
  (nativeNegativeH3NormedAddCommGroup ζ a b ha hb).toSeminormedAddCommGroup
private local instance nativeNegativeH3BoundedSMul : IsBoundedSMul ℂ W₋ :=
  @NormedSpace.toIsBoundedSMul ℂ W₋ _
    (nativeNegativeH3SeminormedAddCommGroup ζ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ζ a b ha hb)

local notation "Param" => Ioi (0 : ℝ) × TotalSpace S s.spinorCore.Fiber

private local instance positiveH3ComplexNormedSpace : NormedSpace ℂ W₊ :=
  HermitianSectionH3.originalNormedSpace (F := Spin4.positiveSpinors) (V := V₊)
    I s.metric ζ a b ha hb
private local instance positiveH3RealNormedSpace : NormedSpace ℝ W₊ :=
  NormedSpace.restrictScalars ℝ ℂ W₊

private local instance negativeH3ComplexNormedSpace : NormedSpace ℂ W₋ :=
  HermitianSectionH3.originalNormedSpace (F := Spin4.negativeSpinors) (V := V₋)
    I s.metric ζ a b ha hb
private local instance negativeH3RealNormedSpace : NormedSpace ℝ W₋ :=
  NormedSpace.restrictScalars ℝ ℂ W₋

private local instance positiveH3RealModule : Module ℝ W₊ :=
  (positiveH3RealNormedSpace ζ a b ha hb).toModule
private local instance positiveH3ComplexModule : Module ℂ W₊ :=
  (positiveH3ComplexNormedSpace ζ a b ha hb).toModule
private local instance positiveH3RealSMul : SMul ℝ W₊ :=
  (positiveH3RealModule ζ a b ha hb).toSMul
private local instance positiveH3ComplexSMul : SMul ℂ W₊ :=
  (positiveH3ComplexModule ζ a b ha hb).toSMul

private local instance negativeH3RealModule : Module ℝ W₋ :=
  (negativeH3RealNormedSpace ζ a b ha hb).toModule
private local instance negativeH3ComplexModule : Module ℂ W₋ :=
  (negativeH3ComplexNormedSpace ζ a b ha hb).toModule
private local instance negativeH3RealSMul : SMul ℝ W₋ :=
  (negativeH3RealModule ζ a b ha hb).toSMul
private local instance negativeH3ComplexSMul : SMul ℂ W₋ :=
  (negativeH3ComplexModule ζ a b ha hb).toSMul

private local instance positiveH3ComplexContinuousSMul : ContinuousSMul ℂ W₊ :=
  IsBoundedSMul.continuousSMul
private local instance positiveH3RealContinuousSMul : ContinuousSMul ℝ W₊ := by
  constructor
  change Continuous (fun z : ℝ × W₊ => (z.1 : ℂ) • z.2)
  exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

private local instance negativeH3ComplexContinuousSMul : ContinuousSMul ℂ W₋ :=
  IsBoundedSMul.continuousSMul
private local instance negativeH3RealContinuousSMul : ContinuousSMul ℝ W₋ := by
  constructor
  change Continuous (fun z : ℝ × W₋ => (z.1 : ℂ) • z.2)
  exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

private local instance positiveH3ENormedAddMonoid : ENormedAddMonoid W₊ :=
  @NormedAddGroup.toENormedAddMonoid W₊
    (nativePositiveH3NormedAddCommGroup ζ a b ha hb).toNormedAddGroup

private local instance negativeH3ENormedAddMonoid : ENormedAddMonoid W₋ :=
  @NormedAddGroup.toENormedAddMonoid W₋
    (nativeNegativeH3NormedAddCommGroup ζ a b ha hb).toNormedAddGroup

private def extendPositiveTime (g : Ioi (0 : ℝ) → s.SmoothSpinorL2) (t : ℝ) :
    s.SmoothSpinorL2 := if ht : 0 < t then g ⟨t, ht⟩ else 0

omit [I.Boundaryless] [T2Space M] [Nonempty M] [CompactSpace M] in
private theorem extendPositiveTime_apply (g : Ioi (0 : ℝ) → s.SmoothSpinorL2)
    (t : ℝ) (ht : 0 < t) : extendPositiveTime g t = g ⟨t, ht⟩ := dite_eq_left ht

omit [I.Boundaryless] [T2Space M] [Nonempty M] in
private theorem continuousOn_extendPositiveTime (g : Ioi (0 : ℝ) → s.SmoothSpinorL2)
    (hg : Continuous g) : ContinuousOn (extendPositiveTime g) (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (Ioi (0 : ℝ)).domRestrict (extendPositiveTime g) = g := by
    funext t
    exact extendPositiveTime_apply g t t.property
  rw [he]
  exact hg

private def positiveEndpointConstant : ℝ :=
  (exists_positiveDiracBackwardHeatH3_endpoint_integral_bound s ζ a b ha hb).choose

private def positiveEndpointBound (ψ Φ : ℝ → s.SmoothSpinorL2) (C T : ℝ) : Prop :=
  let U := positiveDiracBackwardHeatH3 s ζ a b ha hb T
    (fun t => positiveNativeSmoothL2ToChiralL2 s (ψ t))
  let D := fun t => positiveDiracEnergyResolventSqH3 s ζ a b ha hb
    (positiveDiracHeat s ζ a b ha hb (T - t).toNNReal
      (positiveNativeSmoothL2ToChiralL2 s (Φ t)))
  let vT := HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.positiveSpinors) (V := V₊)
    I s.metric ζ a b ha hb (positiveNativeSmoothL2Projection s (ψ T))
  ∃ v0 : W₊, Tendsto U (𝓝[>] 0) (𝓝 v0) ∧ Tendsto U (𝓝[<] T) (𝓝 vT) ∧
    IntervalIntegrable D volume 0 T ∧
    (∫ t in (0 : ℝ)..T, D t) = vT - v0 ∧ ‖vT - v0‖ ≤ C * T

omit [Nonempty M] in
private theorem positiveEndpointBound_of_data (T : ℝ) (hT : 0 < T) (A : ℝ) (hA : 0 ≤ A)
    (ψ ψ' r Φ : ℝ → s.SmoothSpinorL2)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt ψ (ψ' t) t) (hψT : ContinuousAt ψ T)
    (hr : ∀ t ∈ Ioo 0 T, ∀ y, s.toSpinorSection (r t) y = s.toSpinorSection (ψ' t) y -
      (rawBundleConnLap s.metric s.spinConnection (s.toSpinorSection (ψ t)) y -
        s.spinCurvatureEndomorphism y (s.toSpinorSection (ψ t) y)))
    (hg : ∀ t ∈ Ioo 0 T, ∀ y,
      let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
        s.spinCurvatureEndomorphism z (σ z)
      s.toSpinorSection (Φ t) y = s.toSpinorSection (r t) y -
        (2 : ℝ) • L (s.toSpinorSection (r t)) y + L (L (s.toSpinorSection (r t))) y)
    (hΦ : ContinuousOn Φ (Ioo 0 T))
    (hAΦ : ∀ t ∈ Ioo 0 T, ‖s.spinorL2Embedding (Φ t)‖ ≤ A) :
    positiveEndpointBound ζ a b ha hb ψ Φ (positiveEndpointConstant ζ a b ha hb * A) T := by
  simpa only [positiveEndpointBound, positiveEndpointConstant] using!
    (exists_positiveDiracBackwardHeatH3_endpoint_integral_bound s ζ a b ha hb).choose_spec.2
      T hT A hA ψ ψ' r Φ hd hψT hr hg hΦ hAΦ

private def negativeEndpointConstant : ℝ :=
  (exists_negativeDiracBackwardHeatH3_endpoint_integral_bound s ζ a b ha hb).choose

private def negativeEndpointBound (ψ Φ : ℝ → s.SmoothSpinorL2) (C T : ℝ) : Prop :=
  let U := negativeDiracBackwardHeatH3 s ζ a b ha hb T
    (fun t => negativeNativeSmoothL2ToChiralL2 s (ψ t))
  let D := fun t => negativeDiracEnergyResolventSqH3 s ζ a b ha hb
    (negativeDiracHeat s ζ a b ha hb (T - t).toNNReal
      (negativeNativeSmoothL2ToChiralL2 s (Φ t)))
  let vT := HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.negativeSpinors) (V := V₋)
    I s.metric ζ a b ha hb (negativeNativeSmoothL2Projection s (ψ T))
  ∃ v0 : W₋, Tendsto U (𝓝[>] 0) (𝓝 v0) ∧ Tendsto U (𝓝[<] T) (𝓝 vT) ∧
    IntervalIntegrable D volume 0 T ∧
    (∫ t in (0 : ℝ)..T, D t) = vT - v0 ∧ ‖vT - v0‖ ≤ C * T

omit [Nonempty M] in
private theorem negativeEndpointBound_of_data (T : ℝ) (hT : 0 < T) (A : ℝ) (hA : 0 ≤ A)
    (ψ ψ' r Φ : ℝ → s.SmoothSpinorL2)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt ψ (ψ' t) t) (hψT : ContinuousAt ψ T)
    (hr : ∀ t ∈ Ioo 0 T, ∀ y, s.toSpinorSection (r t) y = s.toSpinorSection (ψ' t) y -
      (rawBundleConnLap s.metric s.spinConnection (s.toSpinorSection (ψ t)) y -
        s.spinCurvatureEndomorphism y (s.toSpinorSection (ψ t) y)))
    (hg : ∀ t ∈ Ioo 0 T, ∀ y,
      let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
        s.spinCurvatureEndomorphism z (σ z)
      s.toSpinorSection (Φ t) y = s.toSpinorSection (r t) y -
        (2 : ℝ) • L (s.toSpinorSection (r t)) y + L (L (s.toSpinorSection (r t))) y)
    (hΦ : ContinuousOn Φ (Ioo 0 T))
    (hAΦ : ∀ t ∈ Ioo 0 T, ‖s.spinorL2Embedding (Φ t)‖ ≤ A) :
    negativeEndpointBound ζ a b ha hb ψ Φ (negativeEndpointConstant ζ a b ha hb * A) T := by
  simpa only [negativeEndpointBound, negativeEndpointConstant] using!
    (exists_negativeDiracBackwardHeatH3_endpoint_integral_bound s ζ a b ha hb).choose_spec.2
      T hT A hA ψ ψ' r Φ hd hψT hr hg hΦ hAΦ

private def originalEndpointBounds (f Φ : ℝ → s.SmoothSpinorL2) (Cp Cn T : ℝ) : Prop :=
  positiveEndpointBound ζ a b ha hb f Φ Cp T ∧ negativeEndpointBound ζ a b ha hb f Φ Cn T

omit [Nonempty M] in
private theorem originalEndpointBounds_of_data (T : ℝ) (hT : 0 < T) (A : ℝ) (hA : 0 ≤ A)
    (ψ ψ' r Φ : ℝ → s.SmoothSpinorL2)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt ψ (ψ' t) t) (hψT : ContinuousAt ψ T)
    (hr : ∀ t ∈ Ioo 0 T, ∀ y, s.toSpinorSection (r t) y = s.toSpinorSection (ψ' t) y -
      (rawBundleConnLap s.metric s.spinConnection (s.toSpinorSection (ψ t)) y -
        s.spinCurvatureEndomorphism y (s.toSpinorSection (ψ t) y)))
    (hg : ∀ t ∈ Ioo 0 T, ∀ y,
      let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
        s.spinCurvatureEndomorphism z (σ z)
      s.toSpinorSection (Φ t) y = s.toSpinorSection (r t) y -
        (2 : ℝ) • L (s.toSpinorSection (r t)) y + L (L (s.toSpinorSection (r t))) y)
    (hΦ : ContinuousOn Φ (Ioo 0 T))
    (hAΦ : ∀ t ∈ Ioo 0 T, ‖s.spinorL2Embedding (Φ t)‖ ≤ A) :
    originalEndpointBounds ζ a b ha hb ψ Φ
      (positiveEndpointConstant ζ a b ha hb * A) (negativeEndpointConstant ζ a b ha hb * A) T :=
  ⟨positiveEndpointBound_of_data ζ a b ha hb T hT A hA ψ ψ' r Φ hd hψT hr hg hΦ hAΦ,
    negativeEndpointBound_of_data ζ a b ha hb T hT A hA ψ ψ' r Φ hd hψT hr hg hΦ hAΦ⟩

omit [I.Boundaryless] [CompactSpace M] [Nonempty M] in
private theorem extended_forcing_of_values (Q : ℝ → ∀ y, s.spinorCore.Fiber y)
    (u u' : s.SmoothSpinorL2) (r : Ioi (0 : ℝ) → s.SmoothSpinorL2)
    (t : ℝ) (ht : 0 < t) (hu : ∀ y, s.toSpinorSection u y = Q t y)
    (hu' : ∀ y, s.toSpinorSection u' y = deriv (fun v => Q v y) t)
    (hr : ∀ y, s.toSpinorSection (r ⟨t, ht⟩) y = deriv (fun v => Q v y) t -
      (rawBundleConnLap s.metric s.spinConnection (Q t) y -
        s.spinCurvatureEndomorphism y (Q t y))) (y : M) :
    s.toSpinorSection (extendPositiveTime r t) y = s.toSpinorSection u' y -
      (rawBundleConnLap s.metric s.spinConnection (s.toSpinorSection u) y -
        s.spinCurvatureEndomorphism y (s.toSpinorSection u y)) := by
  have he : (s.toSpinorSection u : ∀ y, s.spinorCore.Fiber y) = Q t := funext hu
  rw [extendPositiveTime_apply _ t ht, he, hu' y]
  exact hr y

omit [I.Boundaryless] [CompactSpace M] [Nonempty M] in
private theorem extended_graph (r Φ : Ioi (0 : ℝ) → s.SmoothSpinorL2)
    (hg : ∀ u, ∀ y,
      let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
        s.spinCurvatureEndomorphism z (σ z)
      s.toSpinorSection (Φ u) y = s.toSpinorSection (r u) y -
        (2 : ℝ) • L (s.toSpinorSection (r u)) y + L (L (s.toSpinorSection (r u))) y)
    (t : ℝ) (ht : 0 < t) (y : M) :
    let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
      s.spinCurvatureEndomorphism z (σ z)
    s.toSpinorSection (extendPositiveTime Φ t) y =
      s.toSpinorSection (extendPositiveTime r t) y -
      (2 : ℝ) • L (s.toSpinorSection (extendPositiveTime r t)) y +
        L (L (s.toSpinorSection (extendPositiveTime r t))) y := by
  simpa only [extendPositiveTime_apply r t ht, extendPositiveTime_apply Φ t ht] using hg ⟨t, ht⟩ y

omit [Nonempty M] in
private theorem endpointBounds_from_values (Q : ℝ → ∀ y, s.spinorCore.Fiber y)
    (f f' : ℝ → s.SmoothSpinorL2) (r Φ : Ioi (0 : ℝ) → s.SmoothSpinorL2)
    (G : ℝ) (hG : 0 ≤ G)
    (hf : ∀ t, 0 < t →
      (∀ y, s.toSpinorSection (f t) y = Q t y) ∧
      (∀ y, s.toSpinorSection (f' t) y = deriv (fun u => Q u y) t) ∧
      HasDerivAt f (f' t) t)
    (hr : ∀ t (ht : 0 < t), ∀ y, s.toSpinorSection (r ⟨t, ht⟩) y =
      deriv (fun u => Q u y) t -
        (rawBundleConnLap s.metric s.spinConnection (Q t) y -
          s.spinCurvatureEndomorphism y (Q t y)))
    (hg : ∀ u, ∀ y,
      let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
        s.spinCurvatureEndomorphism z (σ z)
      s.toSpinorSection (Φ u) y = s.toSpinorSection (r u) y -
        (2 : ℝ) • L (s.toSpinorSection (r u)) y + L (L (s.toSpinorSection (r u))) y)
    (hc : Continuous Φ)
    (hn : ∀ u : Ioi (0 : ℝ), (u : ℝ) ≤ 1 → ‖s.spinorL2Embedding (Φ u)‖ ≤ G) :
    ∀ T, 0 < T → T ≤ 1 →
      originalEndpointBounds ζ a b ha hb f (extendPositiveTime Φ)
        (positiveEndpointConstant ζ a b ha hb * G)
        (negativeEndpointConstant ζ a b ha hb * G) T := by
  intro T hT hT1
  let rt : ℝ → s.SmoothSpinorL2 := extendPositiveTime (s := s) r
  let Φt : ℝ → s.SmoothSpinorL2 := extendPositiveTime (s := s) Φ
  have hrtime (t : ℝ) (ht : t ∈ Ioo 0 T) (y : M) :
      s.toSpinorSection (rt t) y = s.toSpinorSection (f' t) y -
        (rawBundleConnLap s.metric s.spinConnection (s.toSpinorSection (f t)) y -
          s.spinCurvatureEndomorphism y (s.toSpinorSection (f t) y)) :=
    extended_forcing_of_values (s := s) Q (f t) (f' t) r t ht.1
      (hf t ht.1).1 (hf t ht.1).2.1 (hr t ht.1) y
  have hgraph (t : ℝ) (ht : t ∈ Ioo 0 T) (y : M) :
      let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
        s.spinCurvatureEndomorphism z (σ z)
      s.toSpinorSection (Φt t) y = s.toSpinorSection (rt t) y -
        (2 : ℝ) • L (s.toSpinorSection (rt t)) y + L (L (s.toSpinorSection (rt t))) y := by
    simpa only [rt, Φt] using! extended_graph (s := s) r Φ hg t ht.1 y
  have hcont : ContinuousOn Φt (Ioo 0 T) :=
    (continuousOn_extendPositiveTime _ hc).mono Ioo_subset_Ioi_self
  have hnorm (t : ℝ) (ht : t ∈ Ioo 0 T) : ‖s.spinorL2Embedding (Φt t)‖ ≤ G := by
    change ‖s.spinorL2Embedding (extendPositiveTime Φ t)‖ ≤ G
    rw [extendPositiveTime_apply _ t ht.1]
    exact hn ⟨t, ht.1⟩ (ht.2.le.trans hT1)
  exact originalEndpointBounds_of_data (s := s) ζ a b ha hb T hT G hG f f' rt Φt
    (fun t ht => (hf t ht.1).2.2) (hf T hT).2.2.continuousAt hrtime hgraph hcont hnorm


private def positiveRemainderConstant : ℝ :=
  (exists_positiveDiracEndpoint_remainder_bound s ζ a b ha hb).choose
private def negativeRemainderConstant : ℝ :=
  (exists_negativeDiracEndpoint_remainder_bound s ζ a b ha hb).choose

private def originalKernelEndpointValues (f : ℝ → s.SmoothSpinorL2)
    (p : TotalSpace S s.spinorCore.Fiber) (T : ℝ) : Prop :=
  (∀ w : W₊, Tendsto (positiveDiracBackwardHeatH3 s ζ a b ha hb T
      (fun t => positiveNativeSmoothL2ToChiralL2 s (f t))) (𝓝[>] 0) (𝓝 w) →
    ∀ y, positiveNativeH3Evaluation s ζ a b ha hb y w =
      positiveDiracHeatKernel s ζ a b ha hb T y p.proj
        (positiveNativeSpinorProjection s p.proj p.2)) ∧
  (∀ w : W₋, Tendsto (negativeDiracBackwardHeatH3 s ζ a b ha hb T
      (fun t => negativeNativeSmoothL2ToChiralL2 s (f t))) (𝓝[>] 0) (𝓝 w) →
    ∀ y, negativeNativeH3Evaluation s ζ a b ha hb y w =
      negativeDiracHeatKernel s ζ a b ha hb T y p.proj
        (negativeNativeSpinorProjection s p.proj p.2))

private def originalKernelRemainder (f : ℝ → s.SmoothSpinorL2)
    (p : TotalSpace S s.spinorCore.Fiber) (Cp Cn T : ℝ) : Prop :=
  ∀ y,
    ‖positiveNativeSpinorProjection s y (s.toSpinorSection (f T) y) -
      positiveDiracHeatKernel s ζ a b ha hb T y p.proj
        (positiveNativeSpinorProjection s p.proj p.2)‖ ≤
      positiveRemainderConstant ζ a b ha hb * Cp * T ∧
    ‖negativeNativeSpinorProjection s y (s.toSpinorSection (f T) y) -
      negativeDiracHeatKernel s ζ a b ha hb T y p.proj
        (negativeNativeSpinorProjection s p.proj p.2)‖ ≤
      negativeRemainderConstant ζ a b ha hb * Cn * T

omit [Nonempty M] in
private theorem kernelBounds_from_endpoints (f Φ : ℝ → s.SmoothSpinorL2)
    (p : TotalSpace S s.spinorCore.Fiber) {T : ℝ} (hT : 0 < T) (Cp Cn : ℝ)
    (hpair : ∀ σ : ∀ y, s.spinorCore.Fiber y,
      Continuous (fun y => TotalSpace.mk' S y (σ y)) →
      Tendsto (fun t : ℝ => ∫ y, s.spinorHermitianFiber y (σ y)
        (s.toSpinorSection (f t) y) ∂s.metricVolume)
        (𝓝[>] 0) (𝓝 (s.spinorHermitianFiber p.proj (σ p.proj) p.2)))
    (hbnds : originalEndpointBounds ζ a b ha hb f Φ Cp Cn T) :
    originalKernelEndpointValues ζ a b ha hb f p T ∧
      originalKernelRemainder ζ a b ha hb f p Cp Cn T := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro w hw y
    exact positiveDiracBackwardHeatH3_lower_evaluation s ζ a b ha hb
      f p.proj p.2 hpair hT w hw y
  · intro w hw y
    exact negativeDiracBackwardHeatH3_lower_evaluation s ζ a b ha hb
      f p.proj p.2 hpair hT w hw y
  · have hp := hbnds.1
    have hn' := hbnds.2
    obtain ⟨wp, hwp⟩ := hp
    obtain ⟨wn, hwn⟩ := hn'
    intro y
    have hpval := (exists_positiveDiracEndpoint_remainder_bound s ζ a b ha hb).choose_spec.2
      T hT p.proj (positiveNativeSpinorProjection s p.proj p.2) wp
      (positiveDiracBackwardHeatH3_lower_repr s ζ a b ha hb f p.proj p.2 hpair hT wp hwp.1)
      (f T) (Cp * T) hwp.2.2.2.2 y
    have hnval := (exists_negativeDiracEndpoint_remainder_bound s ζ a b ha hb).choose_spec.2
      T hT p.proj (negativeNativeSpinorProjection s p.proj p.2) wn
      (negativeDiracBackwardHeatH3_lower_repr s ζ a b ha hb f p.proj p.2 hpair hT wn hwn.1)
      (f T) (Cn * T) hwn.2.2.2.2 y
    constructor
    · simpa only [positiveRemainderConstant, mul_assoc] using! hpval
    · simpa only [negativeRemainderConstant, mul_assoc] using! hnval



/- Consumer-only abbreviations retain the exact original propositions and norm instances. -/
private abbrev graphForcingBound (ρ : ℝ)
    (η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯)
    (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2) : Prop :=
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  (∀ N : ℕ, 6 ≤ N → ∃ C ≥ 0,
          ∀ x (v : s.spinorCore.Fiber x), (s.spinorHermitianFiber x v v).re ≤ 1 →
            ∀ t ∈ Ioc (0 : ℝ) 1, ∃ ψ : s.SmoothSpinorL2,
              (∀ y,
                let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
                  s.spinCurvatureEndomorphism z (σ z)
                let Q : ℝ → ∀ z : M, s.spinorCore.Fiber z := fun u z =>
                  η (x, z) • bundleGaussianPolynomial 4
                    (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
                    (fun k w => B k (x, w) v) N u z
                let R := fun z => deriv (fun u => Q u z) t - L (Q t) z
                s.toSpinorSection ψ y = R y - (2 : ℝ) • L R y + L (L R) y) ∧
              ‖s.spinorL2Embedding ψ‖ ≤ C)

private abbrev chiralResidualBound (ρ : ℝ)
    (η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯)
    (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2) : Prop :=
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  (∀ N : ℕ, 6 ≤ N → ∃ C ≥ 0,
          ∀ x (v : s.spinorCore.Fiber x), (s.spinorHermitianFiber x v v).re ≤ 1 →
            ∀ t ∈ Ioc (0 : ℝ) 1, ∃ r : s.SmoothSpinorL2,
              (∀ y,
                let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
                  s.spinCurvatureEndomorphism z (σ z)
                let Q : ℝ → ∀ z : M, s.spinorCore.Fiber z := fun u z =>
                  η (x, z) • bundleGaussianPolynomial 4
                    (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
                    (fun k w => B k (x, w) v) N u z
                s.toSpinorSection r y = deriv (fun u => Q u y) t - L (Q t) y) ∧
              ∃ uPos : W₊, ∃ uNeg : W₋,
                j₊ uPos = e₊ (positiveNativeSmoothL2Projection s r) ∧
                j₋ uNeg = e₋ (negativeNativeSmoothL2Projection s r) ∧
                ‖uPos‖ ≤ C ∧ ‖uNeg‖ ≤ C)

private abbrev continuousResidualLifts (ρ : ℝ)
    (η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯)
    (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2) : Prop :=
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  (∀ N : ℕ, ∃ r Φ : Param → s.SmoothSpinorL2,
          Continuous r ∧ Continuous Φ ∧
          (∀ p y,
            let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
              s.spinCurvatureEndomorphism z (σ z)
            let Q : ℝ → ∀ z : M, s.spinorCore.Fiber z := fun u z =>
              η (p.2.proj, z) • bundleGaussianPolynomial 4
                (normalPhase (I := I) p.2.proj (Metric.ball 0 (8 * ρ)))
                (fun k w => B k (p.2.proj, w) p.2.2) N u z
            s.toSpinorSection (r p) y = deriv (fun u => Q u y) p.1 - L (Q p.1) y) ∧
          (∀ p y,
            let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
              s.spinCurvatureEndomorphism z (σ z)
            s.toSpinorSection (Φ p) y = s.toSpinorSection (r p) y -
              (2 : ℝ) • L (s.toSpinorSection (r p)) y + L (L (s.toSpinorSection (r p))) y) ∧
          ∃ uPos : Param → W₊, ∃ uNeg : Param → W₋,
            Continuous uPos ∧ Continuous uNeg ∧
            (∀ p, j₊ (uPos p) = e₊ (positiveNativeSmoothL2Projection s (r p)) ∧
              j₋ (uNeg p) = e₋ (negativeNativeSmoothL2Projection s (r p))) ∧
            (6 ≤ N → ∃ C ≥ 0, ∀ p : Param,
              (s.spinorHermitianFiber p.2.proj p.2.2 p.2.2).re ≤ 1 →
              (p.1 : ℝ) ≤ 1 → ‖uPos p‖ ≤ C ∧ ‖uNeg p‖ ≤ C))

private abbrev residualIterateBound (ρ : ℝ)
    (η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯)
    (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2) : Prop :=
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  ∀ N r : ℕ, 2 + 2 * r ≤ N → ∃ A ≥ 0,
          ∀ x y (v : s.spinorCore.Fiber x), (s.spinorHermitianFiber x v v).re ≤ 1 →
            ∀ t ∈ Ioc (0 : ℝ) 1, ∀ j ≤ r,
              let L := fun ψ z => rawBundleConnLap s.metric s.spinConnection ψ z -
                s.spinCurvatureEndomorphism z (ψ z)
              let Q := fun u z => η (x, z) • bundleGaussianPolynomial 4
                (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
                (fun k w => B k (x, w) v) N u z
              let R : ∀ z : M, s.spinorCore.Fiber z :=
                fun z => deriv (fun u => Q u z) t - L (Q t) z
              let w := ((L^[j]) R) y
              (s.spinorHermitianFiber y w w).re ≤ A

private abbrev offcenterSourceTrace (p : M) (P : TangentSpace I p → S ≃L[ℝ] S)
    (D : TangentSpace I p → TangentSpace I p →L[ℝ] S →L[ℂ] S)
    (F : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y)
    (q : TangentSpace I p → ℝ) : Prop :=
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let e := s.spinorConnectionChart p
  let f := riemannianExp I M p
  let Y := fun i w => VectorField.mpullback 𝓘(ℝ, TangentSpace I p) I f
    (s.smoothFrameLiftCover.frameColumn p i) w
  ∀ᶠ v in 𝓝 (0 : TangentSpace I p), ∃ hv : f v ∈ s.smoothFrameLiftCover.cover p,
    ∀ Q : S ≃L[ℂ] S, Q.restrictScalars ℝ = P v →
    let e₀ := e.continuousLinearEquivAt ℂ p (s.smoothFrameLiftCover.mem_cover p)
    let eᵥ := e.continuousLinearEquivAt ℂ (f v) hv
    let T := Q.symm.toContinuousLinearMap.comp
      (eᵥ.toContinuousLinearMap.comp ((F (f v)).comp e₀.symm.toContinuousLinearMap))
    Matrix.trace (chirality * LinearMap.toMatrix' T.toLinearMap) =
      q v • ∑ i : Fin 4, Matrix.trace (chirality * LinearMap.toMatrix'
        ((D v (Y i v)).comp (D v (Y i v))).toLinearMap)

omit [CompactSpace M] [Nonempty M] in
private theorem offcenter_source_trace_germ :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (p : M) {U : Set (TangentSpace I p)}, IsNormalDomain I M p U →
    ∀ {W : Set M}, IsOpen W → p ∈ W →
    ∀ B F : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y,
      (∀ u : s.spinorCore.Fiber p, ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, B y u⟩ : TotalSpace S s.spinorCore.Fiber)) W) →
      (∀ y ∈ W, ∀ u : s.spinorCore.Fiber p, F y u =
        rawBundleConnLap s.metric s.spinConnection (fun z => B z u) y -
          s.spinCurvatureEndomorphism y (B y u)) →
    ∀ P : TangentSpace I p → S ≃L[ℝ] S,
      ContDiffAt ℝ ∞ (fun y => (P y).toContinuousLinearMap) 0 →
    ∀ D : TangentSpace I p → TangentSpace I p →L[ℝ] S →L[ℂ] S,
      ContDiffAt ℝ ∞ D 0 →
    ∀ q : TangentSpace I p → ℝ, ContDiffAt ℝ 2 q 0 →
    let e := s.spinorConnectionChart p
    let f := riemannianExp I M p
    let A := gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P
    (∀ᶠ v in 𝓝 (0 : TangentSpace I p), ∀ X : TangentSpace I p,
      (D v X).restrictScalars ℝ = A v X) →
    (∀ᶠ v in 𝓝 (0 : TangentSpace I p), ∀ X : TangentSpace I p,
      Matrix.trace (chirality * LinearMap.toMatrix' (D v X).toLinearMap) = 0) →
    (∀ᶠ v in 𝓝 (0 : TangentSpace I p), ∀ u : S,
      (P v).symm (e.continuousLinearMapAt ℝ (f v) (B (f v) (e.symmL ℝ p u))) = q v • u) →
    offcenterSourceTrace p P D F q := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p U hU W hW hpW B F hB hF P hP D hD q hq hreal htrace hscalar
  have hs := s.spinor_scalar_germ_source_chirality_trace_eventually p hU hW hpW B F
    (fun u => (hB u).of_le (by simp)) (by
      intro y hy u
      have hu := hF y hy u
      dsimp +instances only [consumerSpinorNorm, consumerSpinorRealSpace] at hu ⊢
      convert (sameFun := false) hu) P (hP.of_le (by simp)) D (hD.of_le (by simp))
    q hq hreal htrace hscalar
  dsimp +instances only [consumerSpinorNorm, consumerSpinorRealSpace] at hs ⊢
  convert (sameFun := false) hs

private abbrev sourceGaugeExtension (p : M) (P : TangentSpace I p → S ≃L[ℝ] S)
    (F : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y)
    (weight : TangentSpace I p → ℝ) : Prop :=
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let e := s.spinorConnectionChart p
  let f := riemannianExp I M p
  let A := gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P
  (∀ᶠ v in 𝓝 (0 : TangentSpace I p), ∀ u : S,
    P v (chirality *ᵥ u) = chirality *ᵥ P v u ∧
      (P v).symm (chirality *ᵥ u) = chirality *ᵥ (P v).symm u) ∧
  (∀ᶠ v in 𝓝 (0 : TangentSpace I p), ∃ hv : f v ∈ e.baseSet,
    ∃ Q : S ≃L[ℂ] S, Q.restrictScalars ℝ = P v ∧
      Q.symm.restrictScalars ℝ = (P v).symm ∧
      ∀ T : s.spinorCore.Fiber (f v) →L[ℂ] s.spinorCore.Fiber (f v),
        LinearMap.trace ℂ (s.spinorCore.Fiber (f v))
          ((Matrix.toLin' chirality).comp T.toLinearMap) =
        LinearMap.trace ℂ S ((Matrix.toLin' chirality).comp
          (((e.continuousLinearEquivAt ℂ (f v) hv).trans Q.symm).toLinearEquiv.conj
            T.toLinearMap))) ∧
  ∃ D : TangentSpace I p → TangentSpace I p →L[ℝ] S →L[ℂ] S,
    ContDiffAt ℝ ∞ D 0 ∧
    (∀ᶠ v in 𝓝 (0 : TangentSpace I p), ∀ X : TangentSpace I p,
      (D v X).restrictScalars ℝ = A v X) ∧
    D 0 = 0 ∧
    (∀ᶠ v in 𝓝 (0 : TangentSpace I p), ∀ X : TangentSpace I p,
      Matrix.trace (LinearMap.toMatrix' (D v X).toLinearMap) = 0 ∧
      Matrix.trace (chirality * LinearMap.toMatrix' (D v X).toLinearMap) = 0) ∧
    (∀ X Y : TangentSpace I p, ∀ u : S,
      fderiv ℝ D 0 X Y u = (1 / 2 : ℝ) • e.continuousLinearMapAt ℝ p
        (s.spinConnection.curvatureTensor p X Y (e.symmL ℝ p u))) ∧
    (∀ᶠ v in 𝓝 (0 : TangentSpace I p),
      ∀ q : TangentSpace I p → ℝ, ∀ Y : TangentSpace I p → TangentSpace I p,
        ContDiffAt ℝ 2 q v → DifferentiableAt ℝ Y v → ∀ X : TangentSpace I p,
        let U := fun w => (fderiv ℝ q w (Y w)) • ContinuousLinearMap.id ℂ S +
          q w • D w (Y w)
        Matrix.trace (chirality * LinearMap.toMatrix'
          (fderiv ℝ U v X + (D v X).comp (U v)).toLinearMap) =
          q v • Matrix.trace (chirality * LinearMap.toMatrix'
            ((D v X).comp (D v (Y v))).toLinearMap)) ∧
    (∀ (Z : TangentSpace I p → TangentSpace I p) (q : TangentSpace I p → ℝ),
      ContDiffAt ℝ 2 Z 0 → ContDiffAt ℝ 2 q 0 →
      let φ := fun v => q v • Matrix.trace (chirality * LinearMap.toMatrix'
        ((D v (Z v)).comp (D v (Z v))).toLinearMap)
      φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧ ∀ X : TangentSpace I p,
        fderiv ℝ (fun v => fderiv ℝ φ v X) 0 X =
          (q 0 / 2 : ℝ) • LinearMap.trace ℂ (s.spinorCore.Fiber p)
            ((Matrix.toLin' chirality).comp
              ((s.complexSpinConnectionCurvature p X (Z 0)).comp
                (s.complexSpinConnectionCurvature p X (Z 0))).toLinearMap)) ∧
      offcenterSourceTrace p P D F weight

omit [CompactSpace M] [Nonempty M] in
private theorem source_gauge_extension :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (p : M) {U : Set (TangentSpace I p)}, IsNormalDomain I M p U →
    ∀ {W : Set M}, IsOpen W → p ∈ W →
    ∀ R : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y,
      (∀ y ∈ W, ∀ u : s.spinorCore.Fiber p,
        R y (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨p, u⟩)).2 =
          (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨y, R y u⟩)).2) →
      (∀ y ∈ W, ∀ u : s.spinorCore.Fiber p,
        R y (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨p, u⟩)).2 =
          (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨y, R y u⟩)).2) →
    ∀ P : TangentSpace I p → S ≃L[ℝ] S,
      let e := s.spinorConnectionChart p
      let f := riemannianExp I M p
      let A := gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P
      ((fun v => (P v).toContinuousLinearMap) =ᶠ[𝓝 0]
        (fun v => (e.continuousLinearMapAt ℝ (f v)).comp
          (((R (f v)).restrictScalars ℝ).comp (e.symmL ℝ p)))) →
      ContDiffAt ℝ ∞ (fun v => (P v).toContinuousLinearMap) 0 → A 0 = 0 →
      (∀ X Y : TangentSpace I p, ∀ u : S,
        fderiv ℝ A 0 X Y u = (1 / 2 : ℝ) • e.continuousLinearMapAt ℝ p
          (s.spinConnection.curvatureTensor p X Y (e.symmL ℝ p u))) →
      (∀ᶠ v in 𝓝 (0 : TangentSpace I p), ∀ X : TangentSpace I p, ∃ C : S →L[ℂ] S,
        C.restrictScalars ℝ = A v X ∧ Matrix.trace (LinearMap.toMatrix' C.toLinearMap) = 0 ∧
          Matrix.trace (chirality * LinearMap.toMatrix' C.toLinearMap) = 0) →
    ∀ {W₀ : Set M}, IsOpen W₀ → p ∈ W₀ →
    ∀ B F : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y,
      (∀ u : s.spinorCore.Fiber p, ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, B y u⟩ : TotalSpace S s.spinorCore.Fiber)) W₀) →
      (∀ y ∈ W₀, ∀ u : s.spinorCore.Fiber p, F y u =
        rawBundleConnLap s.metric s.spinConnection (fun z => B z u) y -
          s.spinCurvatureEndomorphism y (B y u)) →
    ∀ weight : TangentSpace I p → ℝ, ContDiffAt ℝ 2 weight 0 →
      (∀ᶠ v in 𝓝 (0 : TangentSpace I p), ∀ u : S,
        (P v).symm (e.continuousLinearMapAt ℝ (f v) (B (f v) (e.symmL ℝ p u))) =
          weight v • u) →
      sourceGaugeExtension (s := s) p P F weight := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p U hU W hW hpW R hplus hminus P hcoord hP hzero hjet hcomplex
    W₀ hW₀ hpW₀ B F hB hF weight hweight hscalar
  let f := riemannianExp I M p
  have hf : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞ f 0 :=
    (contMDiffOn_riemannianExp p).contMDiffAt
      ((isOpen_expDomain (I := I) (M := M) p).mem_nhds (hU.subset_expDomain hU.zero_mem))
  have hf₀ : f 0 = p := riemannianExp_zero p
  have hWnear : ∀ᶠ v in 𝓝 (0 : TangentSpace I p), f v ∈ W :=
    hf.continuousAt.preimage_mem_nhds (hW.mem_nhds (hf₀.symm ▸ hpW))
  have hchiral := s.spinor_transport_frame_chirality p hf.continuousAt
    (hf₀.symm ▸ s.smoothFrameLiftCover.mem_cover p) R P hcoord
    (hWnear.mono fun v hv u => hplus (f v) hv u)
    (hWnear.mono fun v hv u => hminus (f v) hv u)
  obtain ⟨D, hD, hreal, htr, hd⟩ :=
    s.exists_smooth_complex_spinor_gauge p hU P hP hcomplex
  have hQ := s.spinor_transport_frame_exists_complex p hf.continuousAt
    (hf₀.symm ▸ s.smoothFrameLiftCover.mem_cover p) R P hcoord
  have hcover : ∀ᶠ v in 𝓝 (0 : TangentSpace I p),
      f v ∈ (s.spinorConnectionChart p).baseSet :=
    hf.continuousAt.preimage_mem_nhds ((s.spinorConnectionChart p).open_baseSet.mem_nhds
      (hf₀.symm ▸ s.smoothFrameLiftCover.mem_cover p))
  have hD0 : D 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro X
    apply ContinuousLinearMap.ext
    intro u
    have h := congrArg (fun T : S →L[ℝ] S => T u) (hreal.self_of_nhds X)
    rw [hzero] at h
    exact h
  have hDjet : ∀ X Y : TangentSpace I p, ∀ u : S,
      fderiv ℝ D 0 X Y u = (1 / 2 : ℝ) •
        (s.spinorConnectionChart p).continuousLinearMapAt ℝ p
          (s.spinConnection.curvatureTensor p X Y
            ((s.spinorConnectionChart p).symmL ℝ p u)) := by
    intro X Y u
    exact (congrArg (fun T : S →L[ℝ] S => T u) (hd X Y)).trans (hjet X Y u)
  refine ⟨hchiral, ?_, D, hD, hreal, hD0, htr, hDjet, ?_, ?_, ?_⟩
  · filter_upwards [hQ, hcover, hchiral] with v hv hvc hchir
    obtain ⟨Q, hQ, hQi⟩ := hv
    refine ⟨hvc, Q, hQ, hQi, ?_⟩
    intro T
    apply s.spinor_chirality_trace_gauge p (f v) hvc Q ?_ T
    intro u
    have hval (w : S) : Q w = P v w := congrArg (fun e : S ≃L[ℝ] S => e w) hQ
    exact (hval (chirality *ᵥ u)).trans ((hchir u).1.trans
      (congrArg (fun w : S => chirality *ᵥ w) (hval u).symm))
  · have hD₁ : ContDiffAt ℝ 1 D 0 := hD.of_le (by simp)
    filter_upwards [hD₁.eventually (by norm_num), htr.eventually_nhds] with v hv ht
    intro q Y hq hY X
    exact chirality_trace_scalar_oneForm_second (hv.differentiableAt (by norm_num))
      hq hY (ht.mono fun w hw Z => (hw Z).2) X
  · exact s.spinor_quadratic_trace_of_half_curvature_jet p D (hD.of_le (by simp)) hD0 hDjet
  · exact offcenter_source_trace_germ p hU hW₀ hpW₀ B F hB hF P hP D hD weight hweight
      hreal (htr.mono fun v hv X => (hv X).2) hscalar

private abbrev fixedFrameGaugeExtension
    (B : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (p : M) (P : TangentSpace I p → S ≃L[ℝ] S) : Prop :=
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let e := s.spinorConnectionChart p
  let f := riemannianExp I M p
  let A := gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P
  let Z := fun i => s.smoothFrameLiftCover.frameColumn p i
  let W := fun i w => VectorField.mpullback 𝓘(ℝ, TangentSpace I p) I f (Z i) w
  (∀ i : Fin 4, ContDiffAt ℝ ∞ (F := TangentSpace I p) (W i) 0 ∧ W i 0 = Z i p) ∧
  ∀ᶠ v in 𝓝 (0 : TangentSpace I p), ∀ u : S,
    let σ := fun y => B (p, y) (e.symmL ℝ p u)
    let b := fun w => (P w).symm (e.continuousLinearMapAt ℝ (f w) (σ (f w)))
    (P v).symm (e.continuousLinearMapAt ℝ (f v)
      (rawBundleConnLap s.metric s.spinConnection σ (f v))) =
      ∑ i : Fin 4,
        (connectionFormCovDeriv A (fun w => connectionFormCovDeriv A b (W i w) w)
          (W i v) v - connectionFormCovDeriv A b
            ((mfderiv 𝓘(ℝ, TangentSpace I p) I f v).inverse
              (s.tangentMetricConnection (Z i) (f v) (Z i (f v)))) v)

omit [CompactSpace M] [Nonempty M] in
private theorem fixed_frame_gauge_extension :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (p : M) {U : Set (TangentSpace I p)}, IsNormalDomain I M p U →
    ∀ {W : Set (M × M)}, IsOpen W → (p, p) ∈ W →
    ∀ B : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
      ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : TotalSpace S s.spinorCore.Fiber × M =>
          (⟨z.2, B (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
            {z | (z.1.proj, z.2) ∈ W} →
    ∀ P : TangentSpace I p → S ≃L[ℝ] S,
      ContDiffAt ℝ ∞ (fun v => (P v).toContinuousLinearMap) 0 →
      fixedFrameGaugeExtension B p P := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p U hU W hW hpW B hB P hP
  let f := riemannianExp I M p
  let e := s.spinorConnectionChart p
  let V : Set M := {y | (p, y) ∈ W}
  have hV : IsOpen V := hW.preimage (continuous_const.prodMk continuous_id)
  have hf : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞ f 0 :=
    contMDiffAt_riemannianExp (hU.subset_expDomain hU.zero_mem)
  have hf₀ : f 0 = p := riemannianExp_zero p
  have hcover : ∀ᶠ v in 𝓝 (0 : TangentSpace I p),
      f v ∈ s.smoothFrameLiftCover.cover p :=
    hf.continuousAt.preimage_mem_nhds
      ((s.smoothFrameLiftCover.cover p).isOpen.mem_nhds
        (hf₀.symm ▸ s.smoothFrameLiftCover.mem_cover p))
  have hnear : ∀ᶠ v in 𝓝 (0 : TangentSpace I p), f v ∈ V :=
    hf.continuousAt.preimage_mem_nhds (hV.mem_nhds (hf₀.symm ▸ hpW))
  refine ⟨?_, ?_⟩
  · intro i
    refine ⟨hU.contDiffAt_mpullback_riemannianExp hU.zero_mem ?_,
      hU.mpullback_riemannianExp_zero _⟩
    rw [riemannianExp_zero]
    exact (s.smoothFrameLiftCover.contMDiffOn_frameColumn p i).contMDiffAt
      ((s.smoothFrameLiftCover.cover p).isOpen.mem_nhds (s.smoothFrameLiftCover.mem_cover p))
  · have hP₁ : ContDiffAt ℝ 1 (fun v => (P v).toContinuousLinearMap) 0 :=
      hP.of_le (by simp)
    filter_upwards [hU.isOpen.mem_nhds hU.zero_mem, hcover, hnear,
      hP₁.eventually (by norm_num)] with v hv hcv hVv hPv
    intro u
    have hσ : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, B (p, y) (e.symmL ℝ p u)⟩ : TotalSpace S s.spinorCore.Fiber)) V :=
      hB.comp ((contMDiff_const
        (c := (⟨p, e.symmL ℝ p u⟩ : TotalSpace S s.spinorCore.Fiber))).prodMk
          contMDiff_id).contMDiffOn (fun y hy => hy)
    exact spinor_rawLaplacian_eq_gauge_fixed_trace s p hU v hv s.smoothFrameLiftCover p hcv
      e hcv (fun y => B (p, y) (e.symmL ℝ p u))
      ((hσ.contMDiffAt (hV.mem_nhds hVv)).of_le (by simp)) P hPv

private abbrev firstRecurrenceGauge (p : M) (P : TangentSpace I p → S ≃L[ℝ] S)
    (B F : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y)
    (q : TangentSpace I p → ℝ) : Prop :=
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let e := s.spinorConnectionChart p
  let f := riemannianExp I M p
  ∃ C T : TangentSpace I p → S →L[ℂ] S,
    ContDiffAt ℝ ∞ C 0 ∧ ContDiffAt ℝ ∞ T 0 ∧
    (∀ᶠ v in 𝓝 0, (C v).restrictScalars ℝ = (P v).symm.toContinuousLinearMap.comp
      ((e.continuousLinearMapAt ℝ (f v)).comp
        (((B (f v)).restrictScalars ℝ).comp (e.symmL ℝ p)))) ∧
    (∀ᶠ v in 𝓝 0, (T v).restrictScalars ℝ = (P v).symm.toContinuousLinearMap.comp
      ((e.continuousLinearMapAt ℝ (f v)).comp
        (((F (f v)).restrictScalars ℝ).comp (e.symmL ℝ p)))) ∧
    let C₁ := fun v => (q v)⁻¹ • C v
    let T₀ := fun v => (q v)⁻¹ • T v
    ContDiffAt ℝ ∞ C₁ 0 ∧
    ((fun v => fderiv ℝ C₁ v v + C₁ v) =ᶠ[𝓝 0] T₀) ∧
    T₀ 0 = C₁ 0 ∧ fderiv ℝ T₀ 0 = (2 : ℝ) • fderiv ℝ C₁ 0 ∧
    ∀ X Y : TangentSpace I p,
      fderiv ℝ (fun v => fderiv ℝ T₀ v X) 0 Y =
        (3 : ℝ) • fderiv ℝ (fderiv ℝ C₁) 0 Y X

omit [CompactSpace M] [Nonempty M] in
private theorem first_recurrence_gauge :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (p : M) {U U₀ : Set (TangentSpace I p)}, IsNormalDomain I M p U →
      IsNormalDomain I M p U₀ →
    ∀ {W : Set M}, IsOpen W → p ∈ W →
    ∀ B₀ B F : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y,
      (∀ u : s.spinorCore.Fiber p, ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, B₀ y u⟩ : TotalSpace S s.spinorCore.Fiber)) W) →
      (∀ u : s.spinorCore.Fiber p, ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, B y u⟩ : TotalSpace S s.spinorCore.Fiber)) W) →
      (∀ u : s.spinorCore.Fiber p, ContMDiffAt I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, F y u⟩ : TotalSpace S s.spinorCore.Fiber)) p) →
      (∀ y ∈ W, ∀ u : s.spinorCore.Fiber p,
        s.spinConnection (fun z => B₀ z u) y (mgradient I (normalPhase p U₀) y) +
          ((laplaceBeltrami I (normalPhase p U₀) y - 4) / 2) • B₀ y u = 0) →
      (∀ y ∈ W, ∀ u : s.spinorCore.Fiber p,
        s.spinConnection (fun z => B z u) y (mgradient I (normalPhase p U₀) y) +
          (1 + (laplaceBeltrami I (normalPhase p U₀) y - 4) / 2) • B y u = F y u) →
    ∀ P : TangentSpace I p → S ≃L[ℝ] S,
      ContDiffAt ℝ ∞ (fun v => (P v).toContinuousLinearMap) 0 →
      (∀ᶠ v in 𝓝 0, ∃ Q : S ≃L[ℂ] S, Q.restrictScalars ℝ = P v) →
    ∀ q : TangentSpace I p → ℝ, ContDiffAt ℝ ∞ q 0 → q 0 ≠ 0 →
    let e := s.spinorConnectionChart p
    let f := riemannianExp I M p
    (∀ᶠ v in 𝓝 0,
      gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P v v = 0) →
    (∀ᶠ v in 𝓝 0, ∀ u : S,
      (P v).symm (e.continuousLinearMapAt ℝ (f v) (B₀ (f v) (e.symmL ℝ p u))) = q v • u) →
    firstRecurrenceGauge p P B F q := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p U U₀ hU hU₀ W hW hpW B₀ B F hB₀ hB hF hlead htransport P hP hcomplex
    q hq hq0 hrad hscalar
  obtain ⟨hgrad, hlap⟩ := normalPhase_derivatives_eventuallyEq hU hU₀
  let V : Set M := interior {y | y ∈ W ∧
    mgradient I (normalPhase p U) y = mgradient I (normalPhase p U₀) y ∧
      laplaceBeltrami I (normalPhase p U) y = laplaceBeltrami I (normalPhase p U₀) y}
  have hpV : p ∈ V := mem_interior_iff_mem_nhds.mpr
    (Filter.Eventually.and (hW.mem_nhds hpW) (hgrad.and hlap))
  have hVW : V ⊆ W := fun y hy => (interior_subset hy).1
  obtain ⟨C, T, hC, hT, hCreal, hTreal, hnorm, hrec⟩ :=
    s.exists_smooth_normalized_spinor_recurrence p hU isOpen_interior hpV B₀ B F
      (fun u => ((hB₀ u).mono hVW).of_le (by simp))
      (fun u => (hB u).mono hVW) hF
      (fun y => (laplaceBeltrami I (normalPhase p U) y - 4) / 2) 1
      (by
        intro y hy u
        obtain ⟨hyW, hgy, hly⟩ := interior_subset hy
        rw [hgy, hly]
        exact hlead y hyW u)
      (by
        intro y hy u
        obtain ⟨hyW, hgy, hly⟩ := interior_subset hy
        rw [hgy, hly]
        exact htransport y hyW u)
      P hP hcomplex q hq hq0 hrad hscalar
  have hj := (hnorm.of_le (show (3 : ℕ∞ω) ≤ ∞ by simp)).euler_recurrence_jets 1 hrec
  norm_num only [one_smul, one_add_one_eq_two, show (1 + 2 : ℝ) = 3 from by norm_num] at hj
  refine ⟨C, T, hC, hT, hCreal, hTreal, hnorm, ?_, hj⟩
  filter_upwards [hrec] with v hv
  simpa only [one_smul] using hv

private abbrev firstCurvatureGauge (p : M) (P : TangentSpace I p → S ≃L[ℝ] S)
    (B F : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y)
    (q : TangentSpace I p → ℝ) : Prop :=
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let e := s.spinorConnectionChart p
  let f := riemannianExp I M p
  ∃ C T : TangentSpace I p → S →L[ℂ] S,
    ContDiffAt ℝ ∞ C 0 ∧ ContDiffAt ℝ ∞ T 0 ∧
    (∀ᶠ v in 𝓝 0, (C v).restrictScalars ℝ = (P v).symm.toContinuousLinearMap.comp
      ((e.continuousLinearMapAt ℝ (f v)).comp
        (((B (f v)).restrictScalars ℝ).comp (e.symmL ℝ p)))) ∧
    (∀ᶠ v in 𝓝 0, (T v).restrictScalars ℝ = (P v).symm.toContinuousLinearMap.comp
      ((e.continuousLinearMapAt ℝ (f v)).comp
        (((F (f v)).restrictScalars ℝ).comp (e.symmL ℝ p)))) ∧
    let C₁ := fun v => (q v)⁻¹ • C v
    let T₀ := fun v => (q v)⁻¹ • T v
    ContDiffAt ℝ ∞ C₁ 0 ∧
    ((fun v => fderiv ℝ C₁ v v + C₁ v) =ᶠ[𝓝 0] T₀) ∧
    T₀ 0 = C₁ 0 ∧ fderiv ℝ T₀ 0 = (2 : ℝ) • fderiv ℝ C₁ 0 ∧
    (∀ X Y : TangentSpace I p,
      fderiv ℝ (fun v => fderiv ℝ T₀ v X) 0 Y =
        (3 : ℝ) • fderiv ℝ (fderiv ℝ C₁) 0 Y X) ∧
    let φ := fun v => Matrix.trace (chirality * LinearMap.toMatrix' (C v).toLinearMap)
    φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧ ∀ X : TangentSpace I p,
      fderiv ℝ (fun v => fderiv ℝ φ v X) 0 X = (1 / 6 : ℝ) •
        ∑ i : Fin 4, LinearMap.trace ℂ (s.spinorCore.Fiber p)
          ((Matrix.toLin' chirality).comp
            ((s.complexSpinConnectionCurvature p X (s.smoothFrameLiftCover.frameColumn p i p)).comp
              (s.complexSpinConnectionCurvature p X
                (s.smoothFrameLiftCover.frameColumn p i p))).toLinearMap)

omit [I.Boundaryless] [CompactSpace M] [Nonempty M] in
private theorem first_curvature_gauge :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (p : M) (P : TangentSpace I p → S ≃L[ℝ] S),
    ∀ B F : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y,
    ∀ q : TangentSpace I p → ℝ, ContDiffAt ℝ 3 q 0 → q 0 = 1 →
      sourceGaugeExtension p P F q →
    let f := riemannianExp I M p
    let Z := fun i w => VectorField.mpullback 𝓘(ℝ, TangentSpace I p) I f
      (s.smoothFrameLiftCover.frameColumn p i) w
    (∀ i : Fin 4, ContDiffAt ℝ 2 (F := TangentSpace I p) (Z i) 0 ∧
      Z i 0 = s.smoothFrameLiftCover.frameColumn p i p) →
    firstRecurrenceGauge p P B F q → firstCurvatureGauge p P B F q := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p P B F q hq hq0 hsource hZ hrec
  obtain ⟨_, hQ, D, hD, _, hzero, _, hjet, _, _, hoff⟩ := hsource
  obtain ⟨C, T, hC, hT, hCreal, hTreal, hnorm, heq, hj0, hj1, hj2⟩ := hrec
  refine ⟨C, T, hC, hT, hCreal, hTreal, hnorm, heq, hj0, hj1, hj2, ?_⟩
  let e := s.spinorConnectionChart p
  let f := riemannianExp I M p
  let Z := fun i w => VectorField.mpullback 𝓘(ℝ, TangentSpace I p) I f
    (s.smoothFrameLiftCover.frameColumn p i) w
  have hs : ∀ᶠ v in 𝓝 0,
      Matrix.trace (chirality * LinearMap.toMatrix' (T v).toLinearMap) =
        q v • ∑ i : Fin 4, Matrix.trace (chirality * LinearMap.toMatrix'
          ((D v (Z i v)).comp (D v (Z i v))).toLinearMap) := by
    filter_upwards [hQ, hoff, hTreal] with v hv ho ht
    obtain ⟨_, Q, hQv, _, _⟩ := hv
    obtain ⟨hcover, htrace⟩ := ho
    let e₀ := e.continuousLinearEquivAt ℂ p (s.smoothFrameLiftCover.mem_cover p)
    let eᵥ := e.continuousLinearEquivAt ℂ (f v) hcover
    have hQi (u : S) : Q.symm u = (P v).symm u := by
      have ha (w : S) : Q w = P v w := congrArg (fun L : S ≃L[ℝ] S => L w) hQv
      apply Q.injective
      rw [Q.apply_symm_apply, ha, (P v).apply_symm_apply]
    have he₀ (u : S) : e₀.symm u = e.symmL ℝ p u :=
      (e.symmL_apply (s.smoothFrameLiftCover.mem_cover p) u).symm
    have heᵥ (u : s.spinorCore.Fiber (f v)) : eᵥ u = e.continuousLinearMapAt ℝ (f v) u :=
      (e.continuousLinearMapAt_apply_of_mem ℝ hcover u).symm
    have hTval : T v = Q.symm.toContinuousLinearMap.comp
        (eᵥ.toContinuousLinearMap.comp ((F (f v)).comp e₀.symm.toContinuousLinearMap)) := by
      apply ContinuousLinearMap.ext
      intro u
      have hu := congrArg (fun L : S →L[ℝ] S => L u) ht
      change T v u = Q.symm (eᵥ (F (f v) (e₀.symm u)))
      rw [hQi, he₀, heᵥ]
      exact hu
    rw [hTval]
    exact htrace Q hQv
  have hj := s.spinor_weighted_first_euler_recurrence_curvature_jet p D
    (hD.of_le (by simp)) hzero hjet Z (fun i => (hZ i).1) q hq hq0 C T
    (hC.of_le (by simp)) heq hs
  refine ⟨hj.1, hj.2.1, ?_⟩
  intro X
  refine (hj.2.2 X).trans ?_
  apply congrArg ((1 / 6 : ℝ) • ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [show Z i 0 = s.smoothFrameLiftCover.frameColumn p i p from (hZ i).2]

private def leadingCurvatureGauge (c : s.SmoothFrameLiftCover)
    (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (F : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2) : Prop :=
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, ∃ U : TopologicalSpace.Opens (M × M),
      ∃ χ : M → OpenPartialHomeomorph (M × E4) (M × M),
        (∀ a, (χ a).source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ)) ∧
        (∀ a, (χ a).target = (U : Set (M × M)) ∩ ((c.cover a : Set M) ×ˢ univ)) ∧
        (∀ a p, χ a p = (p.1, riemannianExp I M p.1
          (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) ∧
        (∀ a, ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ (χ a) (χ a).source) ∧
        (∀ a, ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ (χ a).symm (χ a).target) ∧
        (∀ x : M, IsNormalDomain I M x (Metric.ball 0 (8 * ρ))) ∧
        (∀ x : M, riemannianExp I M x '' Metric.ball 0 (8 * ρ) = {y | (x, y) ∈ U}) ∧
        ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : M × M => normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2) U ∧
        let γ : (M × M) → ℝ → M := fun q t =>
          riemannianExp I M q.1 (t • riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2)
        ∃ J : M × M → ℝ,
          ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ J U ∧ (∀ q ∈ U, 0 < J q) ∧
          (∀ x, J (x, x) = 1) ∧
          (∀ a q, q ∈ (χ a).target → J q = framedExponentialDensity c a ((χ a).symm q)) ∧
          ∃ W : Set (M × M), IsOpen W ∧ (∀ x, (x, x) ∈ W) ∧ W ⊆ U ∧
            (∀ q ∈ W, γ q 0 = q.1 ∧ γ q 1 = q.2) ∧
            (∀ q ∈ W, ∀ r ∈ Icc (0 : ℝ) 1,
              (q.1, riemannianExp I M q.1
                (r • riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2)) ∈ W) ∧
            ∃ R : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
              (∀ x, R (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
              (∀ q ∈ W, (R q).IsInvertible) ∧
              (∀ q ∈ W, ∀ v w : s.spinorCore.Fiber q.1,
                s.spinorHermitianFiber q.2 (R q v) (R q w) = s.spinorHermitianFiber q.1 v w) ∧
              ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
                (fun z : Bundle.TotalSpace S s.spinorCore.Fiber × M =>
                  (⟨z.2, R (z.1.proj, z.2) z.1.2⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
                    {z | (z.1.proj, z.2) ∈ W} ∧
              ContMDiffOn (I.prod (I.prod 𝓘(ℝ, S))) (I.prod 𝓘(ℝ, S)) ∞
                (fun z : M × Bundle.TotalSpace S s.spinorCore.Fiber =>
                  (⟨z.1, (R (z.1, z.2.proj)).inverse z.2.2⟩ :
                    Bundle.TotalSpace S s.spinorCore.Fiber)) {z | (z.1, z.2.proj) ∈ W} ∧
              (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1,
                R q (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨q.1, v⟩)).2 =
                  (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨q.2, R q v⟩)).2) ∧
              (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1,
                R q (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨q.1, v⟩)).2 =
                  (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨q.2, R q v⟩)).2) ∧
              (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1,
                ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S)) ∞
                  (fun t => (⟨γ q t, R (q.1, γ q t) v⟩ :
                    Bundle.TotalSpace S s.spinorCore.Fiber)) (Icc 0 1) ∧
                ∀ t ∈ Icc (0 : ℝ) 1,
                  s.spinConnection.derivAlongWithin (γ q) (fun r => R (q.1, γ q r) v)
                    (Icc 0 1) t = 0) ∧
              (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1,
                s.spinConnection (fun y => R (q.1, y) v) q.2
                  (mgradient I
                    (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2) = 0) ∧
              (∀ q ∈ W, ∀ u : s.spinorCore.Fiber q.1,
                R q (s.spinorQuaternionicFiber q.1 u) =
                  s.spinorQuaternionicFiber q.2 (R q u)) ∧
              (∀ p : M,
                (∀ u : s.spinorCore.Fiber p,
                  s.spinConnection (fun y => R (p, y) u) p = 0) ∧
                ∀ u : s.spinorCore.Fiber p,
                  rawBundleConnLap s.metric s.spinConnection (fun y => R (p, y) u) p = 0) ∧
              let A := fun q => (Real.sqrt (J q))⁻¹ • R q
              (∀ x, A (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
              (∀ q ∈ W, (A q).IsInvertible) ∧
              ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
                (fun z : Bundle.TotalSpace S s.spinorCore.Fiber × M =>
                  (⟨z.2, A (z.1.proj, z.2) z.1.2⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
                    {z | (z.1.proj, z.2) ∈ W} ∧
              ContMDiffOn (I.prod (I.prod 𝓘(ℝ, S))) (I.prod 𝓘(ℝ, S)) ∞
                (fun z : M × Bundle.TotalSpace S s.spinorCore.Fiber =>
                  (⟨z.1, (A (z.1, z.2.proj)).inverse z.2.2⟩ :
                    Bundle.TotalSpace S s.spinorCore.Fiber)) {z | (z.1, z.2.proj) ∈ W} ∧
              (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1,
                s.spinConnection (fun y => A (q.1, y) v) q.2
                    (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2) +
                  ((laplaceBeltrami I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)))
                    q.2 - 4) / 2) • A q v = 0) ∧
              (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1, v ≠ 0 → A q v ≠ 0) ∧
              (∀ p, ∀ᶠ y in 𝓝 p, B 0 (p, y) = A (p, y)) ∧
              (∀ p, B 1 (p, p) =
                (laplaceBeltrami I (fun y => (Real.sqrt (J (p, y)))⁻¹) p -
                  s.metric.scalarCurvature p / 4) •
                    ContinuousLinearMap.id ℂ (s.spinorCore.Fiber p)) ∧
              (∀ p, positiveGaussianTraceCoefficient s B p 1 -
                negativeGaussianTraceCoefficient s B p 1 = 0) ∧
              ∀ p : M,
      let e := s.spinorConnectionChart p
      let f := riemannianExp I M p
      ∃ P : TangentSpace I p → S ≃L[ℝ] S,
        (fun v => (P v).toContinuousLinearMap) =ᶠ[𝓝 0]
          (fun v => (e.continuousLinearMapAt ℝ (f v)).comp
            (((R (p, f v)).restrictScalars ℝ).comp (e.symmL ℝ p))) ∧
        ContDiffAt ℝ ∞ (fun v => (P v).toContinuousLinearMap) 0 ∧
        P 0 = ContinuousLinearEquiv.refl ℝ S ∧
        (∀ᶠ v in 𝓝 0,
          gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P v v = 0) ∧
        gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P 0 = 0 ∧
        (∀ X Y : TangentSpace I p, ∀ u : S,
          fderiv ℝ (gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P)
            0 X Y u = (1 / 2 : ℝ) • e.continuousLinearMapAt ℝ p
              (s.spinConnection.curvatureTensor p X Y (e.symmL ℝ p u))) ∧
        (∀ᶠ v in 𝓝 (0 : TangentSpace I p), ∀ X : TangentSpace I p, ∃ D : S →L[ℂ] S,
          D.restrictScalars ℝ =
            gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P v X ∧
          (∀ u, D (quaternionic u) = quaternionic (D u)) ∧
          (∀ u w, spinorHermitian (D u) w + spinorHermitian u (D w) = 0) ∧
          Matrix.trace (LinearMap.toMatrix' D.toLinearMap) = 0 ∧
          Matrix.trace (chirality * LinearMap.toMatrix' D.toLinearMap) = 0) ∧
        (∀ᶠ v in 𝓝 (0 : TangentSpace I p), ∀ u : S,
          (P v).symm (e.continuousLinearMapAt ℝ (f v) (B 0 (p, f v) (e.symmL ℝ p u))) =
            (Real.sqrt (J (p, f v)))⁻¹ • u) ∧
          sourceGaugeExtension (s := s) p P (fun y => F (p, y))
            (fun v => (Real.sqrt (J (p, f v)))⁻¹) ∧
          fixedFrameGaugeExtension (B 0) p P ∧
          firstCurvatureGauge p P (fun y => B 1 (p, y)) (fun y => F (p, y))
            (fun v => (Real.sqrt (J (p, f v)))⁻¹)

private theorem leading_curvature_gauge_consumer (c : s.SmoothFrameLiftCover) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ ρ₀ : ℝ, (∀ x : M, IsNormalDomain I M x (Metric.ball 0 (8 * ρ₀))) →
    ∀ W₀ : Set (M × M), IsOpen W₀ → (∀ x, (x, x) ∈ W₀) →
    ∀ B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
    ∀ F : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
      (∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) →
      ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : Bundle.TotalSpace S s.spinorCore.Fiber × M =>
          (⟨z.2, B 0 (z.1.proj, z.2) z.1.2⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
            {z | (z.1.proj, z.2) ∈ W₀} →
      (∀ q ∈ W₀, ∀ v : s.spinorCore.Fiber q.1,
        s.spinConnection (fun y => B 0 (q.1, y) v) q.2
          (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ₀))) q.2) +
        ((laplaceBeltrami I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ₀))) q.2 - 4) / 2) •
          B 0 q v = 0) →
      (∀ q, B 1 q = spinorRadialTransportIntegral s ρ₀ 0 (B 0) F q) →
      (∀ q ∈ W₀, ∀ u : s.spinorCore.Fiber q.1,
        F q u = rawBundleConnLap s.metric s.spinConnection (fun y => B 0 (q.1, y) u) q.2 -
          s.spinCurvatureEndomorphism q.2 (B 0 q u)) →
      ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : Bundle.TotalSpace S s.spinorCore.Fiber × M =>
          (⟨z.2, B 1 (z.1.proj, z.2) z.1.2⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
            {z | (z.1.proj, z.2) ∈ W₀} →
      ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : Bundle.TotalSpace S s.spinorCore.Fiber × M =>
          (⟨z.2, F (z.1.proj, z.2) z.1.2⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
            {z | (z.1.proj, z.2) ∈ W₀} →
      (∀ q ∈ W₀, ∀ v : s.spinorCore.Fiber q.1,
        s.spinConnection (fun y => B 1 (q.1, y) v) q.2
          (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ₀))) q.2) +
        (1 + (laplaceBeltrami I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ₀)))
          q.2 - 4) / 2) • B 1 q v = F q v) →
    leadingCurvatureGauge c B F := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro ρ hn W hW hdiag B F hB0 hBsm hlead hrec hsource hB1sm hFsm hfirstTransport
  obtain ⟨r, hr, U, χ, hs, ht, hf, hχ, hχi, hn', hi', hphase',
      D, hDsm, hDpos, hDdiag, hDchart, V, hV, hdiagV, hVU, hends, hstable,
      R, hRdiag, hRinv, hRherm, hRact, hRiact, hRplus, hRminus, htime, hRrad, hQ,
      hAdiag, hAinv, hAact, hAiact, hApde, hAnonzero, hBgerm, hGauge⟩ :=
    exists_density_weighted_leading_curvature_gauge c ρ hn W hW hdiag (B 0) hB0 hBsm hlead
  have hcenter : ∀ p : M,
      (∀ u : s.spinorCore.Fiber p, s.spinConnection (fun y => R (p, y) u) p = 0) ∧
      ∀ u : s.spinorCore.Fiber p,
        rawBundleConnLap s.metric s.spinConnection (fun y => R (p, y) u) p = 0 := by
    intro p
    let Vp : Set M := {y | (p, y) ∈ V}
    have hVp : IsOpen Vp := hV.preimage (continuous_const.prodMk continuous_id)
    have hR (u : s.spinorCore.Fiber p) : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, R (p, y) u⟩ : TotalSpace S s.spinorCore.Fiber)) Vp :=
      hRact.comp
        ((contMDiff_const (c := (⟨p, u⟩ : TotalSpace S s.spinorCore.Fiber))).prodMk
          contMDiff_id).contMDiffOn (fun y hy => hy)
    exact s.spinor_radial_transport_center_derivative_laplacian p (hn' p) hVp (hdiagV p)
      (fun y => R (p, y)) (hRdiag p) hR (fun y hy u => hRrad (p, y) hy u)
  have hfirst (p : M) : B 1 (p, p) =
      (laplaceBeltrami I (fun y => (Real.sqrt (D (p, y)))⁻¹) p -
        s.metric.scalarCurvature p / 4) •
          ContinuousLinearMap.id ℂ (s.spinorCore.Fiber p) := by
    let Vp : Set M := {y | (p, y) ∈ V}
    have hVp : IsOpen Vp := hV.preimage (continuous_const.prodMk continuous_id)
    have hR (u : s.spinorCore.Fiber p) : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, R (p, y) u⟩ : TotalSpace S s.spinorCore.Fiber)) Vp :=
      hRact.comp
        ((contMDiff_const (c := (⟨p, u⟩ : TotalSpace S s.spinorCore.Fiber))).prodMk
          contMDiff_id).contMDiffOn (fun y hy => hy)
    have hD : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => D (p, y)) p :=
      (((hDsm.contMDiffAt (U.isOpen.mem_nhds (hVU (hdiagV p)))).comp p
        (contMDiffAt_const.prodMk contMDiffAt_id))).of_le (by simp)
    rw [hrec (p, p)]
    have hsource₀ := hsource (p, p) (hdiag p)
    dsimp +instances only [consumerSpinorNorm, consumerSpinorRealSpace] at hsource₀ ⊢
    exact s.spinorRadialTransportIntegral_zero_diag_of_density_parallel_germ
      p (hn' p) hVp (hdiagV p) (fun y => R (p, y)) (hRdiag p) hR
      (fun y hy u => hRrad (p, y) hy u) (fun y => D (p, y)) hD (hDdiag p)
      (B 0) F (hBgerm p) hsource₀ ρ (hn p)
  have htrace (p : M) : positiveGaussianTraceCoefficient s B p 1 -
      negativeGaussianTraceCoefficient s B p 1 = 0 := by
    apply gaussianTraceCoefficient_sub_eq_zero_of_scalar s B p 1
      ((laplaceBeltrami I (fun y => (Real.sqrt (D (p, y)))⁻¹) p -
        s.metric.scalarCurvature p / 4 : ℝ) : ℂ)
    simpa only [Complex.coe_smul] using hfirst p
  refine ⟨r, hr, U, χ, hs, ht, hf, hχ, hχi, hn', hi', hphase',
    D, hDsm, hDpos, hDdiag, hDchart, V, hV, hdiagV, hVU, hends, hstable,
    R, hRdiag, hRinv, hRherm, hRact, hRiact, hRplus, hRminus, htime, hRrad, hQ, hcenter,
    hAdiag, hAinv, hAact, hAiact, hApde, hAnonzero, hBgerm, hfirst, htrace, ?_⟩
  intro p
  obtain ⟨P, hcoord, hP, hP₀, hrad, hzero, hjet, hnear, hscalar⟩ := hGauge p
  refine ⟨P, hcoord, hP, hP₀, hrad, hzero, hjet, hnear, hscalar, ?_⟩
  let f := riemannianExp I M p
  let q := fun v => (Real.sqrt (D (p, f v)))⁻¹
  have hf : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞ f 0 :=
    contMDiffAt_riemannianExp ((hn' p).subset_expDomain (hn' p).zero_mem)
  have hf0 : f 0 = p := riemannianExp_zero p
  have hQ := s.spinor_transport_frame_exists_complex p hf.continuousAt
    (hf0.symm ▸ s.smoothFrameLiftCover.mem_cover p) (fun y => R (p, y)) P hcoord
  have hJ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => D (p, y)) p :=
    (hDsm.contMDiffAt (U.isOpen.mem_nhds (hVU (hdiagV p)))).comp p
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hpD : 0 < D (p, p) := by rw [hDdiag p]; norm_num
  have hw : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => (Real.sqrt (D (p, y)))⁻¹) p :=
    ((Real.contDiffAt_sqrt hpD.ne').contMDiffAt.comp p hJ).inv₀
      (Real.sqrt_pos.mpr hpD).ne'
  have hq : ContDiffAt ℝ ∞ q 0 :=
    contMDiffAt_iff_contDiffAt.mp ((show ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y => (Real.sqrt (D (p, y)))⁻¹) (f 0) by
        simpa only [hf0] using hw).comp 0 hf)
  have hq0 : q 0 = 1 := by simp only [q, hf0, hDdiag p, Real.sqrt_one, inv_one]
  have hSource : sourceGaugeExtension p P (fun y => F (p, y)) q := by
    refine source_gauge_extension p (hn' p)
      (hV.preimage (continuous_const.prodMk continuous_id)) (hdiagV p)
      (fun y => R (p, y)) (fun y hy u => hRplus (p, y) hy u)
      (fun y hy u => hRminus (p, y) hy u) P hcoord hP hzero hjet
      (hnear.mono fun v hv X => by
        obtain ⟨C, hC, _, _, htr, hstr⟩ := hv X
        exact ⟨C, hC, htr, hstr⟩)
      (hW.preimage (continuous_const.prodMk continuous_id)) (hdiag p)
      (fun y => B 0 (p, y)) (fun y => F (p, y)) ?_ ?_
      (fun v => (Real.sqrt (D (p, riemannianExp I M p v)))⁻¹) ?_ hscalar
    · intro u
      exact hBsm.comp
        ((contMDiff_const (c := (⟨p, u⟩ : TotalSpace S s.spinorCore.Fiber))).prodMk
          contMDiff_id).contMDiffOn (fun y hy => hy)
    · intro y hy u
      have hu := hsource (p, y) hy u
      dsimp +instances only [consumerSpinorNorm, consumerSpinorRealSpace] at hu ⊢
      convert (sameFun := false) hu
    · have hJ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => D (p, y)) p :=
        (((hDsm.contMDiffAt (U.isOpen.mem_nhds (hVU (hdiagV p)))).comp p
          (contMDiffAt_const.prodMk contMDiffAt_id))).of_le (by simp)
      have hpD : 0 < D (p, p) := by rw [hDdiag p]; norm_num
      have hw : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => (Real.sqrt (D (p, y)))⁻¹) p :=
        ((Real.contDiffAt_sqrt hpD.ne').contMDiffAt.comp p hJ).inv₀
          (Real.sqrt_pos.mpr hpD).ne'
      have hexp : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I 2 (riemannianExp I M p) 0 :=
        (contMDiffAt_riemannianExp ((hn' p).subset_expDomain (hn' p).zero_mem)).of_le (by simp)
      have hcomp := (show ContMDiffAt I 𝓘(ℝ, ℝ) 2
        (fun y => (Real.sqrt (D (p, y)))⁻¹) (riemannianExp I M p 0) by
          simpa only [riemannianExp_zero] using hw).comp 0 hexp
      exact contMDiffAt_iff_contDiffAt.mp hcomp
  have hFirst : firstRecurrenceGauge p P (fun y => B 1 (p, y))
      (fun y => F (p, y)) q := by
    refine first_recurrence_gauge p (hn' p) (hn p)
      (hW.preimage (continuous_const.prodMk continuous_id)) (hdiag p)
      (fun y => B 0 (p, y)) (fun y => B 1 (p, y)) (fun y => F (p, y)) ?_ ?_ ?_ ?_ ?_
      P hP (hQ.mono fun v hv => by obtain ⟨Q, hQv, _⟩ := hv; exact ⟨Q, hQv⟩)
      q hq (by rw [hq0]; norm_num) hrad hscalar
    · intro u
      exact hBsm.comp
        ((contMDiff_const (c := (⟨p, u⟩ : TotalSpace S s.spinorCore.Fiber))).prodMk
          contMDiff_id).contMDiffOn (fun y hy => hy)
    · intro u
      exact hB1sm.comp
        ((contMDiff_const (c := (⟨p, u⟩ : TotalSpace S s.spinorCore.Fiber))).prodMk
          contMDiff_id).contMDiffOn (fun y hy => hy)
    · intro u
      have hs := hFsm.comp
        ((contMDiff_const (c := (⟨p, u⟩ : TotalSpace S s.spinorCore.Fiber))).prodMk
          contMDiff_id).contMDiffOn (fun y hy => hy)
      exact hs.contMDiffAt
        ((hW.preimage (continuous_const.prodMk continuous_id)).mem_nhds (hdiag p))
    · intro y hy u
      exact hlead (p, y) hy u
    · intro y hy u
      exact hfirstTransport (p, y) hy u
  have hFixed := fixed_frame_gauge_extension p (hn' p) hW (hdiag p) (B 0) hBsm P hP
  refine ⟨hSource, hFixed, ?_⟩
  exact first_curvature_gauge p P (fun y => B 1 (p, y)) (fun y => F (p, y)) q
    (hq.of_le (by simp)) hq0 hSource
    (fun i => ⟨((hFixed.1 i).1).of_le (by simp), (hFixed.1 i).2⟩) hFirst



private abbrev secondCoefficientTrace
    (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2) : Prop :=
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ p : M, LinearMap.trace ℂ (s.spinorCore.Fiber p)
      ((Matrix.toLin' chirality).comp (B 2 (p, p)).toLinearMap) =
        (1 / 12 : ℝ) • ∑ j : Fin 4, ∑ i : Fin 4,
          LinearMap.trace ℂ (s.spinorCore.Fiber p)
            ((Matrix.toLin' chirality).comp
              ((s.complexSpinConnectionCurvature p
                (s.smoothFrameLiftCover.frameColumn p j p)
                (s.smoothFrameLiftCover.frameColumn p i p)).comp
                  (s.complexSpinConnectionCurvature p
                    (s.smoothFrameLiftCover.frameColumn p j p)
                    (s.smoothFrameLiftCover.frameColumn p i p))).toLinearMap)

omit [CompactSpace M] [Nonempty M] in
private theorem second_coefficient_trace (c : s.SmoothFrameLiftCover) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ ρ : ℝ, (∀ p : M, IsNormalDomain I M p (Metric.ball 0 (8 * ρ))) →
    ∀ W : Set (M × M), IsOpen W → (∀ p, (p, p) ∈ W) →
    ∀ B F : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
      (∀ p, B 0 (p, p) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber p)) →
      (∀ q, B 2 q = spinorRadialTransportIntegral s ρ 1 (B 0) (F 1) q) →
      (∀ p, ∀ u : s.spinorCore.Fiber p, F 1 (p, p) u =
        rawBundleConnLap s.metric s.spinConnection (fun y => B 1 (p, y) u) p -
          s.spinCurvatureEndomorphism p (B 1 (p, p) u)) →
      ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : TotalSpace S s.spinorCore.Fiber × M =>
          (⟨z.2, B 1 (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
            {z | (z.1.proj, z.2) ∈ W} →
      leadingCurvatureGauge c B (F 0) → secondCoefficientTrace B := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro ρ hn W hW hdiag B F hB0 hrec hsource hBsm hg
  obtain ⟨_, _, _, _, _, _, _, _, _, hnG, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGauge⟩ := hg
  intro p
  obtain ⟨P, _, hP, hP0, _, hzero, hjet, _, _, _, _, hFirst⟩ := hGauge p
  obtain ⟨C, T, hC, _, hCreal, _, _, _, _, _, _, hφ0, _, hφ2⟩ := hFirst
  have hBs (u : s.spinorCore.Fiber p) : ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2
      (fun y => (⟨y, B 1 (p, y) u⟩ : TotalSpace S s.spinorCore.Fiber)) p := by
    have hWp : IsOpen {y : M | (p, y) ∈ W} :=
      hW.preimage (continuous_const.prodMk continuous_id)
    have hh : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, B 1 (p, y) u⟩ : TotalSpace S s.spinorCore.Fiber)) {y | (p, y) ∈ W} :=
      hBsm.comp
        ((contMDiff_const (c := (⟨p, u⟩ : TotalSpace S s.spinorCore.Fiber))).prodMk
          contMDiff_id).contMDiffOn (fun y hy => hy)
    exact (hh.contMDiffAt (hWp.mem_nhds (hdiag p))).of_le (by simp)
  have hF : ∀ u : s.spinorCore.Fiber p, F 1 (p, p) u =
      rawBundleConnLap s.metric s.spinConnection (fun y => B 1 (p, y) u) p -
        s.spinCurvatureEndomorphism p (B 1 (p, p) u) := hsource p
  have hs := s.spinor_source_chirality_trace_normal_center p (hnG p)
    s.smoothFrameLiftCover p (s.smoothFrameLiftCover.mem_cover p)
    (fun y => B 1 (p, y)) (fun y => F 1 (p, y)) hBs hF P (hP.of_le (by simp)) hP0
    hzero hjet C (hC.of_le (by simp)) hCreal
  dsimp only at hs
  let φ := fun v => Matrix.trace (chirality * LinearMap.toMatrix' (C v).toLinearMap)
  have hz : φ 0 = 0 := hφ0
  have hs0 : LinearMap.trace ℂ (s.spinorCore.Fiber p)
      ((Matrix.toLin' chirality).comp (F 1 (p, p)).toLinearMap) =
        ∑ i : Fin 4, fderiv ℝ (fun v => fderiv ℝ φ v
          (s.smoothFrameLiftCover.frameColumn p i p)) 0
            (s.smoothFrameLiftCover.frameColumn p i p) := by
    refine hs.trans ?_
    change _ - (s.metric.scalarCurvature p / 4) • φ 0 = _
    rw [hz, smul_zero, sub_zero]
  have hs' : LinearMap.trace ℂ (s.spinorCore.Fiber p)
      ((Matrix.toLin' chirality).comp (F 1 (p, p)).toLinearMap) =
        (1 / 6 : ℝ) • ∑ j : Fin 4, ∑ i : Fin 4,
          LinearMap.trace ℂ (s.spinorCore.Fiber p)
            ((Matrix.toLin' chirality).comp
              ((s.complexSpinConnectionCurvature p
                (s.smoothFrameLiftCover.frameColumn p j p)
                (s.smoothFrameLiftCover.frameColumn p i p)).comp
                  (s.complexSpinConnectionCurvature p
                    (s.smoothFrameLiftCover.frameColumn p j p)
                    (s.smoothFrameLiftCover.frameColumn p i p))).toLinearMap) := by
    refine hs0.trans ?_
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact hφ2 (s.smoothFrameLiftCover.frameColumn p j p)
  have hb2 := (hrec (p, p)).trans
    (spinorRadialTransportIntegral_diag s ρ 1 (B 0) (F 1) p (hB0 p) (hn p))
  let ℓ : (s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber p) →L[ℝ] ℂ :=
    ((TauCeti.traceCLM ℂ (s.spinorCore.Fiber p)).comp
      (ContinuousLinearMap.compL ℂ _ _ _
        (Matrix.toLin' chirality).toContinuousLinearMap)).restrictScalars ℝ
  have ht := congrArg ℓ hb2
  rw [map_smul] at ht
  change ℓ (B 2 (p, p)) = (1 / 12 : ℝ) • _
  change ℓ (F 1 (p, p)) = _ at hs'
  rw [ht, hs', smul_smul]
  congr 1
  norm_num


private abbrev tangentSecondCoefficientTrace
    (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2) : Prop :=
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ p : M,
    let e := (s.frameProjection
      (⟨p, (1 : spinGroup (TauCeti.realCliffordForm 4 0))⟩ : s.TotalSpace)).frame
    let A := fun r t : Fin 4 => LinearMap.toMatrix' (e.symm.toLinearMap.comp
      ((s.tangentMetricConnection.curvatureTensor p
        (s.smoothFrameLiftCover.frameColumn p r p)
        (s.smoothFrameLiftCover.frameColumn p t p)).comp e.toLinearMap))
    LinearMap.trace ℂ (s.spinorCore.Fiber p)
      ((Matrix.toLin' chirality).comp (B 2 (p, p)).toLinearMap) =
        (((-1 / 48 : ℝ) * ∑ r : Fin 4, ∑ t : Fin 4,
          ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
            A r t i j * A r t k l *
              Matrix.det ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single l 1] : ℝ) : ℂ)

omit [I.Boundaryless] [CompactSpace M] [Nonempty M] in
private theorem tangent_second_coefficient_trace
    (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (hB : secondCoefficientTrace B) : tangentSecondCoefficientTrace B := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  intro p
  let e := (s.frameProjection
    (⟨p, (1 : spinGroup (TauCeti.realCliffordForm 4 0))⟩ : s.TotalSpace)).frame
  let A := fun r t : Fin 4 => LinearMap.toMatrix' (e.symm.toLinearMap.comp
    ((s.tangentMetricConnection.curvatureTensor p
      (s.smoothFrameLiftCover.frameColumn p r p)
      (s.smoothFrameLiftCover.frameColumn p t p)).comp e.toLinearMap))
  let K := fun r t : Fin 4 => ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
    A r t i j * A r t k l *
      Matrix.det ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single l 1]
  have htr (r t : Fin 4) : LinearMap.trace ℂ (s.spinorCore.Fiber p)
      ((Matrix.toLin' chirality).comp
        ((s.complexSpinConnectionCurvature p
          (s.smoothFrameLiftCover.frameColumn p r p)
          (s.smoothFrameLiftCover.frameColumn p t p)).comp
            (s.complexSpinConnectionCurvature p
              (s.smoothFrameLiftCover.frameColumn p r p)
              (s.smoothFrameLiftCover.frameColumn p t p))).toLinearMap) =
        (((-1 / 4 : ℝ) * K r t : ℝ) : ℂ) :=
    s.chirality_trace_complexSpinConnectionCurvature_mul p
      (s.smoothFrameLiftCover.frameColumn p r p) (s.smoothFrameLiftCover.frameColumn p t p)
      (s.smoothFrameLiftCover.frameColumn p r p) (s.smoothFrameLiftCover.frameColumn p t p)
  refine (hB p).trans ?_
  change (1 / 12 : ℝ) • _ = (((-1 / 48 : ℝ) * ∑ r : Fin 4, ∑ t : Fin 4, K r t : ℝ) : ℂ)
  calc
    _ = (1 / 12 : ℝ) • ∑ r : Fin 4, ∑ t : Fin 4, (((-1 / 4 : ℝ) * K r t : ℝ) : ℂ) := by
      apply congrArg ((1 / 12 : ℝ) • ·)
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro t _
      exact htr r t
    _ = (1 / 12 : ℝ) • (((-1 / 4 : ℝ) * ∑ r : Fin 4, ∑ t : Fin 4, K r t : ℝ) : ℂ) := by
      simp only [Finset.mul_sum, Complex.ofReal_sum]
    _ = _ := by
      norm_num [Complex.real_smul, Complex.ofReal_mul, ← mul_assoc]


private abbrev frameSecondCoefficientTrace
    (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2) : Prop :=
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ p : M, ∀ e : (TauCeti.realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner p).toBilinForm.toQuadraticMap),
    LinearMap.trace ℂ (s.spinorCore.Fiber p)
      ((Matrix.toLin' chirality).comp (B 2 (p, p)).toLinearMap) =
        (1 / 12 : ℝ) • ∑ i : Fin 4, ∑ j : Fin 4,
          LinearMap.trace ℂ (s.spinorCore.Fiber p)
            ((Matrix.toLin' chirality).comp
              ((s.complexSpinConnectionCurvature p (e (Pi.single i 1)) (e (Pi.single j 1))).comp
                (s.complexSpinConnectionCurvature p (e (Pi.single i 1))
                  (e (Pi.single j 1)))).toLinearMap)

omit [I.Boundaryless] [CompactSpace M] [Nonempty M] in
private theorem frame_second_coefficient_trace
    (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (hB : secondCoefficientTrace B) : frameSecondCoefficientTrace B := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  intro p e
  refine (hB p).trans ?_
  exact congrArg ((1 / 12 : ℝ) • ·)
    (s.spin_curvature_square_trace_fixed_frame s.smoothFrameLiftCover p p
      (s.smoothFrameLiftCover.mem_cover p) e)


private abbrev principalTangentSecondCoefficientTrace
    (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2) : Prop :=
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ p : M,
    let e := (s.frameProjection
      (⟨p, (1 : spinGroup (TauCeti.realCliffordForm 4 0))⟩ : s.TotalSpace)).frame
    let A := fun r t : Fin 4 => LinearMap.toMatrix' (e.symm.toLinearMap.comp
      ((s.tangentMetricConnection.curvatureTensor p
        (e (Pi.single r 1))
        (e (Pi.single t 1))).comp e.toLinearMap))
    LinearMap.trace ℂ (s.spinorCore.Fiber p)
      ((Matrix.toLin' chirality).comp (B 2 (p, p)).toLinearMap) =
        (((-1 / 48 : ℝ) * ∑ r : Fin 4, ∑ t : Fin 4,
          ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
            A r t i j * A r t k l *
              Matrix.det ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single l 1] : ℝ) : ℂ)

omit [I.Boundaryless] [CompactSpace M] [Nonempty M] in
private theorem principal_tangent_second_coefficient_trace
    (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (hB : frameSecondCoefficientTrace B) : principalTangentSecondCoefficientTrace B := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  intro p
  let e := (s.frameProjection
    (⟨p, (1 : spinGroup (TauCeti.realCliffordForm 4 0))⟩ : s.TotalSpace)).frame
  let A := fun r t : Fin 4 => LinearMap.toMatrix' (e.symm.toLinearMap.comp
    ((s.tangentMetricConnection.curvatureTensor p
      (e (Pi.single r 1))
      (e (Pi.single t 1))).comp e.toLinearMap))
  let K := fun r t : Fin 4 => ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
    A r t i j * A r t k l *
      Matrix.det ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single l 1]
  have htr (r t : Fin 4) : LinearMap.trace ℂ (s.spinorCore.Fiber p)
      ((Matrix.toLin' chirality).comp
        ((s.complexSpinConnectionCurvature p
          (e (Pi.single r 1))
          (e (Pi.single t 1))).comp
            (s.complexSpinConnectionCurvature p
              (e (Pi.single r 1))
              (e (Pi.single t 1)))).toLinearMap) =
        (((-1 / 4 : ℝ) * K r t : ℝ) : ℂ) :=
    s.chirality_trace_complexSpinConnectionCurvature_mul p
      (e (Pi.single r 1)) (e (Pi.single t 1))
      (e (Pi.single r 1)) (e (Pi.single t 1))
  refine (hB p e).trans ?_
  change (1 / 12 : ℝ) • _ = (((-1 / 48 : ℝ) * ∑ r : Fin 4, ∑ t : Fin 4, K r t : ℝ) : ℂ)
  calc
    _ = (1 / 12 : ℝ) • ∑ r : Fin 4, ∑ t : Fin 4, (((-1 / 4 : ℝ) * K r t : ℝ) : ℂ) := by
      apply congrArg ((1 / 12 : ℝ) • ·)
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro t _
      exact htr r t
    _ = (1 / 12 : ℝ) • (((-1 / 4 : ℝ) * ∑ r : Fin 4, ∑ t : Fin 4, K r t : ℝ) : ℂ) := by
      simp only [Finset.mul_sum, Complex.ofReal_sum]
    _ = _ := by
      norm_num [Complex.real_smul, Complex.ofReal_mul, ← mul_assoc]


private abbrev tangentTraceSecondCoefficient
    (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2) : Prop :=
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ p : M,
    let e := (s.frameProjection
      (⟨p, (1 : spinGroup (TauCeti.realCliffordForm 4 0))⟩ : s.TotalSpace)).frame
    let A := fun r t : Fin 4 => LinearMap.toMatrix' (e.symm.toLinearMap.comp
      ((s.tangentMetricConnection.curvatureTensor p
        (e (Pi.single r 1)) (e (Pi.single t 1))).comp e.toLinearMap))
    LinearMap.trace ℂ (s.spinorCore.Fiber p)
      ((Matrix.toLin' chirality).comp (B 2 (p, p)).toLinearMap) =
        (((1 / 48 : ℝ) * ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
          Matrix.trace (A i j * A k l) *
            Matrix.det ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single l 1] : ℝ) : ℂ)

omit [I.Boundaryless] [CompactSpace M] [Nonempty M] in
private theorem tangent_trace_second_coefficient
    (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (hB : principalTangentSecondCoefficientTrace B) : tangentTraceSecondCoefficient B := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  intro p
  let e := (s.frameProjection
    (⟨p, (1 : spinGroup (TauCeti.realCliffordForm 4 0))⟩ : s.TotalSpace)).frame
  let A := fun r t : Fin 4 => LinearMap.toMatrix' (e.symm.toLinearMap.comp
    ((s.tangentMetricConnection.curvatureTensor p
      (e (Pi.single r 1)) (e (Pi.single t 1))).comp e.toLinearMap))
  let ε : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun i j k l =>
    Matrix.det ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single l 1]
  have hc (i j k l : Fin 4) :
      ∑ r : Fin 4, ∑ t : Fin 4, A r t i j * A r t k l = -Matrix.trace (A i j * A k l) :=
    s.tangentMetricConnection_curvatureMatrix_contraction p e i j k l
  have ht (i j k l : Fin 4) :
      ∑ r : Fin 4, ∑ t : Fin 4, A r t i j * A r t k l * ε i j k l =
        -(Matrix.trace (A i j * A k l) * ε i j k l) := by
    calc
      _ = (∑ r : Fin 4, ∑ t : Fin 4, A r t i j * A r t k l) * ε i j k l := by
        simp only [Finset.sum_mul]
      _ = _ := by rw [hc, neg_mul]
  have hswap := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (rt : Fin 4 × Fin 4) (klij : (Fin 4 × Fin 4) × (Fin 4 × Fin 4)) =>
      A rt.1 rt.2 klij.2.1 klij.2.2 * A rt.1 rt.2 klij.1.1 klij.1.2 *
        ε klij.2.1 klij.2.2 klij.1.1 klij.1.2)
  simp only [Fintype.sum_prod_type] at hswap
  have hsum : ∑ r : Fin 4, ∑ t : Fin 4,
      ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        A r t i j * A r t k l * ε i j k l =
      -(∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        Matrix.trace (A i j * A k l) * ε i j k l) := by
    rw [hswap]
    simp only [ht, Finset.sum_neg_distrib]
  refine (hB p).trans ?_
  change (((-1 / 48 : ℝ) * ∑ r : Fin 4, ∑ t : Fin 4,
    ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
      A r t i j * A r t k l * ε i j k l : ℝ) : ℂ) = _
  rw [hsum]
  apply congrArg (fun z : ℝ => (z : ℂ))
  change (-1 / 48 : ℝ) * -_ = (1 / 48 : ℝ) * _
  ring


private abbrev curvatureWedgeSecondCoefficient
    (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2) : Prop :=
    ∀ p : M,
    let e := (s.frameProjection
      (⟨p, (1 : spinGroup (TauCeti.realCliffordForm 4 0))⟩ : s.TotalSpace)).frame
    LinearMap.trace ℂ (s.spinorCore.Fiber p)
      ((Matrix.toLin' chirality).comp (B 2 (p, p)).toLinearMap) =
        (((1 / 12 : ℝ) * s.tangentCurvatureTraceFourForm p
          (fun i => e (Pi.single i 1)) : ℝ) : ℂ)

omit [I.Boundaryless] [CompactSpace M] [Nonempty M] in
private theorem curvature_wedge_second_coefficient
    (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (hB : tangentTraceSecondCoefficient B) : curvatureWedgeSecondCoefficient B := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  intro p
  let e := (s.frameProjection
    (⟨p, (1 : spinGroup (TauCeti.realCliffordForm 4 0))⟩ : s.TotalSpace)).frame
  let A : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := fun r t =>
    LinearMap.toMatrix' (e.symm.toLinearMap.comp
      ((s.tangentMetricConnection.curvatureTensor p
        (e (Pi.single r 1)) (e (Pi.single t 1))).comp e.toLinearMap))
  let K : ℝ := ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
    Matrix.trace (A i j * A k l) *
      Matrix.det ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single l 1]
  have hform : s.tangentCurvatureTraceFourForm p (fun i => e (Pi.single i 1)) =
      (1 / 4 : ℝ) * K := s.tangentCurvatureTraceFourForm_apply_frame p e
  refine (hB p).trans ?_
  change (((1 / 48 : ℝ) * K : ℝ) : ℂ) = _
  apply congrArg (fun z : ℝ => (z : ℂ))
  calc
    (1 / 48 : ℝ) * K = (1 / 12 : ℝ) * ((1 / 4 : ℝ) * K) := by ring
    _ = (1 / 12 : ℝ) * s.tangentCurvatureTraceFourForm p
        (fun i => e (Pi.single i 1)) := congrArg ((1 / 12 : ℝ) * ·) hform.symm



private abbrev curvatureGaugeEliminator (c : s.SmoothFrameLiftCover)
    (Result : Prop) : Prop :=
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ ρ : ℝ, 0 < ρ → ∀ W : Set (M × M), IsOpen W → (∀ x, (x, x) ∈ W) →
      (∀ x : M, IsNormalDomain I M x (Metric.ball 0 (8 * ρ))) →
      (∀ q ∈ W, q.2 ∈ riemannianExp I M q.1 '' Metric.ball 0 (8 * ρ)) →
      ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : M × M => normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2) W →
      ∀ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
        (∀ᶠ q in 𝓝ˢ (diagonal M), η q = 1) →
        tsupport η ⊆ W → (∀ q, η q ∈ Icc 0 1) →
      ∀ B F : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        ((∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
        (∀ k q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1,
          s.spinConnection (fun y => B k (q.1, y) v) q.2
            (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2) +
          ((k : ℝ) + (laplaceBeltrami I
            (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2 - 4) / 2) • B k q v =
            match k with | 0 => 0 | j + 1 => F j q v) ∧
        (∀ n q, B (n + 1) q = spinorRadialTransportIntegral s ρ n (B 0) (F n) q) ∧
        (∀ n q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1,
          F n q v = rawBundleConnLap s.metric s.spinConnection (fun y => B n (q.1, y) v) q.2 -
            s.spinCurvatureEndomorphism q.2 (B n q v)) ∧
        (∀ n, ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, B n (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
              {z | (z.1.proj, z.2) ∈ W}) ∧
        (∀ n, ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, F n (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
              {z | (z.1.proj, z.2) ∈ W}) ∧
        (∀ N q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1, ∀ t : ℝ, 0 < t →
          let P : ℝ → ∀ z : M, s.spinorCore.Fiber z := bundleGaussianPolynomial 4
            (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)))
            (fun k y => B k (q.1, y) v) N
          deriv (fun r => P r q.2) t -
            (rawBundleConnLap s.metric s.spinConnection (P t) q.2 -
              s.spinCurvatureEndomorphism q.2 (P t q.2)) =
            (-((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) *
              Real.exp (-normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2 / (2 * t))) *
                t ^ N) • F N q v) ∧
        (∀ n, ContMDiff ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, η (z.1.proj, z.2) • B n (z.1.proj, z.2) z.1.2⟩ :
              TotalSpace S s.spinorCore.Fiber))) ∧
        (∀ N t, ContMDiff ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, η (z.1.proj, z.2) • bundleGaussianPolynomial 4
              (normalPhase (I := I) z.1.proj (Metric.ball 0 (8 * ρ)))
              (fun k y => B k (z.1.proj, y) z.1.2) N t z.2⟩ :
                TotalSpace S s.spinorCore.Fiber))) ∧
        (∀ N j : ℕ,
          let L := fun ψ y => rawBundleConnLap s.metric s.spinConnection ψ y -
            s.spinCurvatureEndomorphism y (ψ y)
          let Q := fun (p : TotalSpace S s.spinorCore.Fiber) u y =>
            η (p.proj, y) • bundleGaussianPolynomial 4
              (normalPhase (I := I) p.proj (Metric.ball 0 (8 * ρ)))
              (fun k w => B k (p.proj, w) p.2) N u y
          let R := fun (t : ℝ) (p : TotalSpace S s.spinorCore.Fiber) y =>
            deriv (fun u => Q p u y) t - L (Q p t) y
          ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) (I.prod 𝓘(ℝ, S)) ∞
            (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M =>
              (⟨z.2, ((L^[j]) (R z.1.1 z.1.2)) z.2⟩ : TotalSpace S s.spinorCore.Fiber))
            {z | 0 < z.1.1}) ∧
        graphForcingBound ρ η B ∧
        chiralResidualBound (ζ := ζ) (a := a) (b := b) (ha := ha) (hb := hb) ρ η B ∧
        continuousResidualLifts (ζ := ζ) (a := a) (b := b) (ha := ha) (hb := hb) ρ η B ∧
        residualIterateBound ρ η B) → leadingCurvatureGauge c B (F 0) →
          secondCoefficientTrace B → tangentSecondCoefficientTrace B →
            frameSecondCoefficientTrace B → principalTangentSecondCoefficientTrace B →
              tangentTraceSecondCoefficient B → curvatureWedgeSecondCoefficient B → Result

private abbrev transportFamilyEliminator
    (Result : Prop) : Prop :=
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ ρ : ℝ, 0 < ρ → ∀ W : Set (M × M), IsOpen W → (∀ x, (x, x) ∈ W) →
      (∀ x : M, IsNormalDomain I M x (Metric.ball 0 (8 * ρ))) →
      (∀ q ∈ W, q.2 ∈ riemannianExp I M q.1 '' Metric.ball 0 (8 * ρ)) →
      ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : M × M => normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2) W →
      ∀ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
        (∀ᶠ q in 𝓝ˢ (diagonal M), η q = 1) →
        tsupport η ⊆ W → (∀ q, η q ∈ Icc 0 1) →
      ∀ B F : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        ((∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
        (∀ k q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1,
          s.spinConnection (fun y => B k (q.1, y) v) q.2
            (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2) +
          ((k : ℝ) + (laplaceBeltrami I
            (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2 - 4) / 2) • B k q v =
            match k with | 0 => 0 | j + 1 => F j q v) ∧
        (∀ n q, B (n + 1) q = spinorRadialTransportIntegral s ρ n (B 0) (F n) q) ∧
        (∀ n q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1,
          F n q v = rawBundleConnLap s.metric s.spinConnection (fun y => B n (q.1, y) v) q.2 -
            s.spinCurvatureEndomorphism q.2 (B n q v)) ∧
        (∀ n, ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, B n (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
              {z | (z.1.proj, z.2) ∈ W}) ∧
        (∀ n, ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, F n (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
              {z | (z.1.proj, z.2) ∈ W}) ∧
        (∀ N q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1, ∀ t : ℝ, 0 < t →
          let P : ℝ → ∀ z : M, s.spinorCore.Fiber z := bundleGaussianPolynomial 4
            (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)))
            (fun k y => B k (q.1, y) v) N
          deriv (fun r => P r q.2) t -
            (rawBundleConnLap s.metric s.spinConnection (P t) q.2 -
              s.spinCurvatureEndomorphism q.2 (P t q.2)) =
            (-((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) *
              Real.exp (-normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2 / (2 * t))) *
                t ^ N) • F N q v) ∧
        (∀ n, ContMDiff ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, η (z.1.proj, z.2) • B n (z.1.proj, z.2) z.1.2⟩ :
              TotalSpace S s.spinorCore.Fiber))) ∧
        (∀ N t, ContMDiff ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, η (z.1.proj, z.2) • bundleGaussianPolynomial 4
              (normalPhase (I := I) z.1.proj (Metric.ball 0 (8 * ρ)))
              (fun k y => B k (z.1.proj, y) z.1.2) N t z.2⟩ :
                TotalSpace S s.spinorCore.Fiber))) ∧
        (∀ N j : ℕ,
          let L := fun ψ y => rawBundleConnLap s.metric s.spinConnection ψ y -
            s.spinCurvatureEndomorphism y (ψ y)
          let Q := fun (p : TotalSpace S s.spinorCore.Fiber) u y =>
            η (p.proj, y) • bundleGaussianPolynomial 4
              (normalPhase (I := I) p.proj (Metric.ball 0 (8 * ρ)))
              (fun k w => B k (p.proj, w) p.2) N u y
          let R := fun (t : ℝ) (p : TotalSpace S s.spinorCore.Fiber) y =>
            deriv (fun u => Q p u y) t - L (Q p t) y
          ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) (I.prod 𝓘(ℝ, S)) ∞
            (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M =>
              (⟨z.2, ((L^[j]) (R z.1.1 z.1.2)) z.2⟩ : TotalSpace S s.spinorCore.Fiber))
            {z | 0 < z.1.1}) ∧
        graphForcingBound ρ η B ∧
        chiralResidualBound (ζ := ζ) (a := a) (b := b) (ha := ha) (hb := hb) ρ η B ∧
        continuousResidualLifts (ζ := ζ) (a := a) (b := b) (ha := ha) (hb := hb) ρ η B ∧
        residualIterateBound ρ η B) → Result

private abbrev originalFamilyEliminator
    (Result : Prop) : Prop :=
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ ρ : ℝ, 0 < ρ → ∀ W : Set (M × M), IsOpen W → (∀ x, (x, x) ∈ W) →
      (∀ x : M, IsNormalDomain I M x (Metric.ball 0 (8 * ρ))) →
      (∀ q ∈ W, q.2 ∈ riemannianExp I M q.1 '' Metric.ball 0 (8 * ρ)) →
      ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : M × M => normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2) W →
      ∀ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
        (∀ᶠ q in 𝓝ˢ (diagonal M), η q = 1) →
        tsupport η ⊆ W → (∀ q, η q ∈ Icc 0 1) →
      ∀ B F : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        ((∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
        (∀ n q, B (n + 1) q = spinorRadialTransportIntegral s ρ n (B 0) (F n) q) ∧
        (∀ n q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1,
          F n q v = rawBundleConnLap s.metric s.spinConnection (fun y => B n (q.1, y) v) q.2 -
            s.spinCurvatureEndomorphism q.2 (B n q v)) ∧
        (∀ n, ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, B n (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
              {z | (z.1.proj, z.2) ∈ W}) ∧
        (∀ n, ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, F n (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
              {z | (z.1.proj, z.2) ∈ W}) ∧
        (∀ N q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1, ∀ t : ℝ, 0 < t →
          let P : ℝ → ∀ z : M, s.spinorCore.Fiber z := bundleGaussianPolynomial 4
            (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)))
            (fun k y => B k (q.1, y) v) N
          deriv (fun r => P r q.2) t -
            (rawBundleConnLap s.metric s.spinConnection (P t) q.2 -
              s.spinCurvatureEndomorphism q.2 (P t q.2)) =
            (-((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) *
              Real.exp (-normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2 / (2 * t))) *
                t ^ N) • F N q v) ∧
        (∀ n, ContMDiff ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, η (z.1.proj, z.2) • B n (z.1.proj, z.2) z.1.2⟩ :
              TotalSpace S s.spinorCore.Fiber))) ∧
        (∀ N t, ContMDiff ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, η (z.1.proj, z.2) • bundleGaussianPolynomial 4
              (normalPhase (I := I) z.1.proj (Metric.ball 0 (8 * ρ)))
              (fun k y => B k (z.1.proj, y) z.1.2) N t z.2⟩ :
                TotalSpace S s.spinorCore.Fiber))) ∧
        (∀ N j : ℕ,
          let L := fun ψ y => rawBundleConnLap s.metric s.spinConnection ψ y -
            s.spinCurvatureEndomorphism y (ψ y)
          let Q := fun (p : TotalSpace S s.spinorCore.Fiber) u y =>
            η (p.proj, y) • bundleGaussianPolynomial 4
              (normalPhase (I := I) p.proj (Metric.ball 0 (8 * ρ)))
              (fun k w => B k (p.proj, w) p.2) N u y
          let R := fun (t : ℝ) (p : TotalSpace S s.spinorCore.Fiber) y =>
            deriv (fun u => Q p u y) t - L (Q p t) y
          ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) (I.prod 𝓘(ℝ, S)) ∞
            (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M =>
              (⟨z.2, ((L^[j]) (R z.1.1 z.1.2)) z.2⟩ : TotalSpace S s.spinorCore.Fiber))
            {z | 0 < z.1.1}) ∧
        graphForcingBound ρ η B ∧
        chiralResidualBound (ζ := ζ) (a := a) (b := b) (ha := ha) (hb := hb) ρ η B ∧
        continuousResidualLifts (ζ := ζ) (a := a) (b := b) (ha := ha) (hb := hb) ρ η B ∧
        residualIterateBound ρ η B) → Result

private theorem original_family_consumer (c : s.SmoothFrameLiftCover) {Result : Prop}
    (consume : originalFamilyEliminator
      (ζ := ζ) (a := a) (b := b) (ha := ha) (hb := hb) Result) : Result := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, W, hW, hdiag, hn, hi, hphase, η, hη, hηsupp, hηrange,
    B, F, hB0, hrec, hsource, hBsm, hFsm, hres, hηBsm, hgauss, hjoint,
    hforcing, hH3, hcontinuous, hbound⟩ :=
      exists_spinor_gaussian_parametrix_with_continuous_H3_residual_family ζ a b ha hb c
  have hforcing' : graphForcingBound ρ η B := by
    dsimp +instances only [graphForcingBound, bundleGaussianPolynomial,
      consumerSpinorNorm, consumerSpinorRealSpace] at hforcing ⊢
    convert (sameFun := false) hforcing
  have hbound' : residualIterateBound ρ η B := by
    dsimp +instances only [residualIterateBound, bundleGaussianPolynomial,
      consumerSpinorNorm, consumerSpinorRealSpace] at hbound ⊢
    convert (sameFun := false) hbound
  exact consume ρ hρ W hW hdiag hn hi hphase η hη hηsupp hηrange B F
    ⟨hB0, hrec, hsource, hBsm, hFsm, hres, hηBsm, hgauss, hjoint,
      hforcing', hH3, hcontinuous, hbound'⟩

private theorem transport_family_consumer (c : s.SmoothFrameLiftCover) {Result : Prop}
    (consume : transportFamilyEliminator
      (ζ := ζ) (a := a) (b := b) (ha := ha) (hb := hb) Result) : Result := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  apply original_family_consumer (ζ := ζ) (a := a) (b := b) (ha := ha) (hb := hb) c
  intro ρ hρ W hW hdiag hn hi hphase η hη hηsupp hηrange B F hdata
  obtain ⟨hB0, hrec, hsource, hBsm, hFsm, hres, hηBsm, hgauss, hjoint,
    hforcing, hH3, hcontinuous, hbound⟩ := hdata
  have htransport := spinor_transport_of_gaussian_residuals s ρ hW (fun q _ => hn q.1)
    hi hphase B F hBsm hsource (by norm_num : (0 : ℝ) < 1)
    (fun N q hq v => hres N q hq v 1 (by norm_num))
  exact consume ρ hρ W hW hdiag hn hi hphase η hη hηsupp hηrange B F
    ⟨hB0, htransport, hrec, hsource, hBsm, hFsm, hres, hηBsm, hgauss, hjoint,
      hforcing, hH3, hcontinuous, hbound⟩

private theorem curvature_family_consumer (c : s.SmoothFrameLiftCover) {Result : Prop}
    (consume : curvatureGaugeEliminator
      (ζ := ζ) (a := a) (b := b) (ha := ha) (hb := hb) c Result) : Result := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  apply transport_family_consumer (ζ := ζ) (a := a) (b := b) (ha := ha) (hb := hb) c
  intro ρ hρ W hW hdiag hn hi hphase η hη hηsupp hηrange B F hdata
  have hB0 := hdata.1
  have htransport := hdata.2.1
  have hrec := hdata.2.2.1
  have hsource := hdata.2.2.2.1
  have hBsm := hdata.2.2.2.2.1
  have hfirst : leadingCurvatureGauge c B (F 0) := by
    apply leading_curvature_gauge_consumer c ρ hn W hW hdiag B (F 0)
    · exact hB0
    · exact hBsm 0
    · intro q hq v
      simpa only [Nat.cast_zero, zero_add] using htransport 0 q hq v
    · exact hrec 0
    · intro q hq u
      have hs := hsource 0 q hq u
      dsimp +instances only [consumerSpinorNorm, consumerSpinorRealSpace] at hs ⊢
      convert (sameFun := false) hs
    · exact hBsm 1
    · exact hdata.2.2.2.2.2.1 0
    · intro q hq v
      simpa only [Nat.cast_one] using htransport 1 q hq v
  have hsecond : secondCoefficientTrace B := by
    apply second_coefficient_trace c ρ hn W hW hdiag B F hB0 (hrec 1) ?_ (hBsm 1) hfirst
    intro p u
    have hs := hsource 1 (p, p) (hdiag p) u
    dsimp +instances only [consumerSpinorNorm, consumerSpinorRealSpace] at hs ⊢
    convert (sameFun := false) hs
  have hframe := frame_second_coefficient_trace B hsecond
  have hprincipal := principal_tangent_second_coefficient_trace B hframe
  have htrace := tangent_trace_second_coefficient B hprincipal
  exact consume ρ hρ W hW hdiag hn hi hphase η hη hηsupp hηrange B F hdata hfirst hsecond
    (tangent_second_coefficient_trace B hsecond) hframe
    hprincipal htrace (curvature_wedge_second_coefficient B htrace)

private abbrev kernelRemainderData
    (ρ : ℝ) (η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯)
    (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    : Prop :=
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  (∀ k, Continuous (fun p : TotalSpace S s.spinorCore.Fiber =>
    TotalSpace.mk' S p.proj (B k (p.proj, p.proj) p.2))) ∧
  ∃ r Φ : Param → s.SmoothSpinorL2,
    Continuous r ∧ Continuous Φ ∧
    (∀ q y,
      let Q := fun u z => η (q.2.proj, z) • bundleGaussianPolynomial 4
        (normalPhase (I := I) q.2.proj (Metric.ball 0 (8 * ρ)))
        (fun k w => B k (q.2.proj, w) q.2.2) 6 u z
      s.toSpinorSection (r q) y = deriv (fun u => Q u y) q.1 -
        (rawBundleConnLap s.metric s.spinConnection (Q q.1) y -
          s.spinCurvatureEndomorphism y (Q q.1 y))) ∧
    (∀ q y,
      let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
        s.spinCurvatureEndomorphism z (σ z)
      s.toSpinorSection (Φ q) y = s.toSpinorSection (r q) y -
        (2 : ℝ) • L (s.toSpinorSection (r q)) y + L (L (s.toSpinorSection (r q))) y) ∧
    ∃ Cpos ≥ 0, ∃ Cneg ≥ 0, ∀ p : TotalSpace S s.spinorCore.Fiber,
      (s.spinorHermitianFiber p.proj p.2 p.2).re ≤ 1 →
      let Q := fun u y => η (p.proj, y) • bundleGaussianPolynomial 4
        (normalPhase (I := I) p.proj (Metric.ball 0 (8 * ρ)))
        (fun k w => B k (p.proj, w) p.2) 6 u y
      ∃ f f' : ℝ → s.SmoothSpinorL2,
        (∀ t, 0 < t →
          (∀ y, s.toSpinorSection (f t) y = Q t y) ∧
          (∀ y, s.toSpinorSection (f' t) y = deriv (fun u => Q u y) t) ∧
          HasDerivAt f (f' t) t) ∧
        ∀ T, 0 < T → T ≤ 1 →
          originalEndpointBounds ζ a b ha hb f
            (extendPositiveTime (fun u => Φ (u, p))) Cpos Cneg T ∧
          originalKernelEndpointValues ζ a b ha hb f p T ∧
          originalKernelRemainder ζ a b ha hb f p Cpos Cneg T

private abbrev operatorRemainderData
    (ρ : ℝ) (η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯)
    (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    : Prop :=
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  ∃ Cp ≥ 0, ∃ Cn ≥ 0, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : M,
    let e := fun z : M => normalPhase (I := I) z (Metric.ball 0 (8 * ρ))
    (∀ y,
      ‖positiveGaussianParametrix s e η B 6 t x y -
        positiveDiracHeatKernel s ζ a b ha hb t y x‖ ≤ Cp * t ∧
      ‖negativeGaussianParametrix s e η B 6 t x y -
        negativeDiracHeatKernel s ζ a b ha hb t y x‖ ≤ Cn * t) ∧
    ‖LinearMap.trace ℂ (V₊ x) (positiveGaussianParametrix s e η B 6 t x x).toLinearMap -
      LinearMap.trace ℂ (V₊ x)
        (positiveDiracHeatKernel s ζ a b ha hb t x x).toLinearMap‖ ≤ 2 * (Cp * t) ∧
    ‖LinearMap.trace ℂ (V₋ x) (negativeGaussianParametrix s e η B 6 t x x).toLinearMap -
      LinearMap.trace ℂ (V₋ x)
        (negativeDiracHeatKernel s ζ a b ha hb t x x).toLinearMap‖ ≤ 2 * (Cn * t)

omit [Nonempty M] in
private theorem kernel_for_family (c : s.SmoothFrameLiftCover) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (ρ : ℝ) (W : Set (M × M)), IsOpen W →
      (∀ x : M, IsNormalDomain I M x (Metric.ball 0 (8 * ρ))) →
      (∀ q ∈ W, q.2 ∈ riemannianExp I M q.1 '' Metric.ball 0 (8 * ρ)) →
      ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : M × M => normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2) W →
      ∀ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
        (∀ᶠ q in 𝓝ˢ (diagonal M), η q = 1) → tsupport η ⊆ W →
      ∀ B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        (∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) →
        (∀ n, ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, B n (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
              {z | (z.1.proj, z.2) ∈ W}) →
        (∀ n, ContMDiff ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, η (z.1.proj, z.2) • B n (z.1.proj, z.2) z.1.2⟩ :
              TotalSpace S s.spinorCore.Fiber))) →
        continuousResidualLifts (ζ := ζ) (a := a) (b := b) (ha := ha) (hb := hb) ρ η B →
        residualIterateBound ρ η B →
        (∀ k, Continuous (fun p : TotalSpace S s.spinorCore.Fiber =>
          TotalSpace.mk' S p.proj (B k (p.proj, p.proj) p.2))) ∧
        ∃ r Φ : Param → s.SmoothSpinorL2,
          Continuous r ∧ Continuous Φ ∧
          (∀ q y,
            let Q := fun u z => η (q.2.proj, z) • bundleGaussianPolynomial 4
              (normalPhase (I := I) q.2.proj (Metric.ball 0 (8 * ρ)))
              (fun k w => B k (q.2.proj, w) q.2.2) 6 u z
            s.toSpinorSection (r q) y = deriv (fun u => Q u y) q.1 -
              (rawBundleConnLap s.metric s.spinConnection (Q q.1) y -
                s.spinCurvatureEndomorphism y (Q q.1 y))) ∧
          (∀ q y,
            let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
              s.spinCurvatureEndomorphism z (σ z)
            s.toSpinorSection (Φ q) y = s.toSpinorSection (r q) y -
              (2 : ℝ) • L (s.toSpinorSection (r q)) y + L (L (s.toSpinorSection (r q))) y) ∧
          ∃ Cpos ≥ 0, ∃ Cneg ≥ 0, ∀ p : TotalSpace S s.spinorCore.Fiber,
            (s.spinorHermitianFiber p.proj p.2 p.2).re ≤ 1 →
            let Q := fun u y => η (p.proj, y) • bundleGaussianPolynomial 4
              (normalPhase (I := I) p.proj (Metric.ball 0 (8 * ρ)))
              (fun k w => B k (p.proj, w) p.2) 6 u y
            ∃ f f' : ℝ → s.SmoothSpinorL2,
              (∀ t, 0 < t →
                (∀ y, s.toSpinorSection (f t) y = Q t y) ∧
                (∀ y, s.toSpinorSection (f' t) y = deriv (fun u => Q u y) t) ∧
                HasDerivAt f (f' t) t) ∧
              ∀ T, 0 < T → T ≤ 1 →
                originalEndpointBounds ζ a b ha hb f
                  (extendPositiveTime (fun u => Φ (u, p))) Cpos Cneg T ∧
                originalKernelEndpointValues ζ a b ha hb f p T ∧
                originalKernelRemainder ζ a b ha hb f p Cpos Cneg T := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  intro _ ρ W hW hn hi hphase η hη hηsupp B hB0 hBsm hηBsm hcontinuous hbound
  have hcurves := exists_nativeGaussian_smoothL2_time_family (s := s) ρ hW η hηsupp
    B hBsm hphase
  have hfamily := hcontinuous
  have hbound := hbound
  have bound6 := hbound 6 2 (by norm_num)
  obtain ⟨A, hA, hAn⟩ := bound6
  have family6 := hfamily 6
  obtain ⟨r, Φ, hΦ⟩ := family6
  let L := fun σ y => rawBundleConnLap s.metric s.spinConnection σ y -
    s.spinCurvatureEndomorphism y (σ y)
  let Q := fun (p : TotalSpace S s.spinorCore.Fiber) u y =>
    η (p.proj, y) • bundleGaussianPolynomial 4
      (normalPhase (I := I) p.proj (Metric.ball 0 (8 * ρ)))
      (fun k w => B k (p.proj, w) p.2) 6 u y
  let R := fun (q : Param) y => deriv (fun u => Q q.2 u y) q.1 - L (Q q.2 q.1) y
  have hrval (q : Param) : (s.toSpinorSection (r q) : ∀ y, s.spinorCore.Fiber y) = R q := by
    funext y
    have hy := hΦ.2.2.1 q y
    dsimp +instances only [L, Q, R, bundleGaussianPolynomial, consumerSpinorNorm,
      consumerSpinorRealSpace] at hy ⊢
    convert (sameFun := false) hy
  let G := Real.sqrt (64 * A * (s.metricVolume univ).toReal)
  have hgraphNorm (q : Param) (hp : (s.spinorHermitianFiber q.2.proj q.2.2 q.2.2).re ≤ 1)
      (ht : (q.1 : ℝ) ≤ 1) : ‖s.spinorL2Embedding (Φ q)‖ ≤ G := by
    apply norm_smoothSpinorL2_graph_forcing_of_iterate_bound
      (r q) (Φ q) (hΦ.2.2.2.1 q) A
    intro y j hj
    have he := hAn q.2.proj y q.2.2 hp q.1 ⟨q.1.property, ht⟩ j hj
    dsimp only
    rw [hrval q]
    dsimp +instances only [L, Q, R, bundleGaussianPolynomial, consumerSpinorNorm,
      consumerSpinorRealSpace] at he ⊢
    convert (sameFun := false) he
  have hηdiag (x : M) : η (x, x) = 1 :=
    (hη.filter_mono (nhds_le_nhdsSet (show (x, x) ∈ diagonal M from rfl))).self_of_nhds
  have hBdiag (k : ℕ) : Continuous (fun p : TotalSpace S s.spinorCore.Fiber =>
      TotalSpace.mk' S p.proj (B k (p.proj, p.proj) p.2)) := by
    have hc := (hηBsm k).continuous.comp
      (continuous_id.prodMk (FiberBundle.continuous_proj S s.spinorCore.Fiber))
    simpa only [Function.comp_def, id_eq, hηdiag, one_smul] using! hc
  refine ⟨hBdiag, r, Φ, hΦ.1, hΦ.2.1,
    (fun q y => congrFun (hrval q) y), hΦ.2.2.2.1,
    positiveEndpointConstant ζ a b ha hb * G,
    mul_nonneg (exists_positiveDiracBackwardHeatH3_endpoint_integral_bound
      s ζ a b ha hb).choose_spec.1 (Real.sqrt_nonneg _),
    negativeEndpointConstant ζ a b ha hb * G,
    mul_nonneg (exists_negativeDiracBackwardHeatH3_endpoint_integral_bound
      s ζ a b ha hb).choose_spec.1 (Real.sqrt_nonneg _), ?_⟩
  intro p hp
  have curves6 := hcurves 6 p
  obtain ⟨f, f', hf⟩ := curves6
  refine ⟨f, f', (fun t ht => ⟨(hf t ht).1, (hf t ht).2.1, (hf t ht).2.2.1⟩), ?_⟩
  have hend : ∀ T, 0 < T → T ≤ 1 →
      originalEndpointBounds ζ a b ha hb f (extendPositiveTime (fun u => Φ (u, p)))
        (positiveEndpointConstant ζ a b ha hb * G)
        (negativeEndpointConstant ζ a b ha hb * G) T := by
    refine endpointBounds_from_values (s := s) ζ a b ha hb (Q p) f f'
      (fun u => r (u, p)) (fun u => Φ (u, p)) G (Real.sqrt_nonneg _) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      have hv := hf t ht
      dsimp +instances only [Q, bundleGaussianPolynomial, consumerSpinorNorm,
        consumerSpinorRealSpace] at hv ⊢
      exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
    · intro t ht y
      simpa only [R, L] using! congrFun (hrval (⟨t, ht⟩, p)) y
    · intro u y
      exact hΦ.2.2.2.1 (u, p) y
    · exact hΦ.2.1.comp (continuous_id.prodMk continuous_const)
    · intro u hu
      exact hgraphNorm (u, p) hp hu
  have hpair : ∀ σ : ∀ y, s.spinorCore.Fiber y,
      Continuous (fun y => TotalSpace.mk' S y (σ y)) →
      Tendsto (fun t : ℝ => ∫ y, s.spinorHermitianFiber y (σ y)
        (s.toSpinorSection (f t) y) ∂s.metricVolume)
        (𝓝[>] 0) (𝓝 (s.spinorHermitianFiber p.proj (σ p.proj) p.2)) := by
    intro σ hσ
    have h := tendsto_integral_nativeGaussian_pairing c ρ W hn hi
      η hη hηsupp B hB0
      (fun n => (hηBsm n).continuous) 6 p.proj p.2 σ hσ
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y =>
      congrArg (s.spinorHermitianFiber y (σ y)) ((hf t ht).1 y).symm)
  intro T hT hT1
  have hbnds := hend T hT hT1
  exact ⟨hbnds, kernelBounds_from_endpoints ζ a b ha hb f
    (extendPositiveTime (fun u => Φ (u, p))) p hT
    (positiveEndpointConstant ζ a b ha hb * G)
    (negativeEndpointConstant ζ a b ha hb * G) hpair hbnds⟩

omit [Nonempty M] in
private theorem operator_of_kernel
    (ρ : ℝ) (η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯)
    (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (hkernel : kernelRemainderData (ζ := ζ) (a := a) (b := b) (ha := ha) (hb := hb) ρ η B) :
    (∀ k, Continuous (fun p : TotalSpace S s.spinorCore.Fiber =>
      TotalSpace.mk' S p.proj (B k (p.proj, p.proj) p.2))) ∧
    operatorRemainderData (ζ := ζ) (a := a) (b := b) (ha := ha) (hb := hb) ρ η B := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨hBc, r, Φ, _, _, _, _, Cp, hCp, Cn, hCn, hall⟩ := hkernel
  refine ⟨hBc, ?_⟩
  let Ep := positiveRemainderConstant ζ a b ha hb
  let En := negativeRemainderConstant ζ a b ha hb
  have hEp : 0 ≤ Ep := (exists_positiveDiracEndpoint_remainder_bound s ζ a b ha hb).choose_spec.1
  have hEn : 0 ≤ En := (exists_negativeDiracEndpoint_remainder_bound s ζ a b ha hb).choose_spec.1
  refine ⟨Ep * Cp, mul_nonneg hEp hCp,
    En * Cn, mul_nonneg hEn hCn, ?_⟩
  intro t ht ht1 x
  let e := fun z : M => normalPhase (I := I) z (Metric.ball 0 (8 * ρ))
  have hfull (v : s.spinorCore.Fiber x) (hv : (s.spinorHermitianFiber x v v).re ≤ 1) (y : M) :
      ‖positiveNativeSpinorProjection s y
        (η (x, y) • bundleGaussianPolynomial (V := s.spinorCore.Fiber) 4 (e x)
          (fun k z => B k (x, z) v) 6 t y) -
        positiveDiracHeatKernel s ζ a b ha hb t y x (positiveNativeSpinorProjection s x v)‖ ≤
          (Ep * Cp) * t ∧
      ‖negativeNativeSpinorProjection s y
        (η (x, y) • bundleGaussianPolynomial (V := s.spinorCore.Fiber) 4 (e x)
          (fun k z => B k (x, z) v) 6 t y) -
        negativeDiracHeatKernel s ζ a b ha hb t y x (negativeNativeSpinorProjection s x v)‖ ≤
          (En * Cn) * t := by
    have curves := hall (⟨x, v⟩ : TotalSpace S s.spinorCore.Fiber) hv
    obtain ⟨f, f', hf, hT⟩ := curves
    have hrem := (hT t ht ht1).2.2 y
    have hval := (hf t ht).1 y
    simpa only [hval] using! hrem
  have hop (y : M) :
      ‖positiveGaussianParametrix s e η B 6 t x y -
        positiveDiracHeatKernel s ζ a b ha hb t y x‖ ≤ (Ep * Cp) * t ∧
      ‖negativeGaussianParametrix s e η B 6 t x y -
        negativeDiracHeatKernel s ζ a b ha hb t y x‖ ≤ (En * Cn) * t :=
    ⟨norm_positiveGaussianParametrix_sub_le s e η B 6 t x y _ _
      (mul_nonneg (mul_nonneg hEp hCp) ht.le) (fun v hv => (hfull v hv y).1),
     norm_negativeGaussianParametrix_sub_le s e η B 6 t x y _ _
      (mul_nonneg (mul_nonneg hEn hCn) ht.le) (fun v hv => (hfull v hv y).2)⟩
  exact ⟨hop,
    norm_trace_positiveGaussianParametrix_sub_le s e η B 6 t x _ _ (hop x).1,
    norm_trace_negativeGaussianParametrix_sub_le s e η B 6 t x _ _ (hop x).2⟩

omit [Nonempty M] in
private theorem index_of_operator :
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  ∀ (ρ : ℝ) (η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯)
    (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2),
    (∀ x : M, IsNormalDomain I M x (Metric.ball 0 (8 * ρ))) →
    (∀ᶠ q in 𝓝ˢ (diagonal M), η q = 1) →
    (∀ k, Continuous (fun p : TotalSpace S s.spinorCore.Fiber =>
      TotalSpace.mk' S p.proj (B k (p.proj, p.proj) p.2))) →
    operatorRemainderData (ζ := ζ) (a := a) (b := b)
      (ha := ha) (hb := hb) ρ η B →
        (∀ k, Integrable (fun x => (LinearMap.trace ℂ (s.spinorCore.Fiber x)
          ((Matrix.toLin' chirality).comp (B k (x, x)).toLinearMap)).re) s.metricVolume) ∧
        (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) =
          (4 * Real.pi) ^ (-2 : ℝ) *
            ∫ x, (LinearMap.trace ℂ (s.spinorCore.Fiber x)
              ((Matrix.toLin' chirality).comp (B 2 (x, x)).toLinearMap)).re ∂s.metricVolume := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  intro _ ρ η B hn hη hBc hoperator
  obtain ⟨Cp, hCp, Cn, hCn, hall⟩ := hoperator
  let e := fun z : M => normalPhase (I := I) z (Metric.ball 0 (8 * ρ))
  have hηdiag (x : M) : η (x, x) = 1 :=
    (hη.filter_mono (nhds_le_nhdsSet (show (x, x) ∈ diagonal M from rfl))).self_of_nhds
  have he (x : M) : e x x = 0 := normalPhase_self (hn x)
  have hbnd (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (x : M) :
      ‖LinearMap.trace ℂ (V₊ x) (positiveDiracHeatKernel s ζ a b ha hb t x x).toLinearMap -
        (((4 * Real.pi * t) ^ (-2 : ℝ) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range 7, (t ^ k : ℝ) • positiveGaussianTraceCoefficient s B x k‖ ≤
          (2 * Cp) * t ∧
      ‖LinearMap.trace ℂ (V₋ x) (negativeDiracHeatKernel s ζ a b ha hb t x x).toLinearMap -
        (((4 * Real.pi * t) ^ (-2 : ℝ) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range 7, (t ^ k : ℝ) • negativeGaussianTraceCoefficient s B x k‖ ≤
          (2 * Cn) * t := by
    have htr := (hall t ht ht1 x).2
    have hp := congrArg (fun z : ℂ => ‖z - LinearMap.trace ℂ (V₊ x)
      (positiveDiracHeatKernel s ζ a b ha hb t x x).toLinearMap‖)
      (positiveGaussianParametrix_trace_diagonal s e η B 6 t x (he x) (hηdiag x))
    have hn' := congrArg (fun z : ℂ => ‖z - LinearMap.trace ℂ (V₋ x)
      (negativeDiracHeatKernel s ζ a b ha hb t x x).toLinearMap‖)
      (negativeGaussianParametrix_trace_diagonal s e η B 6 t x (he x) (hηdiag x))
    constructor
    · rw [norm_sub_rev]
      exact (hp.symm.le.trans htr.1).trans_eq (by ring)
    · rw [norm_sub_rev]
      exact (hn'.symm.le.trans htr.2).trans_eq (by ring)
  let Cp' := 2 * Cp
  let Cn' := 2 * Cn
  have hp (k : ℕ) := integrable_positiveGaussianTraceCoefficient s B k (hBc k)
  have hn' (k : ℕ) := integrable_negativeGaussianTraceCoefficient s B k (hBc k)
  let V := (s.metricVolume univ).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hglobal (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
      ‖(∫ x, (LinearMap.trace ℂ (V₊ x)
          (positiveDiracHeatKernel s ζ a b ha hb t x x).toLinearMap).re ∂s.metricVolume) -
        (4 * Real.pi * t) ^ (-2 : ℝ) * ∑ k ∈ Finset.range 7,
          t ^ k * ∫ x, (positiveGaussianTraceCoefficient s B x k).re ∂s.metricVolume‖ ≤
            (Cp' * V) * t ∧
      ‖(∫ x, (LinearMap.trace ℂ (V₋ x)
          (negativeDiracHeatKernel s ζ a b ha hb t x x).toLinearMap).re ∂s.metricVolume) -
        (4 * Real.pi * t) ^ (-2 : ℝ) * ∑ k ∈ Finset.range 7,
          t ^ k * ∫ x, (negativeGaussianTraceCoefficient s B x k).re ∂s.metricVolume‖ ≤
            (Cn' * V) * t := by
    constructor
    · have h := norm_integral_positiveDiracHeatKernel_sub_polynomial_le s ζ a b ha hb B 6 ht
        (Cp' * t) (fun k _ => hp k) (fun x => (hbnd t ht ht1 x).1)
      exact h.trans_eq (by dsimp [V]; ring)
    · have h := norm_integral_negativeDiracHeatKernel_sub_polynomial_le s ζ a b ha hb B 6 ht
        (Cn' * t) (fun k _ => hn' k) (fun x => (hbnd t ht ht1 x).2)
      exact h.trans_eq (by dsimp [V]; ring)
  have hcoeff := diracIndex_coefficients_of_integratedGaussianRemainder s ζ a b ha hb B 4
    (Cp' * V) (Cn' * V) (fun k _ => ⟨hp k, hn' k⟩) hglobal
  have htr (k : ℕ) (x : M) :
      (LinearMap.trace ℂ (s.spinorCore.Fiber x)
        ((Matrix.toLin' chirality).comp (B k (x, x)).toLinearMap)).re =
      (positiveGaussianTraceCoefficient s B x k).re -
        (negativeGaussianTraceCoefficient s B x k).re := by
    rw [← gaussianTraceCoefficient_sub_eq_chirality_trace s B x k]
    rfl
  simp_rw [← htr] at hcoeff
  refine ⟨?_, hcoeff.2.2⟩
  intro k
  have h := (hp k).re.sub (hn' k).re
  exact h.congr (Filter.Eventually.of_forall (fun x => (htr k x).symm))

omit [Nonempty M] in
private theorem index_for_family (c : s.SmoothFrameLiftCover) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (ρ : ℝ) (W : Set (M × M)), IsOpen W →
      (∀ x : M, IsNormalDomain I M x (Metric.ball 0 (8 * ρ))) →
      (∀ q ∈ W, q.2 ∈ riemannianExp I M q.1 '' Metric.ball 0 (8 * ρ)) →
      ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : M × M => normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2) W →
      ∀ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
        (∀ᶠ q in 𝓝ˢ (diagonal M), η q = 1) → tsupport η ⊆ W →
      ∀ B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        (∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) →
        (∀ n, ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, B n (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
              {z | (z.1.proj, z.2) ∈ W}) →
        (∀ n, ContMDiff ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, η (z.1.proj, z.2) • B n (z.1.proj, z.2) z.1.2⟩ :
              TotalSpace S s.spinorCore.Fiber))) →
        continuousResidualLifts (ζ := ζ) (a := a) (b := b) (ha := ha) (hb := hb) ρ η B →
        residualIterateBound ρ η B →
        (∀ k, Integrable (fun x => (LinearMap.trace ℂ (s.spinorCore.Fiber x)
          ((Matrix.toLin' chirality).comp (B k (x, x)).toLinearMap)).re) s.metricVolume) ∧
        (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) =
          (4 * Real.pi) ^ (-2 : ℝ) *
            ∫ x, (LinearMap.trace ℂ (s.spinorCore.Fiber x)
              ((Matrix.toLin' chirality).comp (B 2 (x, x)).toLinearMap)).re ∂s.metricVolume := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  intro _ ρ W hW hn hi hphase η hη hηsupp B hB0 hBsm hηBsm hcontinuous hbound
  have hk := kernel_for_family ζ a b ha hb c
    ρ W hW hn hi hphase η hη hηsupp B hB0 hBsm hηBsm hcontinuous hbound
  obtain ⟨hBc, hop⟩ := operator_of_kernel ζ a b ha hb ρ η B hk
  exact index_of_operator ζ a b ha hb ρ η B hn hη hBc hop

omit [Fintype J] in
include ζ a b ha hb in
private theorem curvature_integral_with_partition [Finite J] :
    let κ : M → ℝ := fun p =>
      let e := (s.frameProjection
        (⟨p, (1 : spinGroup (TauCeti.realCliffordForm 4 0))⟩ : s.TotalSpace)).frame
      s.tangentCurvatureTraceFourForm p (fun i => e (Pi.single i 1))
    Integrable κ s.metricVolume ∧
      (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) =
        ((4 * Real.pi) ^ (-2 : ℝ) / 12) * ∫ p, κ p ∂s.metricVolume := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  let κ : M → ℝ := fun p =>
    let e := (s.frameProjection
      (⟨p, (1 : spinGroup (TauCeti.realCliffordForm 4 0))⟩ : s.TotalSpace)).frame
    s.tangentCurvatureTraceFourForm p (fun i => e (Pi.single i 1))
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  apply curvature_family_consumer (ζ := ζ) (a := a) (b := b) (ha := ha) (hb := hb)
    s.smoothFrameLiftCover
  intro ρ _ W hW _ hn hi hphase η hη hηsupp _ B F hdata _ _ _ _ _ _ hwedge
  obtain ⟨hB0, _, _, _, hBsm, _, _, hηBsm, _, _, _, _, hcontinuous, hbound⟩ := hdata
  obtain ⟨hBi, hindex⟩ := index_for_family ζ a b ha hb s.smoothFrameLiftCover
    ρ W hW hn hi hphase η hη hηsupp B hB0 hBsm hηBsm hcontinuous hbound
  let T : M → ℝ := fun p => (LinearMap.trace ℂ (s.spinorCore.Fiber p)
    ((Matrix.toLin' chirality).comp (B 2 (p, p)).toLinearMap)).re
  have htrace (p : M) : T p = (1 / 12 : ℝ) * κ p := by
    exact congrArg Complex.re (hwedge p)
  have hκ : Integrable κ s.metricVolume := by
    have h := (hBi 2).const_mul (12 : ℝ)
    apply h.congr
    apply Filter.Eventually.of_forall
    intro p
    change (12 : ℝ) * T p = κ p
    rw [htrace p]
    ring
  refine ⟨hκ, ?_⟩
  calc
    (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) =
        (4 * Real.pi) ^ (-2 : ℝ) * ∫ p, (1 / 12 : ℝ) * κ p ∂s.metricVolume := by
      refine hindex.trans (congrArg ((4 * Real.pi) ^ (-2 : ℝ) * ·) ?_)
      exact integral_congr_ae (Filter.Eventually.of_forall htrace)
    _ = ((4 * Real.pi) ^ (-2 : ℝ) / 12) * ∫ p, κ p ∂s.metricVolume := by
      rw [integral_const_mul]
      ring

private theorem curvature_integral_data :
    let κ : M → ℝ := fun p =>
      let e := (s.frameProjection
        (⟨p, (1 : spinGroup (TauCeti.realCliffordForm 4 0))⟩ : s.TotalSpace)).frame
      s.tangentCurvatureTraceFourForm p (fun i => e (Pi.single i 1))
    Integrable κ s.metricVolume ∧
      (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) =
        ((4 * Real.pi) ^ (-2 : ℝ) / 12) * ∫ p, κ p ∂s.metricVolume := by
  classical
  let U (x : M) : Set M := (chartAt H x).source ∩ s.smoothFrameLiftCover.cover x
  have hU (x : M) : IsOpen (U x) :=
    (chartAt H x).open_source.inter (s.smoothFrameLiftCover.cover x).isOpen
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ => mem_iUnion_of_mem x
      (show x ∈ U x from ⟨mem_chart_source H x, s.smoothFrameLiftCover.mem_cover x⟩))
  have hcover : (univ : Set M) ⊆ ⋃ x : t, U x.val := by
    intro x hx
    obtain ⟨y, hy⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hyt, hxy⟩ := mem_iUnion.mp hy
    exact mem_iUnion_of_mem ⟨y, hyt⟩ hxy
  obtain ⟨ζ, hζ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun x : t => U x.val) (fun x => hU x.val) hcover
  exact curvature_integral_with_partition ζ (fun x : t => x.val) (fun x : t => x.val)
    (fun j x hx => (hζ j hx).1) (fun j x hx => (hζ j hx).2)

/-- The original positive chiral Dirac index equals the integral of the genuine
trace wedge of the original tangent curvature. The frame is the oriented metric frame
of the original tangent Spin lift. All partition and parametrix choices are internal. -/
theorem positiveSpinorH1Dirac_index_eq_curvature_integral :
    (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) =
      (1 / (192 * Real.pi ^ 2)) * ∫ p,
        let e := (s.frameProjection
          (⟨p, (1 : spinGroup (TauCeti.realCliffordForm 4 0))⟩ : s.TotalSpace)).frame
        s.tangentCurvatureTraceFourForm p (fun i => e (Pi.single i 1)) ∂s.metricVolume := by
  have hfactor : (4 * Real.pi) ^ (-2 : ℝ) / 12 = 1 / (192 * Real.pi ^ 2) := by
    simp only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat, mul_pow,
      mul_inv_rev, div_eq_mul_inv]
    norm_num
    ring
  rw [← hfactor]
  exact (curvature_integral_data (s := s)).2

end Smoothability.SpinSpinCCompatibility
