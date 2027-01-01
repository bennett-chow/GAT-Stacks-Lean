import Continuation.DiracSupertraceAlgebra.All
import Continuation.DiracIndexCoefficient.All
import Continuation.DiracTraceContinuity.All
import Continuation.DiracDiagonalParametrix.All
import Continuation.DiracParametrixOperator.All
import Continuation.DiracEndpointKernel.All
import Continuation.DiracNativeApproximation.NativePairing
import Continuation.DiracResidualContinuity.All
import Continuation.DiracChiralForcing.GaussianTimeFamily
import Continuation.DiracDuhamelEndpoints.All
import Continuation.DiracResidualHeat.GraphBound

/-! The same native Gaussian has original H3 endpoint limits, pointwise kernel identification
and Duhamel integrals,
with one bound before every unit source spinor and every total time in (0,1]. -/

noncomputable section

open Bundle Filter Set MeasureTheory IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology NNReal

namespace Smoothability.SpinSpinCCompatibility
open PositiveCliffordQuaternionic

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


private theorem nativeGaussian_kernelRemainder_data (c : s.SmoothFrameLiftCover) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, (∀ x : M, IsNormalDomain I M x (Metric.ball 0 (8 * ρ))) ∧
      ∃ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
      (∀ᶠ q in 𝓝ˢ (diagonal M), η q = 1) ∧
      ∃ B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        (∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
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
  refine (exists_spinor_gaussian_parametrix_with_continuous_H3_residual_family
    ζ a b ha hb c).elim ?_
  intro ρ hρ
  refine hρ.2.elim ?_
  intro W hW
  refine hW.2.2.2.2.2.elim ?_
  intro η hη
  refine hη.2.2.2.elim ?_
  intro B hB
  refine hB.elim ?_
  intro F hF
  have hcurves := exists_nativeGaussian_smoothL2_time_family (s := s) ρ hW.1 η hη.2.1
    B hF.2.2.2.1 hW.2.2.2.2.1
  have hfamily := hF.2.2.2.2.2.2.2.2.2.2.2.1
  have hbound := hF.2.2.2.2.2.2.2.2.2.2.2.2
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
  have hn (q : Param) (hp : (s.spinorHermitianFiber q.2.proj q.2.2 q.2.2).re ≤ 1)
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
    (hη.1.filter_mono (nhds_le_nhdsSet (show (x, x) ∈ diagonal M from rfl))).self_of_nhds
  have hBdiag (k : ℕ) : Continuous (fun p : TotalSpace S s.spinorCore.Fiber =>
      TotalSpace.mk' S p.proj (B k (p.proj, p.proj) p.2)) := by
    have hc := (hF.2.2.2.2.2.2.1 k).continuous.comp
      (continuous_id.prodMk (FiberBundle.continuous_proj S s.spinorCore.Fiber))
    simpa only [Function.comp_def, id_eq, hηdiag, one_smul] using! hc
  refine ⟨ρ, hρ.1, hW.2.2.1, η, hη.1, B, hF.1, hBdiag, r, Φ, hΦ.1, hΦ.2.1,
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
      exact hn (u, p) hp hu
  have hpair : ∀ σ : ∀ y, s.spinorCore.Fiber y,
      Continuous (fun y => TotalSpace.mk' S y (σ y)) →
      Tendsto (fun t : ℝ => ∫ y, s.spinorHermitianFiber y (σ y)
        (s.toSpinorSection (f t) y) ∂s.metricVolume)
        (𝓝[>] 0) (𝓝 (s.spinorHermitianFiber p.proj (σ p.proj) p.2)) := by
    intro σ hσ
    have h := tendsto_integral_nativeGaussian_pairing c ρ W hW.2.2.1 hW.2.2.2.1
      η hη.1 hη.2.1 B hF.1
      (fun n => (hF.2.2.2.2.2.2.1 n).continuous) 6 p.proj p.2 σ hσ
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

private theorem nativeGaussian_operatorRemainder_data (c : s.SmoothFrameLiftCover) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, (∀ x : M, IsNormalDomain I M x (Metric.ball 0 (8 * ρ))) ∧
      ∃ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
      (∀ᶠ q in 𝓝ˢ (diagonal M), η q = 1) ∧
      ∃ B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        (∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
        (∀ k, Continuous (fun p : TotalSpace S s.spinorCore.Fiber =>
          TotalSpace.mk' S p.proj (B k (p.proj, p.proj) p.2))) ∧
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
              (negativeDiracHeatKernel s ζ a b ha hb t x x).toLinearMap‖ ≤ 2 * (Cn * t) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  have data := nativeGaussian_kernelRemainder_data ζ a b ha hb c
  obtain ⟨ρ, hρ, hn, η, hη, B, hB, hBc, r, Φ, _, _, _, _, Cp, hCp, Cn, hCn, hall⟩ := data
  let Ep := positiveRemainderConstant ζ a b ha hb
  let En := negativeRemainderConstant ζ a b ha hb
  have hEp : 0 ≤ Ep := (exists_positiveDiracEndpoint_remainder_bound s ζ a b ha hb).choose_spec.1
  have hEn : 0 ≤ En := (exists_negativeDiracEndpoint_remainder_bound s ζ a b ha hb).choose_spec.1
  refine ⟨ρ, hρ, hn, η, hη, B, hB, hBc, Ep * Cp, mul_nonneg hEp hCp,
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


private theorem nativeGaussian_diagonal_data (c : s.SmoothFrameLiftCover) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, (∀ x : M, IsNormalDomain I M x (Metric.ball 0 (8 * ρ))) ∧
      ∃ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
      (∀ᶠ q in 𝓝ˢ (diagonal M), η q = 1) ∧
      ∃ B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        (∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
        (∀ k, Continuous (fun p : TotalSpace S s.spinorCore.Fiber =>
          TotalSpace.mk' S p.proj (B k (p.proj, p.proj) p.2))) ∧
        (∀ x, positiveGaussianTraceCoefficient s B x 0 -
          negativeGaussianTraceCoefficient s B x 0 = 0) ∧
        ∃ Cp ≥ 0, ∃ Cn ≥ 0,
          (∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : M,
            ‖LinearMap.trace ℂ (V₊ x) (positiveDiracHeatKernel s ζ a b ha hb t x x).toLinearMap -
              (((4 * Real.pi * t) ^ (-2 : ℝ) : ℝ) : ℂ) *
                ∑ k ∈ Finset.range 7, (t ^ k : ℝ) • positiveGaussianTraceCoefficient s B x k‖ ≤
                Cp * t ∧
            ‖LinearMap.trace ℂ (V₋ x) (negativeDiracHeatKernel s ζ a b ha hb t x x).toLinearMap -
              (((4 * Real.pi * t) ^ (-2 : ℝ) : ℝ) : ℂ) *
                ∑ k ∈ Finset.range 7, (t ^ k : ℝ) • negativeGaussianTraceCoefficient s B x k‖ ≤
                Cn * t) ∧
          (∀ x : M,
            Tendsto (fun t : ℝ => (t ^ 2 : ℝ) • LinearMap.trace ℂ (V₊ x)
              (positiveDiracHeatKernel s ζ a b ha hb t x x).toLinearMap) (𝓝[>] 0)
              (𝓝 ((((4 * Real.pi) ^ (-2 : ℝ) : ℝ) : ℂ) * 2)) ∧
            Tendsto (fun t : ℝ => (t ^ 2 : ℝ) • LinearMap.trace ℂ (V₋ x)
              (negativeDiracHeatKernel s ζ a b ha hb t x x).toLinearMap) (𝓝[>] 0)
              (𝓝 ((((4 * Real.pi) ^ (-2 : ℝ) : ℝ) : ℂ) * 2))) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  have data := nativeGaussian_operatorRemainder_data ζ a b ha hb c
  obtain ⟨ρ, hρ, hn, η, hη, B, hB, hBc, Cp, hCp, Cn, hCn, hall⟩ := data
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
  refine ⟨ρ, hρ, hn, η, hη, B, hB, hBc, (fun x => gaussianTraceCoefficient_zero_sub s B x (hB x)),
    2 * Cp, mul_nonneg (by norm_num) hCp, 2 * Cn, mul_nonneg (by norm_num) hCn, hbnd, ?_⟩
  intro x
  constructor
  · have hlim := GaussianFourier.tendsto_sq_smul_of_gaussian4_remainder
      (positiveGaussianTraceCoefficient s B x) 6
      (fun t => LinearMap.trace ℂ (V₊ x)
        (positiveDiracHeatKernel s ζ a b ha hb t x x).toLinearMap)
      (2 * Cp) (fun t ht ht1 => (hbnd t ht ht1 x).1)
    simpa only [positiveGaussianTraceCoefficient_zero s B x (hB x)] using hlim
  · have hlim := GaussianFourier.tendsto_sq_smul_of_gaussian4_remainder
      (negativeGaussianTraceCoefficient s B x) 6
      (fun t => LinearMap.trace ℂ (V₋ x)
        (negativeDiracHeatKernel s ζ a b ha hb t x x).toLinearMap)
      (2 * Cn) (fun t ht ht1 => (hbnd t ht ht1 x).2)
    simpa only [negativeGaussianTraceCoefficient_zero s B x (hB x)] using hlim


example (c : s.SmoothFrameLiftCover) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, (∀ x : M, IsNormalDomain I M x (Metric.ball 0 (8 * ρ))) ∧
      ∃ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
      (∀ᶠ q in 𝓝ˢ (diagonal M), η q = 1) ∧
      ∃ B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        (∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
        (∀ k,
          Continuous (fun x => positiveGaussianTraceCoefficient s B x k) ∧
          Continuous (fun x => negativeGaussianTraceCoefficient s B x k) ∧
          Integrable (fun x => positiveGaussianTraceCoefficient s B x k) s.metricVolume ∧
          Integrable (fun x => negativeGaussianTraceCoefficient s B x k) s.metricVolume) ∧
        ((∫ x, (LinearMap.trace ℂ (s.spinorCore.Fiber x)
          ((Matrix.toLin' chirality).comp (B 0 (x, x)).toLinearMap)).re ∂s.metricVolume) = 0 ∧
        (∫ x, (LinearMap.trace ℂ (s.spinorCore.Fiber x)
          ((Matrix.toLin' chirality).comp (B 1 (x, x)).toLinearMap)).re ∂s.metricVolume) = 0 ∧
        (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) =
          (4 * Real.pi) ^ (-2 : ℝ) *
            ∫ x, (LinearMap.trace ℂ (s.spinorCore.Fiber x)
              ((Matrix.toLin' chirality).comp (B 2 (x, x)).toLinearMap)).re ∂s.metricVolume) ∧
        ∃ Cp ≥ 0, ∃ Cn ≥ 0, ∀ t : ℝ, 0 < t → t ≤ 1 →
          ‖(∫ x, (LinearMap.trace ℂ (V₊ x)
              (positiveDiracHeatKernel s ζ a b ha hb t x x).toLinearMap).re ∂s.metricVolume) -
            (4 * Real.pi * t) ^ (-2 : ℝ) * ∑ k ∈ Finset.range 7,
              t ^ k * ∫ x, (positiveGaussianTraceCoefficient s B x k).re ∂s.metricVolume‖ ≤
                Cp * t ∧
          ‖(∫ x, (LinearMap.trace ℂ (V₋ x)
              (negativeDiracHeatKernel s ζ a b ha hb t x x).toLinearMap).re ∂s.metricVolume) -
            (4 * Real.pi * t) ^ (-2 : ℝ) * ∑ k ∈ Finset.range 7,
              t ^ k * ∫ x, (negativeGaussianTraceCoefficient s B x k).re ∂s.metricVolume‖ ≤
                Cn * t := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  have data := nativeGaussian_diagonal_data ζ a b ha hb c
  obtain ⟨ρ, hρ, hn, η, hη, B, hB, hBc, _, Cp, hCp, Cn, hCn, hbnd, _⟩ := data
  have hp (k : ℕ) := integrable_positiveGaussianTraceCoefficient s B k (hBc k)
  have hn' (k : ℕ) := integrable_negativeGaussianTraceCoefficient s B k (hBc k)
  let V := (s.metricVolume univ).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hglobal (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
      ‖(∫ x, (LinearMap.trace ℂ (V₊ x)
          (positiveDiracHeatKernel s ζ a b ha hb t x x).toLinearMap).re ∂s.metricVolume) -
        (4 * Real.pi * t) ^ (-2 : ℝ) * ∑ k ∈ Finset.range 7,
          t ^ k * ∫ x, (positiveGaussianTraceCoefficient s B x k).re ∂s.metricVolume‖ ≤
            (Cp * V) * t ∧
      ‖(∫ x, (LinearMap.trace ℂ (V₋ x)
          (negativeDiracHeatKernel s ζ a b ha hb t x x).toLinearMap).re ∂s.metricVolume) -
        (4 * Real.pi * t) ^ (-2 : ℝ) * ∑ k ∈ Finset.range 7,
          t ^ k * ∫ x, (negativeGaussianTraceCoefficient s B x k).re ∂s.metricVolume‖ ≤
            (Cn * V) * t := by
    constructor
    · have h := norm_integral_positiveDiracHeatKernel_sub_polynomial_le s ζ a b ha hb B 6 ht
        (Cp * t) (fun k _ => hp k) (fun x => (hbnd t ht ht1 x).1)
      exact h.trans_eq (by dsimp [V]; ring)
    · have h := norm_integral_negativeDiracHeatKernel_sub_polynomial_le s ζ a b ha hb B 6 ht
        (Cn * t) (fun k _ => hn' k) (fun x => (hbnd t ht ht1 x).2)
      exact h.trans_eq (by dsimp [V]; ring)
  have hcoeff := diracIndex_coefficients_of_integratedGaussianRemainder s ζ a b ha hb B 4
    (Cp * V) (Cn * V) (fun k _ => ⟨hp k, hn' k⟩) hglobal
  have htr (k : ℕ) (x : M) :
      (LinearMap.trace ℂ (s.spinorCore.Fiber x)
        ((Matrix.toLin' chirality).comp (B k (x, x)).toLinearMap)).re =
      (positiveGaussianTraceCoefficient s B x k).re -
        (negativeGaussianTraceCoefficient s B x k).re := by
    rw [← gaussianTraceCoefficient_sub_eq_chirality_trace s B x k]
    rfl
  simp_rw [← htr] at hcoeff
  exact ⟨ρ, hρ, hn, η, hη, B, hB, (fun k =>
    ⟨continuous_positiveGaussianTraceCoefficient s B k (hBc k),
      continuous_negativeGaussianTraceCoefficient s B k (hBc k), hp k, hn' k⟩), hcoeff,
    Cp * V, mul_nonneg hCp hV, Cn * V, mul_nonneg hCn hV, hglobal⟩

example (x : M) (v w : TangentSpace I x) :
    let Γ : s.spinorCore.Fiber x →ₗ[ℂ] s.spinorCore.Fiber x := Matrix.toLin' chirality
    let C := s.tangentCliffordFiber x
    LinearMap.trace ℂ (s.spinorCore.Fiber x) (Γ.comp ((C v).comp (C w))) = 0 :=
  s.trace_chirality_tangentClifford_two x v w

example (x : M) (v : Fin 4 → TangentSpace I x) :
    let Γ : s.spinorCore.Fiber x →ₗ[ℂ] s.spinorCore.Fiber x := Matrix.toLin' chirality
    let C := s.tangentCliffordFiber x
    let e := (s.frameProjection
      (⟨x, (1 : spinGroup (TauCeti.realCliffordForm 4 0))⟩ : s.TotalSpace)).frame
    LinearMap.trace ℂ (s.spinorCore.Fiber x)
      (Γ.comp ((C (v 0)).comp ((C (v 1)).comp ((C (v 2)).comp (C (v 3)))))) =
        -4 * ((Matrix.det (fun i => e.symm (v i)) : ℝ) : ℂ) :=
  s.trace_chirality_tangentClifford_four x v

end Smoothability.SpinSpinCCompatibility
