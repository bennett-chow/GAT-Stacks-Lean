import Continuation.DiracEndpointKernel.LiftedSeries
import Continuation.DiracEndpointKernel.PolynomialSeries
import Continuation.DiracSpectralEndpoint.ActualPositiveEndpoint
import Continuation.DiracHeatKernel.ActualPositiveKernel
import Continuation.DiracSpectralEndpoint.FiberPairing
import Continuation.DiracNativeApproximation.All
import Continuation.DiracHeatKernelAction.HermitianPairing
import Continuation.DiracHeatKernel.ActualPositiveModes
import Continuation.DiracH3Continuity.ActualPositiveContinuity
import Continuation.DiracResidualContinuity.ChiralContinuity

/-! Recover the original H3 endpoint and its actual spectral kernel values. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology IndexTheory.Index.ComplexSmoothSections
namespace Smoothability.SpinSpinCCompatibility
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
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance nativeH3EvaluationBorel : MeasurableSpace M := borel M
private local instance nativeH3EvaluationBorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionH1
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete

local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "W₊" => HermitianSectionH3.H3 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "W₋" => HermitianSectionH3.H3 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb

private local instance positiveFiberComplete (x : M) : CompleteSpace (V₊ x) := by
  let : FiniteDimensional ℂ (V₊ x) :=
    VectorBundle.finiteDimensional ℂ Spin4.positiveSpinors V₊ x
  exact FiniteDimensional.complete ℂ (V₊ x)

private local instance positiveH3NormedAddCommGroup : NormedAddCommGroup W₊ := inferInstance
private local instance positiveH3SeminormedAddCommGroup : SeminormedAddCommGroup W₊ :=
  (positiveH3NormedAddCommGroup s ρ a b ha hb).toSeminormedAddCommGroup

private local instance positiveH3BoundedSMul : IsBoundedSMul ℂ W₊ :=
  @NormedSpace.toIsBoundedSMul ℂ W₊ _
    (positiveH3SeminormedAddCommGroup s ρ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)

local notation "j₃" => HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "S" => Fin 4 → ℂ
private abbrev consumerSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
attribute [local instance] consumerSpinorNorm
private abbrev consumerSpinorRealSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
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


private local instance positiveH3AddCommGroup : AddCommGroup W₊ :=
  (positiveH3NormedAddCommGroup s ρ a b ha hb).toAddCommGroup
private local instance positiveH3AddCommMonoid : AddCommMonoid W₊ :=
  (positiveH3AddCommGroup s ρ a b ha hb).toAddCommMonoid
private local instance positiveH3TopologicalSpace : TopologicalSpace W₊ :=
  (positiveH3NormedAddCommGroup s ρ a b ha hb).toMetricSpace.toUniformSpace.toTopologicalSpace

private local instance positiveH3ComplexNormedSpace : NormedSpace ℂ W₊ :=
  HermitianSectionH3.originalNormedSpace (F := Spin4.positiveSpinors) (V := V₊)
    I s.metric ρ a b ha hb
private local instance positiveH3ComplexModule : Module ℂ W₊ :=
  (positiveH3ComplexNormedSpace s ρ a b ha hb).toModule
private local instance positiveH3ComplexSMul : SMul ℂ W₊ :=
  (positiveH3ComplexModule s ρ a b ha hb).toSMul
private local instance positiveH3ComplexContinuousSMul : ContinuousSMul ℂ W₊ :=
  IsBoundedSMul.continuousSMul
private local instance positiveH3Complete :
    @CompleteSpace W₊
      (positiveH3NormedAddCommGroup s ρ a b ha hb).toMetricSpace.toUniformSpace := by
  let : CompleteSpace Spin4.positiveSpinors := FiniteDimensional.complete ℂ Spin4.positiveSpinors
  exact HermitianSectionH3.h3Complete (F := Spin4.positiveSpinors) (V := V₊)
    I s.metric ρ a b ha hb

private theorem positiveModeH3_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : positiveDiracEnergyMode s ρ a b ha hb,
      ‖positiveDiracEnergyModeH3 s ρ a b ha hb j‖ ≤
        B * (positiveDiracEnergyRate s ρ a b ha hb j + 1) ^ 2 := by
  refine (positiveDiracEnergyResolventSqH3 s ρ a b ha hb).bound.elim ?_
  intro B hB
  refine ⟨B, hB.1.le, ?_⟩
  intro j
  have hn : ‖(((positiveDiracEnergyRate s ρ a b ha hb j + 1) ^ 2 : ℝ) : ℂ) •
      positiveDiracEnergyEigenbasis s ρ a b ha hb j‖ =
      (positiveDiracEnergyRate s ρ a b ha hb j + 1) ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      (positiveDiracEnergyEigenbasis s ρ a b ha hb).orthonormal.norm_eq_one, mul_one]
  exact (hB.2 _).trans_eq (congrArg (fun z : ℝ => B * z) hn)

private theorem positiveEndpoint_summable {t : ℝ} (ht : 0 < t) (x : M) (v : V₊ x) :
    Summable (fun j : positiveDiracEnergyMode s ρ a b ha hb =>
      ((Real.exp (-positiveDiracEnergyRate s ρ a b ha hb j * t) : ℂ) *
        inner ℂ (positiveDiracEnergyModeSection s ρ a b ha hb j x) v) •
          positiveDiracEnergyModeH3 s ρ a b ha hb j) := by
  refine (positiveDiracEnergyModeSection_bound s ρ a b ha hb).elim ?_
  intro A hA
  refine (positiveModeH3_bound s ρ a b ha hb).elim ?_
  intro B hB
  have hn := IndexTheory.SpinCIndex.summable_norm_heat_inner_modes (F := V₊ x) (W := W₊)
    (positiveDiracEnergyRate s ρ a b ha hb) (positiveDiracEnergyRate_nonneg s ρ a b ha hb)
    (fun j => positiveDiracEnergyModeSection s ρ a b ha hb j x)
    (positiveDiracEnergyModeH3 s ρ a b ha hb) v A B hA.1 2 2
    (fun j => hA.2 j x) hB.2 ht
    (positiveDiracHeat_summable s ρ a b ha hb (half_pos ht))
  exact hn.of_norm

/-- The exact source-mode coefficients recover the original H3 endpoint by an absolutely
convergent series in its original norm. -/
theorem positiveDiracEndpoint_hasSum_modes {t : ℝ} (ht : 0 < t)
    (x : M) (v : V₊ x) (w : W₊)
    (hw : ∀ j : positiveDiracEnergyMode s ρ a b ha hb,
      (positiveDiracEnergyEigenbasis s ρ a b ha hb).repr (j₃ w) j =
        (Real.exp (-positiveDiracEnergyRate s ρ a b ha hb j * t) : ℂ) *
          inner ℂ (positiveDiracEnergyModeSection s ρ a b ha hb j x) v) :
    HasSum (fun j : positiveDiracEnergyMode s ρ a b ha hb =>
      ((Real.exp (-positiveDiracEnergyRate s ρ a b ha hb j * t) : ℂ) *
        inner ℂ (positiveDiracEnergyModeSection s ρ a b ha hb j x) v) •
          positiveDiracEnergyModeH3 s ρ a b ha hb j) w := by
  let c : positiveDiracEnergyMode s ρ a b ha hb → ℂ := fun j =>
    (Real.exp (-positiveDiracEnergyRate s ρ a b ha hb j * t) : ℂ) *
      inner ℂ (positiveDiracEnergyModeSection s ρ a b ha hb j x) v
  have hs : Summable (fun j => c j • positiveDiracEnergyModeH3 s ρ a b ha hb j) :=
    positiveEndpoint_summable s ρ a b ha hb ht x v
  have h := @HilbertBasis.hasSum_lifted_modes
    (positiveDiracEnergyMode s ρ a b ha hb) (Spin4.PositiveL2Space Cₛ s.metric) W₊
    _ _ (positiveH3NormedAddCommGroup s ρ a b ha hb)
    (positiveH3ComplexNormedSpace s ρ a b ha hb)
    (positiveDiracEnergyEigenbasis s ρ a b ha hb)
    j₃ (positiveDonorH3Inclusion_injective s ρ a b ha hb)
    (positiveDiracEnergyModeH3 s ρ a b ha hb)
    (positiveDiracEnergyModeH3_inclusion s ρ a b ha hb) c hs w hw
  exact h

/-- Evaluating the original H3 endpoint gives the unchanged original spectral heat kernel,
with target and source fibers in their original order. -/
theorem positiveDiracEndpoint_evaluation_eq_kernel {t : ℝ} (ht : 0 < t)
    (x : M) (v : V₊ x) (w : W₊)
    (hw : ∀ j : positiveDiracEnergyMode s ρ a b ha hb,
      (positiveDiracEnergyEigenbasis s ρ a b ha hb).repr (j₃ w) j =
        (Real.exp (-positiveDiracEnergyRate s ρ a b ha hb j * t) : ℂ) *
          inner ℂ (positiveDiracEnergyModeSection s ρ a b ha hb j x) v) (y : M) :
    positiveNativeH3Evaluation s ρ a b ha hb y w =
      positiveDiracHeatKernel s ρ a b ha hb t y x v := by
  let c : positiveDiracEnergyMode s ρ a b ha hb → ℂ := fun j =>
    (Real.exp (-positiveDiracEnergyRate s ρ a b ha hb j * t) : ℂ) *
      inner ℂ (positiveDiracEnergyModeSection s ρ a b ha hb j x) v
  have hs : Summable (fun j => c j • positiveDiracEnergyModeH3 s ρ a b ha hb j) :=
    positiveEndpoint_summable s ρ a b ha hb ht x v
  have he := @HilbertBasis.hasSum_evaluated_lifted_modes
    (positiveDiracEnergyMode s ρ a b ha hb) (Spin4.PositiveL2Space Cₛ s.metric) W₊
    _ _ (positiveH3NormedAddCommGroup s ρ a b ha hb)
    (positiveH3ComplexNormedSpace s ρ a b ha hb) (V₊ y) _ _
    (positiveDiracEnergyEigenbasis s ρ a b ha hb)
    j₃ (positiveDonorH3Inclusion_injective s ρ a b ha hb)
    (positiveDiracEnergyModeH3 s ρ a b ha hb)
    (positiveDiracEnergyModeH3_inclusion s ρ a b ha hb) c hs w hw
    (positiveNativeH3Evaluation s ρ a b ha hb y)
  have hk := (positiveDiracHeatKernel_hasSum s ρ a b ha hb ht y x).mapL
    (ContinuousLinearMap.apply ℂ (V₊ y) v)
  have hterm (j : positiveDiracEnergyMode s ρ a b ha hb) :
      c j • positiveDiracEnergyModeSection s ρ a b ha hb j y =
      (Real.exp (-t * positiveDiracEnergyRate s ρ a b ha hb j) •
        InnerProductSpace.rankOne ℂ (positiveDiracEnergyModeSection s ρ a b ha hb j y)
          (positiveDiracEnergyModeSection s ρ a b ha hb j x)) v := by
    change ((Real.exp (-positiveDiracEnergyRate s ρ a b ha hb j * t) : ℂ) *
      inner ℂ (positiveDiracEnergyModeSection s ρ a b ha hb j x) v) •
        positiveDiracEnergyModeSection s ρ a b ha hb j y = _
    rw [smul_apply, InnerProductSpace.rankOne_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    rw [show -positiveDiracEnergyRate s ρ a b ha hb j * t =
      -t * positiveDiracEnergyRate s ρ a b ha hb j by ring]
    rfl
  exact (he.congr_fun (fun j => (hterm j).symm)).unique hk

/-- The genuine lower backward-heat endpoint evaluates to the original kernel applied to
the original chiral source projection. -/
theorem positiveDiracBackwardHeatH3_lower_evaluation
    (ψ : ℝ → s.SmoothSpinorL2) (x : M) (v : s.spinorCore.Fiber x)
    (hψ : ∀ ζ : ∀ y, s.spinorCore.Fiber y,
      Continuous (fun y => TotalSpace.mk' S y (ζ y)) →
      Tendsto (fun t : ℝ => ∫ y, s.spinorHermitianFiber y (ζ y)
        (s.toSpinorSection (ψ t) y) ∂s.metricVolume)
        (𝓝[>] 0) (𝓝 (s.spinorHermitianFiber x (ζ x) v)))
    {T : ℝ} (hT : 0 < T) (w : W₊)
    (hw : Tendsto (positiveDiracBackwardHeatH3 s ρ a b ha hb T
      (fun t => positiveNativeSmoothL2ToChiralL2 s (ψ t))) (𝓝[>] 0) (𝓝 w)) (y : M) :
    positiveNativeH3Evaluation s ρ a b ha hb y w =
      positiveDiracHeatKernel s ρ a b ha hb T y x (positiveNativeSpinorProjection s x v) :=
  positiveDiracEndpoint_evaluation_eq_kernel s ρ a b ha hb hT x
    (positiveNativeSpinorProjection s x v) w
    (positiveDiracBackwardHeatH3_lower_repr s ρ a b ha hb ψ x v hψ hT w hw) y

end Smoothability.SpinSpinCCompatibility
