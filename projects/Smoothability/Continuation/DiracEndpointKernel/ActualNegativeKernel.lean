import Continuation.DiracEndpointKernel.LiftedSeries
import Continuation.DiracEndpointKernel.PolynomialSeries
import Continuation.DiracSpectralEndpoint.ActualNegativeEndpoint
import Continuation.DiracHeatKernel.ActualNegativeKernel
import Continuation.DiracSpectralEndpoint.FiberPairing
import Continuation.DiracNativeApproximation.All
import Continuation.DiracHeatKernelAction.HermitianPairing
import Continuation.DiracHeatKernel.ActualNegativeModes
import Continuation.DiracH3Continuity.ActualNegativeContinuity
import Continuation.DiracResidualContinuity.ChiralContinuity

/-! Recover the original H3 endpoint and its actual spectral kernel values. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology IndexTheory.Index.ComplexSmoothSections
namespace Smoothability.SpinSpinCCompatibility
attribute [local instance] energyResolventCompatibility_negative_norm
  energyResolventCompatibility_negative_inner energyResolventCompatibility_negative_real
  energyResolventCompatibility_positive_norm energyResolventCompatibility_positive_inner
  energyResolventCompatibility_positive_real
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
attribute [local instance] negativeEnergyH1Inner negativeEnergyL2Inner
  negativeEnergyTargetInner negativeEnergyH1Complete
  positiveEnergyH1Inner positiveEnergyL2Inner positiveEnergyTargetInner positiveEnergyH1Complete

local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "W₋" => HermitianSectionH3.H3 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "W₊" => HermitianSectionH3.H3 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb

private local instance negativeFiberComplete (x : M) : CompleteSpace (V₋ x) := by
  let : FiniteDimensional ℂ (V₋ x) :=
    VectorBundle.finiteDimensional ℂ Spin4.negativeSpinors V₋ x
  exact FiniteDimensional.complete ℂ (V₋ x)

private local instance negativeH3NormedAddCommGroup : NormedAddCommGroup W₋ := inferInstance
private local instance negativeH3SeminormedAddCommGroup : SeminormedAddCommGroup W₋ :=
  (negativeH3NormedAddCommGroup s ρ a b ha hb).toSeminormedAddCommGroup

private local instance negativeH3BoundedSMul : IsBoundedSMul ℂ W₋ :=
  @NormedSpace.toIsBoundedSMul ℂ W₋ _
    (negativeH3SeminormedAddCommGroup s ρ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)

local notation "j₃" => HermitianSectionH3.inclusion (F := Spin4.negativeSpinors) (V := V₋)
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


private local instance negativeH3AddCommGroup : AddCommGroup W₋ :=
  (negativeH3NormedAddCommGroup s ρ a b ha hb).toAddCommGroup
private local instance negativeH3AddCommMonoid : AddCommMonoid W₋ :=
  (negativeH3AddCommGroup s ρ a b ha hb).toAddCommMonoid
private local instance negativeH3TopologicalSpace : TopologicalSpace W₋ :=
  (negativeH3NormedAddCommGroup s ρ a b ha hb).toMetricSpace.toUniformSpace.toTopologicalSpace

private local instance negativeH3ComplexNormedSpace : NormedSpace ℂ W₋ :=
  HermitianSectionH3.originalNormedSpace (F := Spin4.negativeSpinors) (V := V₋)
    I s.metric ρ a b ha hb
private local instance negativeH3ComplexModule : Module ℂ W₋ :=
  (negativeH3ComplexNormedSpace s ρ a b ha hb).toModule
private local instance negativeH3ComplexSMul : SMul ℂ W₋ :=
  (negativeH3ComplexModule s ρ a b ha hb).toSMul
private local instance negativeH3ComplexContinuousSMul : ContinuousSMul ℂ W₋ :=
  IsBoundedSMul.continuousSMul
private local instance negativeH3Complete :
    @CompleteSpace W₋
      (negativeH3NormedAddCommGroup s ρ a b ha hb).toMetricSpace.toUniformSpace := by
  let : CompleteSpace Spin4.negativeSpinors := FiniteDimensional.complete ℂ Spin4.negativeSpinors
  exact HermitianSectionH3.h3Complete (F := Spin4.negativeSpinors) (V := V₋)
    I s.metric ρ a b ha hb

private theorem negativeModeH3_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : negativeDiracEnergyMode s ρ a b ha hb,
      ‖negativeDiracEnergyModeH3 s ρ a b ha hb j‖ ≤
        B * (negativeDiracEnergyRate s ρ a b ha hb j + 1) ^ 2 := by
  refine (negativeDiracEnergyResolventSqH3 s ρ a b ha hb).bound.elim ?_
  intro B hB
  refine ⟨B, hB.1.le, ?_⟩
  intro j
  have hn : ‖(((negativeDiracEnergyRate s ρ a b ha hb j + 1) ^ 2 : ℝ) : ℂ) •
      negativeDiracEnergyEigenbasis s ρ a b ha hb j‖ =
      (negativeDiracEnergyRate s ρ a b ha hb j + 1) ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      (negativeDiracEnergyEigenbasis s ρ a b ha hb).orthonormal.norm_eq_one, mul_one]
  exact (hB.2 _).trans_eq (congrArg (fun z : ℝ => B * z) hn)

private theorem negativeEndpoint_summable {t : ℝ} (ht : 0 < t) (x : M) (v : V₋ x) :
    Summable (fun j : negativeDiracEnergyMode s ρ a b ha hb =>
      ((Real.exp (-negativeDiracEnergyRate s ρ a b ha hb j * t) : ℂ) *
        inner ℂ (negativeDiracEnergyModeSection s ρ a b ha hb j x) v) •
          negativeDiracEnergyModeH3 s ρ a b ha hb j) := by
  refine (negativeDiracEnergyModeSection_bound s ρ a b ha hb).elim ?_
  intro A hA
  refine (negativeModeH3_bound s ρ a b ha hb).elim ?_
  intro B hB
  have hn := IndexTheory.SpinCIndex.summable_norm_heat_inner_modes (F := V₋ x) (W := W₋)
    (negativeDiracEnergyRate s ρ a b ha hb) (negativeDiracEnergyRate_nonneg s ρ a b ha hb)
    (fun j => negativeDiracEnergyModeSection s ρ a b ha hb j x)
    (negativeDiracEnergyModeH3 s ρ a b ha hb) v A B hA.1 2 2
    (fun j => hA.2 j x) hB.2 ht
    (negativeDiracHeat_summable s ρ a b ha hb (half_pos ht))
  exact hn.of_norm

/-- The exact source-mode coefficients recover the original H3 endpoint by an absolutely
convergent series in its original norm. -/
theorem negativeDiracEndpoint_hasSum_modes {t : ℝ} (ht : 0 < t)
    (x : M) (v : V₋ x) (w : W₋)
    (hw : ∀ j : negativeDiracEnergyMode s ρ a b ha hb,
      (negativeDiracEnergyEigenbasis s ρ a b ha hb).repr (j₃ w) j =
        (Real.exp (-negativeDiracEnergyRate s ρ a b ha hb j * t) : ℂ) *
          inner ℂ (negativeDiracEnergyModeSection s ρ a b ha hb j x) v) :
    HasSum (fun j : negativeDiracEnergyMode s ρ a b ha hb =>
      ((Real.exp (-negativeDiracEnergyRate s ρ a b ha hb j * t) : ℂ) *
        inner ℂ (negativeDiracEnergyModeSection s ρ a b ha hb j x) v) •
          negativeDiracEnergyModeH3 s ρ a b ha hb j) w := by
  let c : negativeDiracEnergyMode s ρ a b ha hb → ℂ := fun j =>
    (Real.exp (-negativeDiracEnergyRate s ρ a b ha hb j * t) : ℂ) *
      inner ℂ (negativeDiracEnergyModeSection s ρ a b ha hb j x) v
  have hs : Summable (fun j => c j • negativeDiracEnergyModeH3 s ρ a b ha hb j) :=
    negativeEndpoint_summable s ρ a b ha hb ht x v
  have h := @HilbertBasis.hasSum_lifted_modes
    (negativeDiracEnergyMode s ρ a b ha hb) (Spin4.NegativeL2Space Cₛ s.metric) W₋
    _ _ (negativeH3NormedAddCommGroup s ρ a b ha hb)
    (negativeH3ComplexNormedSpace s ρ a b ha hb)
    (negativeDiracEnergyEigenbasis s ρ a b ha hb)
    j₃ (negativeDonorH3Inclusion_injective s ρ a b ha hb)
    (negativeDiracEnergyModeH3 s ρ a b ha hb)
    (negativeDiracEnergyModeH3_inclusion s ρ a b ha hb) c hs w hw
  exact h

/-- Evaluating the original H3 endpoint gives the unchanged original spectral heat kernel,
with target and source fibers in their original order. -/
theorem negativeDiracEndpoint_evaluation_eq_kernel {t : ℝ} (ht : 0 < t)
    (x : M) (v : V₋ x) (w : W₋)
    (hw : ∀ j : negativeDiracEnergyMode s ρ a b ha hb,
      (negativeDiracEnergyEigenbasis s ρ a b ha hb).repr (j₃ w) j =
        (Real.exp (-negativeDiracEnergyRate s ρ a b ha hb j * t) : ℂ) *
          inner ℂ (negativeDiracEnergyModeSection s ρ a b ha hb j x) v) (y : M) :
    negativeNativeH3Evaluation s ρ a b ha hb y w =
      negativeDiracHeatKernel s ρ a b ha hb t y x v := by
  let c : negativeDiracEnergyMode s ρ a b ha hb → ℂ := fun j =>
    (Real.exp (-negativeDiracEnergyRate s ρ a b ha hb j * t) : ℂ) *
      inner ℂ (negativeDiracEnergyModeSection s ρ a b ha hb j x) v
  have hs : Summable (fun j => c j • negativeDiracEnergyModeH3 s ρ a b ha hb j) :=
    negativeEndpoint_summable s ρ a b ha hb ht x v
  have he := @HilbertBasis.hasSum_evaluated_lifted_modes
    (negativeDiracEnergyMode s ρ a b ha hb) (Spin4.NegativeL2Space Cₛ s.metric) W₋
    _ _ (negativeH3NormedAddCommGroup s ρ a b ha hb)
    (negativeH3ComplexNormedSpace s ρ a b ha hb) (V₋ y) _ _
    (negativeDiracEnergyEigenbasis s ρ a b ha hb)
    j₃ (negativeDonorH3Inclusion_injective s ρ a b ha hb)
    (negativeDiracEnergyModeH3 s ρ a b ha hb)
    (negativeDiracEnergyModeH3_inclusion s ρ a b ha hb) c hs w hw
    (negativeNativeH3Evaluation s ρ a b ha hb y)
  have hk := (negativeDiracHeatKernel_hasSum s ρ a b ha hb ht y x).mapL
    (ContinuousLinearMap.apply ℂ (V₋ y) v)
  have hterm (j : negativeDiracEnergyMode s ρ a b ha hb) :
      c j • negativeDiracEnergyModeSection s ρ a b ha hb j y =
      (Real.exp (-t * negativeDiracEnergyRate s ρ a b ha hb j) •
        InnerProductSpace.rankOne ℂ (negativeDiracEnergyModeSection s ρ a b ha hb j y)
          (negativeDiracEnergyModeSection s ρ a b ha hb j x)) v := by
    change ((Real.exp (-negativeDiracEnergyRate s ρ a b ha hb j * t) : ℂ) *
      inner ℂ (negativeDiracEnergyModeSection s ρ a b ha hb j x) v) •
        negativeDiracEnergyModeSection s ρ a b ha hb j y = _
    rw [smul_apply, InnerProductSpace.rankOne_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    rw [show -negativeDiracEnergyRate s ρ a b ha hb j * t =
      -t * negativeDiracEnergyRate s ρ a b ha hb j by ring]
    rfl
  exact (he.congr_fun (fun j => (hterm j).symm)).unique hk

/-- The genuine lower backward-heat endpoint evaluates to the original kernel applied to
the original chiral source projection. -/
theorem negativeDiracBackwardHeatH3_lower_evaluation
    (ψ : ℝ → s.SmoothSpinorL2) (x : M) (v : s.spinorCore.Fiber x)
    (hψ : ∀ ζ : ∀ y, s.spinorCore.Fiber y,
      Continuous (fun y => TotalSpace.mk' S y (ζ y)) →
      Tendsto (fun t : ℝ => ∫ y, s.spinorHermitianFiber y (ζ y)
        (s.toSpinorSection (ψ t) y) ∂s.metricVolume)
        (𝓝[>] 0) (𝓝 (s.spinorHermitianFiber x (ζ x) v)))
    {T : ℝ} (hT : 0 < T) (w : W₋)
    (hw : Tendsto (negativeDiracBackwardHeatH3 s ρ a b ha hb T
      (fun t => negativeNativeSmoothL2ToChiralL2 s (ψ t))) (𝓝[>] 0) (𝓝 w)) (y : M) :
    negativeNativeH3Evaluation s ρ a b ha hb y w =
      negativeDiracHeatKernel s ρ a b ha hb T y x (negativeNativeSpinorProjection s x v) :=
  negativeDiracEndpoint_evaluation_eq_kernel s ρ a b ha hb hT x
    (negativeNativeSpinorProjection s x v) w
    (negativeDiracBackwardHeatH3_lower_repr s ρ a b ha hb ψ x v hψ hT w hw) y

end Smoothability.SpinSpinCCompatibility
