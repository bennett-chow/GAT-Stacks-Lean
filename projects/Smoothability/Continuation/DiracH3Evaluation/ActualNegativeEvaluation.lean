import Continuation.DiracH3Evaluation.EvaluationNorm
import Continuation.DiracH3Resolvent.ActualNegativeLift
import Mathlib.Topology.VectorBundle.FiniteDimensional

/-! Evaluation in each original actual negative spinor fiber, without caller-
supplied fiber completeness or replacement of the original H3 norm. -/
noncomputable section
open Bundle Set MeasureTheory IndexTheory.Index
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

private local instance negativeEvaluationNorm (x : M) : Norm (W₋ →L[ℂ] V₋ x) := by
  let : NormedSpace ℂ W₋ := HermitianSectionH3.originalNormedSpace
    (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb
  exact ContinuousLinearMap.hasOpNorm

/-- The generic original-H3 evaluation specialized to the actual negative fiber. -/
def negativeNativeH3Evaluation (x : M) : W₋ →L[ℂ] V₋ x :=
  HermitianH3Evaluation.evaluationH3 (F := Spin4.negativeSpinors) (V := V₋)
    I s.metric ρ a b ha hb x

/-- Evaluation of an original smooth embedding gives its exact actual fiber value. -/
@[simp] theorem negativeNativeH3Evaluation_smooth
    (ψ : Spin4.NegativeSmoothL2 Cₛ s.metric) (x : M) :
    negativeNativeH3Evaluation s ρ a b ha hb x
      (HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.negativeSpinors) (V := V₋)
        I s.metric ρ a b ha hb ψ) =
      HermitianSectionL2.toSection (F := Spin4.negativeSpinors) (V := V₋)
        I (riemannianVolumeMeasure I M s.metric) ψ x :=
  HermitianH3Evaluation.evaluationH3_smooth (F := Spin4.negativeSpinors) (V := V₋)
    I s.metric ρ a b ha hb (by simp) ψ x

/-- One operator norm bound is uniform over all actual negative spinor fibers. -/
theorem negativeNativeH3Evaluation_uniform :
    let _ : NormedSpace ℂ W₋ := HermitianSectionH3.originalNormedSpace
      (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M, ‖negativeNativeH3Evaluation s ρ a b ha hb x‖ ≤ K :=
  HermitianH3Evaluation.evaluationH3_uniform (F := Spin4.negativeSpinors) (V := V₋)
    I s.metric ρ a b ha hb (by simp)

/-- The same uniform constant controls every actual completed fiber value. -/
theorem negativeNativeH3Evaluation_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : M) (w : W₋),
      ‖negativeNativeH3Evaluation s ρ a b ha hb x w‖ ≤ K * ‖w‖ := by
  let : NormedSpace ℂ W₋ := HermitianSectionH3.originalNormedSpace
    (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb
  refine (negativeNativeH3Evaluation_uniform s ρ a b ha hb).elim ?_
  intro K hK
  refine ⟨K, hK.1, ?_⟩
  intro x w
  exact ((negativeNativeH3Evaluation s ρ a b ha hb x).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (hK.2 x) (norm_nonneg w))

/-- The actual squared fiber norm is integrable, and its integral is exactly
that of the unchanged original H3-to-L2 image. -/
theorem negativeNativeH3Evaluation_integral_norm (w : W₋) :
    Integrable (fun x => ‖negativeNativeH3Evaluation s ρ a b ha hb x w‖ ^ 2)
      (riemannianVolumeMeasure I M s.metric) ∧
    (∫ x, ‖negativeNativeH3Evaluation s ρ a b ha hb x w‖ ^ 2
      ∂riemannianVolumeMeasure I M s.metric) =
      ‖HermitianSectionH3.inclusion (F := Spin4.negativeSpinors) (V := V₋)
        I s.metric ρ a b ha hb w‖ ^ 2 :=
  HermitianH3Evaluation.evaluationH3_integral_norm (F := Spin4.negativeSpinors) (V := V₋)
    I s.metric ρ a b ha hb (by simp) w

end Smoothability.SpinSpinCCompatibility
