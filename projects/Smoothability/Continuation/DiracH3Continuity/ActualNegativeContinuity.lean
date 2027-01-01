import Continuation.DiracH3Continuity.HermitianContinuity
import Continuation.DiracH3Evaluation.ActualNegativeEvaluation

/-! Original completed negative spinor section continuity. -/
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

/-- Every completed original negative H3 section is continuous in the actual bundle topology. -/
theorem negativeNativeH3Evaluation_continuous (w : W₋) :
    Continuous (fun x => TotalSpace.mk' Spin4.negativeSpinors x
      (negativeNativeH3Evaluation s ρ a b ha hb x w)) :=
  HermitianH3Evaluation.continuous_evaluationH3 (F := Spin4.negativeSpinors) (V := V₋)
    I s.metric ρ a b ha hb (by simp) w

/-- The original fiber pairing of two completed negative sections is continuous. -/
theorem negativeNativeH3Evaluation_inner_continuous (v w : W₋) :
    Continuous (fun x => inner ℂ (negativeNativeH3Evaluation s ρ a b ha hb x v)
      (negativeNativeH3Evaluation s ρ a b ha hb x w)) :=
  HermitianH3Evaluation.continuous_inner_evaluationH3 (F := Spin4.negativeSpinors) (V := V₋)
    I s.metric ρ a b ha hb (by simp) v w

/-- The actual completed negative spinor norm is continuous on the original base. -/
theorem negativeNativeH3Evaluation_norm_continuous (w : W₋) :
    Continuous (fun x => ‖negativeNativeH3Evaluation s ρ a b ha hb x w‖) :=
  HermitianH3Evaluation.continuous_norm_evaluationH3 (F := Spin4.negativeSpinors) (V := V₋)
    I s.metric ρ a b ha hb (by simp) w

end Smoothability.SpinSpinCCompatibility
