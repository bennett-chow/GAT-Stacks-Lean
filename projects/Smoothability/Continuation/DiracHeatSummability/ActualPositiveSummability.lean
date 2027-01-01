import Continuation.DiracHeatSummability.HermitianSummability
import Continuation.DiracH3Evaluation.ActualPositiveEvaluation
import Continuation.DiracHeat.Rates

/-! Summability of the original actual positive energy rates from original H3 evaluation. -/
noncomputable section
open Bundle Set MeasureTheory IndexTheory.Index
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

local notation "L₊" => Spin4.PositiveL2Space Cₛ s.metric

private theorem positiveResolvent_basis_rate (j : positiveDiracEnergyMode s ρ a b ha hb) :
    positiveDiracEnergyResolvent s ρ a b ha hb
      (positiveDiracEnergyEigenbasis s ρ a b ha hb j) =
    ((positiveDiracEnergyRate s ρ a b ha hb j + 1 : ℝ) : ℂ)⁻¹ •
      positiveDiracEnergyEigenbasis s ρ a b ha hb j :=
  (positiveDiracEnergyEigenbasis_apply s ρ a b ha hb j).trans
    (congrArg (fun z : ℂ => z • positiveDiracEnergyEigenbasis s ρ a b ha hb j)
      (positiveDiracEnergyRate_inv_add_one s ρ a b ha hb j).symm)

private theorem positiveSqLift_power :
    (HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb).comp (positiveDiracEnergyResolventSqH3 s ρ a b ha hb) =
    positiveDiracEnergyResolvent s ρ a b ha hb ^ 2 := by
  simpa only [pow_two, ContinuousLinearMap.mul_def] using
    positiveDiracEnergyResolventSqH3_inclusion s ρ a b ha hb

private theorem positive_completed_summability :
    Summable (fun j : positiveDiracEnergyMode s ρ a b ha hb =>
      (((positiveDiracEnergyRate s ρ a b ha hb j + 1) ^ 2)⁻¹) ^ 2) ∧
    ∀ t : ℝ, 0 < t → Summable (fun j : positiveDiracEnergyMode s ρ a b ha hb =>
      Real.exp (-t * positiveDiracEnergyRate s ρ a b ha hb j)) :=
  HermitianH3Evaluation.summable_heat_of_H3_resolventPowerLift
    (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb (by simp)
    (positiveDiracEnergyEigenbasis s ρ a b ha hb)
    (positiveDiracEnergyRate s ρ a b ha hb) (positiveDiracEnergyRate_nonneg s ρ a b ha hb)
    (positiveDiracEnergyResolvent s ρ a b ha hb) (positiveResolvent_basis_rate s ρ a b ha hb)
    (positiveDiracEnergyResolventSqH3 s ρ a b ha hb) 2 (positiveSqLift_power s ρ a b ha hb)

/-- The actual positive energy spectrum has summable fourth inverse weights,
with the original eigenvalue multiplicities. -/
theorem positiveDiracEnergy_inverse_fourth_summable :
    Summable (fun j : positiveDiracEnergyMode s ρ a b ha hb =>
      ((positiveDiracEnergyRate s ρ a b ha hb j + 1) ^ 4)⁻¹) := by
  simpa only [← inv_pow, ← pow_mul] using (positive_completed_summability s ρ a b ha hb).1

/-- Every positive time gives summable original positive chiral heat weights. -/
theorem positiveDiracHeat_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun j : positiveDiracEnergyMode s ρ a b ha hb =>
      Real.exp (-t * positiveDiracEnergyRate s ρ a b ha hb j)) :=
  (positive_completed_summability s ρ a b ha hb).2 t ht

end Smoothability.SpinSpinCCompatibility
