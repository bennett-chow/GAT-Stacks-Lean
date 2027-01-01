/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldHeatSupersolution
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryHeat

/-! # Uniform short-time estimates for tests on the physical orbifold -/
noncomputable section
open Set Filter Function MeasureTheory Manifold Bamler
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open BryantBlueprint BryantBlueprint.SphericalEnd
open scoped NNReal ENNReal Topology Manifold ContDiff
namespace BryantOrbifold
universe u v
variable {X : Type u} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
    {G : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates X G} {d : Iio (0 : ℝ) → X → X → ℝ≥0∞}

private def addTestConstant (u : SmoothFunction A) (c : ℝ) : SmoothFunction A :=
  ⟨fun x => u x + c, fun p => (u.smooth_lift p).add contMDiff_const⟩

private theorem drifted_addTestConstant (u : SmoothFunction A) (c : ℝ) (x : X) :
    driftedHeatOperator g f (addTestConstant u c) x = driftedHeatOperator g f u x := by
  have he : (addTestConstant u c).lift x = u.lift x + ContMDiffMap.const c := by ext; rfl
  rw [driftedHeatOperator_eq_weightedLift, driftedHeatOperator_eq_weightedLift, he,
    weightedLaplacian_add, weightedLaplacian_const, add_zero]

/-- A globally bounded nonnegative test with bounded generator obeys the
one-sided estimate at every physical pole, including a singular pole. -/
theorem CylindricalModel.integral_test_le_elapsed [MeasurableSpace X] [BorelSpace X]
    (H : CylindricalModel g f)
    (he : IsGeometricPresentation e d (SmoothOnLifts A) (fun _ => driftedHeatOperator g f))
    (u : SmoothFunction A) {B : ℝ} (hu : ∀ x, u x ∈ Icc 0 B) (C : ℝ≥0)
    (hL : ∀ x, driftedHeatOperator g f u x ≤ C)
    (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (q : X) :
    (∫ y, u y ∂(backwardProbabilityIn e t q s : Measure X)) ≤ u q + C * ((t : ℝ) - s) := by
  let : ConnectedSpace X := H.connected
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  let a : Iio (0 : ℝ) := ⟨s, (mem_Iio.mp s.2).trans (mem_Iio.mp t.2)⟩
  let V := fun r => addTestConstant u ((C : ℝ) * (r - a))
  apply integral_le_of_orbifold_compact_minorants (backwardProbabilityIn e t q s) u
    (fun x => (hu x).1) (fun x => (hu x).2)
  intro ψ hK hψ hle
  rw [integral_backwardProbabilityIn e t q s ψ.continuous]
  apply H.kernelEvolution_le_supersolution he a t s.2 (fun _ h => h.2.trans_lt t.2)
    V (fun _ _ => C) _ _ _ _ ψ hK hψ _ t ⟨s.2.le, le_rfl⟩ q
  · change ContinuousOn (fun z : ℝ × X => u z.2 + (C : ℝ) * (z.1 - a)) _
    exact ((u.continuous.comp continuous_snd).add
      (continuous_const.mul (continuous_fst.sub continuous_const))).continuousOn
  · refine ⟨0, fun r hr x => add_nonneg (hu x).1 (mul_nonneg C.coe_nonneg (sub_nonneg.mpr hr.1))⟩
  · intro r _ x
    change HasDerivWithinAt (fun τ : ℝ => u x + (C : ℝ) * (τ - a)) (C : ℝ) _ r
    have hd := (((hasDerivAt_id r).sub_const (a : ℝ)).const_mul (C : ℝ)).const_add (u x)
    simpa only [id_eq, mul_one] using hd.hasDerivWithinAt (s := Icc (a : ℝ) t)
  · exact fun r _ x => (drifted_addTestConstant u _ x).trans_le (hL x)
  · intro x
    change ψ x ≤ u x + (C : ℝ) * ((a : ℝ) - a)
    simpa only [sub_self, mul_zero, add_zero] using hle x

/-- The two-sided physical estimate follows by testing both a bounded
nonnegative function and its complement against the same probability row. -/
theorem CylindricalModel.abs_test_sub_initial_le (H : CylindricalModel g f)
    (he : IsGeometricPresentation e d (SmoothOnLifts A) (fun _ => driftedHeatOperator g f))
    (u : SmoothFunction A) {B : ℝ} (hu : ∀ x, u x ∈ Icc 0 B) (C : ℝ≥0)
    (hL : ∀ x, |driftedHeatOperator g f u x| ≤ C)
    (a t : Iio (0 : ℝ)) (hat : a < t) (q : X) :
    |kernelEvolutionIn e a u t q - u q| ≤ C * ((t : ℝ) - a) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let s : Iio (t : ℝ) := ⟨a, hat⟩
  let μ := (backwardProbabilityIn e t q s : Measure X)
  let v : SmoothFunction A := ⟨fun x => B - u x, fun p => contMDiff_const.sub (u.smooth_lift p)⟩
  let oneB : SmoothFunction A := ⟨fun _ => B, fun _ => contMDiff_const⟩
  have hc (x : X) : driftedHeatOperator g f oneB x = 0 := by
    rw [driftedHeatOperator_eq_weightedLift]
    exact weightedLaplacian_const _ _ B _
  have hLv (x : X) : driftedHeatOperator g f v x ≤ C := by
    change driftedHeatOperator g f (fun y => oneB y - u y) x ≤ _
    rw [driftedHeatOperator_sub, hc, zero_sub]
    exact (neg_le_abs _).trans (hL x)
  have hlow := H.integral_test_le_elapsed he v
    (fun x => ⟨sub_nonneg.mpr (hu x).2, sub_le_self _ (hu x).1⟩) C hLv t s q
  have hhigh := H.integral_test_le_elapsed he u hu C (fun x => (le_abs_self _).trans (hL x)) t s q
  have hI : Integrable (u : X → ℝ) μ := Integrable.of_bound u.continuous.aestronglyMeasurable B
    (Eventually.of_forall fun x => by simpa [abs_of_nonneg (hu x).1] using (hu x).2)
  change (∫ y, B - u y ∂μ) ≤ B - u q + (C : ℝ) * ((t : ℝ) - a) at hlow
  rw [integral_sub (integrable_const _) hI, integral_const] at hlow
  have hμ : μ.real univ = 1 := by simp [μ, Measure.real]
  rw [hμ, one_smul] at hlow
  change (∫ y, u y ∂μ) ≤ u q + (C : ℝ) * ((t : ℝ) - a) at hhigh
  rw [show kernelEvolutionIn e a u t q = ∫ y, u y ∂μ from
    (integral_backwardProbabilityIn e t q s u.continuous).symm, abs_le]
  constructor <;> linarith

end BryantOrbifold
