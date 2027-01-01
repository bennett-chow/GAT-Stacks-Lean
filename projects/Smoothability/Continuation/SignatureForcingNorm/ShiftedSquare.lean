import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Module

/-! Norm estimate for the square of a scalar-shifted linear operator. -/
noncomputable section
namespace LinearMap
variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- The norm of a shifted square is controlled by the first three graph terms,
without requiring the operator or the realization map to be bounded. -/
theorem norm_map_shifted_sq_le (A : V →ₗ[ℝ] V) (f : V →ₗ[ℝ] W) (c : ℝ) (v : V) :
    ‖f (((A + c • (LinearMap.id : V →ₗ[ℝ] V)) ^ 2) v)‖ ≤
      ‖f ((A ^ 2) v)‖ + 2 * |c| * ‖f (A v)‖ + c ^ 2 * ‖f v‖ := by
  have he : ((A + c • (LinearMap.id : V →ₗ[ℝ] V)) ^ 2) v =
      (A ^ 2) v + (2 * c) • A v + c ^ 2 • v := by
    simp only [pow_two, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_add, map_smul]
    module
  rw [he, map_add, map_add, map_smul, map_smul]
  calc
    _ ≤ ‖f ((A ^ 2) v) + (2 * c) • f (A v)‖ + ‖c ^ 2 • f v‖ := norm_add_le _ _
    _ ≤ (‖f ((A ^ 2) v)‖ + ‖(2 * c) • f (A v)‖) + ‖c ^ 2 • f v‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ = _ := by simp [norm_smul, Real.norm_eq_abs]

end LinearMap
