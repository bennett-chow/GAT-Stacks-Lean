/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSmoothSpatialTubeCutoff
import DifferentialGeometry.Analysis.Calculus.Taylor

/-! # Parabolic-scale spatial cutoffs for removable sets -/
noncomputable section
open Set Filter Function MeasureTheory Metric ContinuousLinearMap
open scoped Topology ContDiff
namespace RicciFlow.VolumeDichotomy
local notation "V" => EuclideanSpace ℝ (Fin 4)

/-- A cutoff equals one on the r-tube and zero outside the 3r-tube. Its directional
derivative estimates carry exactly one and two inverse powers of r. -/
theorem exists_smooth_scaled_tube_cutoffs :
    ∃ (G : V → ℝ) (H : V → V → ℝ), ∀ (S : Set V) (r : ℝ), 0 < r → ∃ u : V → ℝ,
      ContDiff ℝ ∞ u ∧ (∀ x, u x ∈ Icc 0 1) ∧
      (∀ x ∈ thickening r S, u x = 1) ∧ (∀ x ∉ thickening (3*r) S, u x = 0) ∧
      (∀ x v, ‖fderiv ℝ u x v‖ ≤ r⁻¹ * G v) ∧
      ∀ x v w, ‖fderiv ℝ (fderiv ℝ u) x v w‖ ≤ r⁻¹ ^ 2 * H v w := by
  obtain ⟨G,H,cut⟩ := exists_smooth_unit_tube_cutoffs
  refine ⟨G,H,?_⟩
  intro S r hr
  let A : V →L[ℝ] V := r⁻¹ • ContinuousLinearMap.id ℝ V
  obtain ⟨v,sm,bounds,one,zero,first,second⟩ := cut (A '' S)
  have d (x y : V) : dist (A x) (A y) = dist x y / r := by
    change dist (r⁻¹ • x) (r⁻¹ • y) = _
    rw [dist_smul₀,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),div_eq_inv_mul]
  refine ⟨v ∘ A,sm.comp A.contDiff,fun x => bounds (A x),?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,near⟩ := mem_thickening_iff.mp hx
    apply one
    exact mem_thickening_iff.mpr ⟨A y,mem_image_of_mem A hy,
      (d x y).trans_lt ((div_lt_one hr).mpr near)⟩
  · intro x hx
    apply zero
    intro hit
    obtain ⟨_,⟨y,hy,rfl⟩,near⟩ := mem_thickening_iff.mp hit
    rw [d] at near
    exact hx (mem_thickening_iff.mpr ⟨y,hy,(div_lt_iff₀ hr).mp near⟩)
  · intro x a
    have dv := (sm.differentiable (by simp)).differentiableAt (x := A x)
    rw [fderiv_comp x dv A.differentiableAt,A.fderiv,ContinuousLinearMap.comp_apply]
    change ‖fderiv ℝ v (A x) (r⁻¹ • a)‖ ≤ _
    rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact mul_le_mul_of_nonneg_left (first _ _) (inv_nonneg.mpr hr.le)
  · intro x a b
    have calcD := DifferentialGeometry.Analysis.fderiv_fderiv_comp_affine A (0 : V) x a b
      ((sm.of_le (by simp) : ContDiff ℝ 2 v).contDiffAt)
    simp only [zero_add] at calcD
    change ‖fderiv ℝ (fderiv ℝ (fun y => v (A y))) x a b‖ ≤ _
    rw [calcD]
    change ‖fderiv ℝ (fderiv ℝ v) (A x) (r⁻¹ • a) (r⁻¹ • b)‖ ≤ _
    simp only [map_smul,smul_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    simpa only [sq,mul_assoc] using
      mul_le_mul_of_nonneg_left (second (A x) a b) (sq_nonneg r⁻¹)

end RicciFlow.VolumeDichotomy
