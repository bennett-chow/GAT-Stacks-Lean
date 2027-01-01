/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! # Almost-isometry near an isometric strict derivative -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace RicciFlow.Analysis.Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An actual isometric strict derivative yields arbitrarily small local
metric distortion in both directions, also for maps into a larger dimension. -/
theorem HasStrictFDerivAt.exists_open_almost_isometry {f : E → F} {D : E →L[ℝ] F} {p : E}
    (hf : HasStrictFDerivAt f D p) (hD : ∀ v, ‖D v‖ = ‖v‖)
    (K : ℝ≥0) (hK : 1 < K) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧ LipschitzOnWith K f U ∧
      ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ K * dist (f x) (f y) := by
  have hKr : (1 : ℝ) < K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := zero_lt_one.trans hKr
  let ε : ℝ := (K - 1) / K
  have hε : 0 < ε := div_pos (sub_pos.mpr hKr) hK0
  have hεK : ε * K = K - 1 := div_mul_cancel₀ _ hK0.ne'
  have hεle : ε ≤ K - 1 := by
    apply (div_le_iff₀ hK0).mpr
    nlinarith
  obtain ⟨U, hU, hpU, hbound⟩ := exists_nhds_square (hf.isLittleO.bound hε)
  have hb (x : E) (hx : x ∈ U) (y : E) (hy : y ∈ U) :
      |‖f x - f y‖ - ‖x - y‖| ≤ ε * ‖x - y‖ := by
    have h := hbound (mk_mem_prod hx hy)
    have hn : |‖f x - f y‖ - ‖x - y‖| ≤ ‖f x - f y - D (x - y)‖ := by
      simpa only [hD] using abs_norm_sub_norm_le (f x - f y) (D (x - y))
    exact hn.trans h
  refine ⟨U, hU, hpU, lipschitzOnWith_iff_dist_le_mul.mpr ?_, ?_⟩
  · intro x hx y hy
    simp only [dist_eq_norm]
    have h := (abs_le.mp (hb x hx y hy)).2
    nlinarith [mul_le_mul_of_nonneg_right hεle (norm_nonneg (x - y))]
  · intro x hx y hy
    simp only [dist_eq_norm]
    have h := (abs_le.mp (hb x hx y hy)).1
    have hh := mul_le_mul_of_nonneg_left h hK0.le
    have hKε : (K : ℝ) * ε = K - 1 := by rw [mul_comm, hεK]
    rw [mul_neg, ← mul_assoc, hKε] at hh
    nlinarith

end RicciFlow.Analysis.Calculus
