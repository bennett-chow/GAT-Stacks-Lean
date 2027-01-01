/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Uniformly continuous transverse observations on a Euclidean family of poles -/
noncomputable section
open Set Filter
open scoped Topology NNReal RealInnerProductSpace
namespace MeasureTheory.ProbabilityMeasure
variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MetricSpace Y]

private theorem exists_unit_perpendicular (hd : 1 < Module.finrank ℝ V) (u : V) :
    ∃ v : V, ⟪u, v⟫ = 0 ∧ ‖v‖ = 1 := by
  let K := Submodule.span ℝ {u}
  have hk : Module.finrank ℝ K ≤ 1 := by
    by_cases hu : u = 0
    · change Module.finrank ℝ ↥(Submodule.span ℝ {u}) ≤ 1
      rw [hu, Submodule.span_zero_singleton]
      simp
    · exact (finrank_span_singleton hu).le
  have hdim := K.finrank_add_finrank_orthogonal
  obtain ⟨w,hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℝ Kᗮ by omega)
  have hw' : (w : V) ≠ 0 := fun h => hw (Subtype.ext h)
  have hperp : ⟪u, (w : V)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
  exact ⟨(‖(w : V)‖⁻¹ : ℝ) • (w : V), by rw [real_inner_smul_right, hperp, mul_zero],
    norm_smul_inv_norm hw'⟩

/-- Transverse agreement and a common Lipschitz bound in the observation variable imply
agreement in every direction. The auxiliary pole is allowed to escape to infinity. -/
theorem eq_at_all_poles_of_transverse (hd : 1 < Module.finrank ℝ V) (F : V → V → Y)
    (L : ℝ≥0) (hL : ∀ x, LipschitzWith L (F x))
    (htrans : ∀ x y u, ⟪u, y - x⟫ = 0 → F x u = F y u) (x y u : V) :
    F x u = F y u := by
  obtain ⟨v,hv,hn⟩ := exists_unit_perpendicular hd u
  have hbound (h : ℝ) (hh : 0 < h) : dist (F x u) (F y u) ≤ (2 * (L : ℝ)) * h := by
    let b := u + h • v
    let c := ⟪b, y - x⟫ / h
    let z := x + c • v
    have h₁ : ⟪u, z - x⟫ = 0 := by simp [z, real_inner_smul_right, hv]
    have h₂ : ⟪b, y - z⟫ = 0 := by
      rw [show y - z = (y - x) - c • v by dsimp [z]; abel, inner_sub_right, real_inner_smul_right]
      have hb : ⟪b, v⟫ = h := by simp [b, inner_add_left, real_inner_smul_left, hv, hn]
      rw [hb, div_mul_cancel₀ _ hh.ne', sub_self]
    have hb : dist u b = h := by
      rw [dist_eq_norm', show b - u = h • v by dsimp [b]; abel, norm_smul, hn,
        mul_one, Real.norm_eq_abs, abs_of_pos hh]
    calc
      dist (F x u) (F y u) = dist (F z u) (F y u) := by rw [htrans x z u h₁]
      _ ≤ dist (F z u) (F z b) + dist (F z b) (F y u) := dist_triangle _ _ _
      _ = dist (F z u) (F z b) + dist (F y u) (F y b) := by
        rw [htrans z y b h₂, dist_comm (F y b) (F y u)]
      _ ≤ (L : ℝ) * dist u b + (L : ℝ) * dist u b :=
        add_le_add ((hL z).dist_le_mul u b) ((hL y).dist_le_mul u b)
      _ = (2 * (L : ℝ)) * h := by rw [hb]; ring
  by_contra hne
  let d := dist (F x u) (F y u)
  have hd : 0 < d := dist_pos.mpr hne
  have hc : 0 < 2 * (L : ℝ) + 1 := by positivity
  have he := hbound (d / (2 * (L : ℝ) + 1)) (div_pos hd hc)
  change d ≤ 2 * (L : ℝ) * (d / (2 * (L : ℝ) + 1)) at he
  rw [← mul_div_assoc, le_div_iff₀ hc] at he
  nlinarith

end MeasureTheory.ProbabilityMeasure
