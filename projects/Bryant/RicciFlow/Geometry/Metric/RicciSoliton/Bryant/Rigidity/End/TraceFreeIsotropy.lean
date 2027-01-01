/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.SphericalIsotropy

/-! # Trace-free tangential tensors with almost constant diagonal values

The trace uses the end metric, whereas the oscillation estimate uses the limiting round
metric. Only a positive weighted vanishing trace in round-unit directions enters the
argument. No condition number of the end metric occurs in the estimate.
-/

open Module Submodule
open scoped InnerProductSpace

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A positive weighted vanishing trace and a bound on the oscillation in round-unit
directions control the full symmetric bilinear form, with the same bound. -/
theorem bilinear_bound_of_trace_zero_of_unit_oscillation
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (S : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsymm : ∀ x y, S x y = S y x)
    (e : ι → E) (w : ι → ℝ) (he : ∀ i, ‖e i‖ = 1) (hw : ∀ i, 0 < w i)
    (htrace : ∑ i, w i * S (e i) (e i) = 0) {δ : ℝ}
    (hosc : ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 → |S u u - S v v| ≤ δ) :
    ∀ x y : E, |S x y| ≤ δ * ‖x‖ * ‖y‖ := by
  classical
  have hmin : ∃ i, S (e i) (e i) ≤ 0 := by
    by_contra! h
    exact htrace.not_gt (Finset.sum_pos (fun i _ => mul_pos (hw i) (h i)) Finset.univ_nonempty)
  have hmax : ∃ i, 0 ≤ S (e i) (e i) := by
    by_contra! h
    exact htrace.not_lt (Finset.sum_neg (fun i _ => mul_neg_of_pos_of_neg (hw i) (h i))
      Finset.univ_nonempty)
  obtain ⟨i, hi⟩ := hmin
  obtain ⟨j, hj⟩ := hmax
  have hunit (u : E) (hu : ‖u‖ = 1) : |S u u| ≤ δ := by
    have h₁ := (abs_le.mp (hosc u (e i) hu (he i))).2
    have h₂ := (abs_le.mp (hosc u (e j) hu (he j))).1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let N (x : E) := ‖x‖⁻¹ • x
  have hN (x : E) (hx : x ≠ 0) : ‖N x‖ = 1 := by
    simp [N, norm_smul, norm_ne_zero_iff.mpr hx]
  have hscale (x : E) : ‖x‖ • N x = x := by
    by_cases hx : x = 0
    · simp [hx, N]
    · simp [N, smul_smul, norm_ne_zero_iff.mpr hx]
  have habs (x y : E) :
      |S x y| = ‖x‖ * ‖y‖ * |S (N x) (N y)| := by
    calc
      |S x y| = |S (‖x‖ • N x) (‖y‖ • N y)| := by rw [hscale, hscale]
      _ = _ := by simp [abs_mul, mul_left_comm, mul_assoc]
  have hquad (x : E) : |S x x| ≤ δ * ‖x‖ ^ 2 := by
    by_cases hx : x = 0
    · simp [hx]
    rw [habs]
    calc
      _ ≤ ‖x‖ * ‖x‖ * δ :=
        mul_le_mul_of_nonneg_left (hunit _ (hN x hx)) (mul_self_nonneg _)
      _ = _ := by ring
  have hpolar (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : |S x y| ≤ δ := by
    have hp := abs_le.mp (hquad (x + y))
    have hm := abs_le.mp (hquad (x - y))
    have hh := congrArg (δ * ·) (parallelogram_law_with_norm ℝ x y)
    rw [hx, hy] at hh
    simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, hsymm y x] at hp hm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [habs]
  calc
    _ ≤ ‖x‖ * ‖y‖ * δ := mul_le_mul_of_nonneg_left (hpolar _ _ (hN x hx) (hN y hy))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- Uniform error under the rotations fixing an angular point controls the tensor on its
tangent space. The positive weighted trace is computed in round-unit tangent directions. -/
theorem tangential_bilinear_bound_of_rotation_error [FiniteDimensional ℝ E]
    (hdim : 3 ≤ finrank ℝ E) (θ : E) {ι : Type*} [Fintype ι] [Nonempty ι]
    (S : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsymm : ∀ x y, S x y = S y x)
    (e : ι → (ℝ ∙ θ)ᗮ) (w : ι → ℝ) (he : ∀ i, ‖e i‖ = 1) (hw : ∀ i, 0 < w i)
    (htrace : ∑ i, w i * S (e i) (e i) = 0) {δ : ℝ}
    (hrot : ∀ Q : E ≃ₗᵢ[ℝ] E, Q θ = θ → Q.toLinearEquiv.det = 1 →
      ∀ u : (ℝ ∙ θ)ᗮ, ‖u‖ = 1 → |S (Q u) (Q u) - S u u| ≤ δ)
    (x y : (ℝ ∙ θ)ᗮ) : |S x y| ≤ δ * ‖x‖ * ‖y‖ := by
  let T := (ℝ ∙ θ)ᗮ
  let S' := S.compl₁₂ T.subtype T.subtype
  apply bilinear_bound_of_trace_zero_of_unit_oscillation S' (fun u v => hsymm u v)
    e w he hw htrace _ x y
  intro u v hu hv
  obtain ⟨Q, hQθ, hQu, hdet⟩ := exists_rotation_fixing_of_norm_eq hdim θ (v : E) (u : E)
    (mem_orthogonal_singleton_iff_inner_right.mp v.2)
    (mem_orthogonal_singleton_iff_inner_right.mp u.2) (hv.trans hu.symm)
  simpa only [hQu, S', LinearMap.compl₁₂_apply, Submodule.subtype_apply] using
    hrot Q hQθ hdet v hv

end BryantBlueprint
