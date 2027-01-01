/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ComplexContact

/-! # The lower support obtained by extending one metric dual

Each tangent space is identified isometrically with H. The identifications
need not vary smoothly. It is the scalar pairing that must be holomorphic.
-/

open Filter InnerProductSpace Laplacian
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The squared dual norm is attained on the metric dual itself. -/
theorem Complex.norm_inner_self_sq (v : H) : ‖⟪v, v⟫_ℂ‖ = ‖v‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]

/-- The same inequality will be used both for a moving holomorphic field
and for an arbitrary fixed direction in the product chart. -/
theorem Complex.flat_component_le (w v : H) :
    ‖⟪w, v⟫_ℂ‖ ^ 2 ≤ ‖w‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

/-- Restrict the maximum to a disk. Extend the dual at the center by a
holomorphic vector field. Its pairing with the holomorphic covector is
holomorphic and nonzero near the center. -/
theorem Complex.laplacian_le_at_dual {X : Type*} {w : X → H} {ψ : X → ℝ} {y : X}
    {δ : ℝ} {γ : ℂ → X} {v : ℂ → H} (hw : w y ≠ 0) (hγ : γ 0 = y)
    (hv : v 0 = w y) (ha : AnalyticAt ℂ (fun z => ⟪w (γ z), v z⟫_ℂ) 0)
    (hg : ContDiffAt ℝ 2 (fun z => ‖v z‖ ^ 2) 0)
    (hp : ContDiffAt ℝ 2 (ψ ∘ γ) 0)
    (hm : ∀ x, Real.log (‖w x‖ ^ 2) + δ * ψ x ≤ Real.log (‖w y‖ ^ 2) + δ * ψ y) :
    -(Δ (fun z => Real.log (‖v z‖ ^ 2)) 0) ≤ -(δ * Δ (ψ ∘ γ) 0) := by
  have hn : 0 < ‖w y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw) _
  have he : ‖⟪w (γ 0), v 0⟫_ℂ‖ = ‖w y‖ ^ 2 := by
    rw [hγ, hv, norm_inner_self_sq]
  have hne : ⟪w (γ 0), v 0⟫_ℂ ≠ 0 := norm_pos_iff.mp (he.symm ▸ hn)
  refine laplacian_le_of_log_support (F := fun z => Real.log (‖w (γ z)‖ ^ 2))
    ha hne (hg.log (by rw [hv]; exact hn.ne')) hp ?_ ?_ ?_
  · rw [he, hv, hγ]
    ring
  · filter_upwards [ha.continuousAt.eventually_ne hne] with z hz
    have h := flat_component_le (w (γ z)) (v z)
    have ht : 0 < ‖⟪w (γ z), v z⟫_ℂ‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz) _
    have prod := ht.trans_le h
    have l := Real.log_le_log ht h
    rw [Real.log_mul (left_ne_zero_of_mul prod.ne')
      (right_ne_zero_of_mul prod.ne'), Real.log_pow, Nat.cast_ofNat] at l
    exact sub_le_iff_le_add.mpr l
  · filter_upwards with z
    simpa only [Function.comp_apply, hγ] using hm (γ z)
