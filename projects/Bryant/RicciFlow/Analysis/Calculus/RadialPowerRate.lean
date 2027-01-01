/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.RadialSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Uniform power rate from radial derivatives

A derivative error of order `r^(-a)`, for `0 < a < 1`, integrates to an error
of order `r^(1-a)`. Compactness of the starting sphere makes the constant uniform.
-/

open Set Filter
open scoped Topology

theorem radial_primitive_power_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {u v : E → ℝ} {L a : ℝ} (ha₁ : a < 1)
    (hu : ∀ᶠ x in comap (norm : E → ℝ) atTop, ContinuousAt u x)
    (hd : ∀ᶠ s : ℝ in atTop, ∀ θ : E, ‖θ‖ = 1 →
      HasDerivAt (fun t : ℝ => u (t • θ)) (v (s • θ)) s)
    (hv : ∃ K ≥ 0, ∀ᶠ x in comap (norm : E → ℝ) atTop, |v x - L| ≤ K * ‖x‖ ^ (-a)) :
    ∃ B ≥ 0, ∀ᶠ x in comap (norm : E → ℝ) atTop,
      |u x / ‖x‖ - L| ≤ B * ‖x‖ ^ (-a) := by
  obtain ⟨K, hK, hK'⟩ := hv
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (((eventually_comap.mp (hu.and hK')).and hd).and (eventually_ge_atTop (1 : ℝ)))
  have hT₁ := (hT T le_rfl).2
  have hT₀ := zero_lt_one.trans_le hT₁
  have hc : ContinuousOn (fun x => u x - L * T) (Metric.sphere (0 : E) T) := by
    apply ContinuousOn.sub _ continuousOn_const
    intro x hx
    exact ((hT T le_rfl).1.1 x (by simpa using hx)).1.continuousWithinAt
  obtain ⟨D, hD⟩ := (isCompact_sphere (0 : E) T).exists_bound_of_continuousOn hc
  let A := K / (1 - a)
  have hA : 0 ≤ A := div_nonneg hK (sub_nonneg.mpr ha₁.le)
  refine ⟨|D| + A, by positivity, ?_⟩
  filter_upwards [tendsto_comap.eventually (eventually_ge_atTop T)] with x hxr
  let r := ‖x‖
  have hr : 0 < r := hT₀.trans_le hxr
  let θ := r⁻¹ • x
  have hθ : ‖θ‖ = 1 := by
    rw [show θ = r⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  have hrec : r • θ = x := by simp [θ, smul_smul, hr.ne']
  have hnorm (t : ℝ) (ht : T ≤ t) : ‖t • θ‖ = t := by
    simp [norm_smul, hθ, abs_of_pos (hT₀.trans_le ht)]
  let w (t : ℝ) := u (t • θ) - L * t
  have dw (t : ℝ) (ht : T ≤ t) : HasDerivAt w (v (t • θ) - L) t := by
    simpa [w, Pi.sub_def] using ((hT t ht).1.2 θ hθ).sub ((hasDerivAt_id t).const_mul L)
  let P (t : ℝ) := |D| + A * t ^ (1 - a)
  have dP (t : ℝ) (ht : T ≤ t) : HasDerivAt P (K * t ^ (-a)) t := by
    have ht₀ : 0 < t := hT₀.trans_le ht
    apply (((Real.hasDerivAt_rpow_const (p := 1 - a) (Or.inl ht₀.ne')).const_mul A).const_add
      |D|).congr_deriv
    dsimp only [A]
    rw [show 1 - a - 1 = -a by ring]
    field_simp [(sub_pos.mpr ha₁).ne']
  have hinit : ‖w T‖ ≤ P T := by
    apply (hD (T • θ) (by simpa using hnorm T le_rfl)).trans
    exact (le_abs_self _).trans (le_add_of_nonneg_right (mul_nonneg hA (Real.rpow_nonneg hT₀.le _)))
  have hw : ‖w r‖ ≤ P r := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun t ht => (dw t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (dw t ht.1).hasDerivWithinAt) hinit
    (fun t ht => (dP t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (dP t ht.1).hasDerivWithinAt)
    (fun t ht => by simpa [Real.norm_eq_abs, hnorm t ht.1] using
      ((hT t ht.1).1.1 (t • θ) (hnorm t ht.1)).2) (x := r) ⟨hxr, le_rfl⟩
  change |u (r • θ) - L * r| ≤ |D| + A * r ^ (1 - a) at hw
  rw [hrec] at hw
  change |u x / r - L| ≤ (|D| + A) * r ^ (-a)
  rw [div_sub' hr.ne', abs_div, abs_of_pos hr, div_le_iff₀ hr, mul_comm r L, mul_assoc,
    ← Real.rpow_add_one hr.ne', show -a + 1 = 1 - a by ring, add_mul]
  exact hw.trans (add_le_add (le_mul_of_one_le_right (abs_nonneg D)
    (Real.one_le_rpow (hT₁.trans hxr) (sub_nonneg.mpr ha₁.le))) le_rfl)
