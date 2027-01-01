/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Uniform decay of the logarithmic derivative

A convergent family with uniformly bounded second logarithmic derivatives has
vanishing first logarithmic derivatives. The argument uses a short multiplicative
interval and is uniform in an arbitrary indexing set.
-/

noncomputable section
open Filter Set

namespace BryantBlueprint

private theorem log_derivative_bound {F B : ℝ → ℝ} {L d K s η : ℝ} (hs : 0 < s)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hK : 0 ≤ K) (hd₀ : 0 ≤ d)
    (hd : ∀ t ≥ s, HasDerivAt F (B t / t) t)
    (hb : ∀ t ≥ s, ∃ b, HasDerivAt B b t ∧ |b| ≤ K / t)
    (hF : ∀ t ≥ s, |F t - L| ≤ d) :
    |B s| ≤ 4*d/η + K*η := by
  let y := s + η*s
  have hsy : s < y := lt_add_of_pos_right _ (mul_pos hη hs)
  obtain ⟨c, hc, hmc⟩ := exists_deriv_eq_slope F hsy
    (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ht.1.le).differentiableAt.differentiableWithinAt)
  rw [(hd c hc.1.le).deriv] at hmc
  have hc₀ := hs.trans hc.1
  have hstep : y-s = η*s := by dsimp only [y]; ring
  rw [hstep] at hmc
  have hdiff : |F y - F s| ≤ 2*d := by
    calc
      _ = |(F y-L) - (F s-L)| := by ring_nf
      _ ≤ |F y-L| + |F s-L| := abs_sub _ _
      _ ≤ _ := by linarith only [hF y hsy.le, hF s le_rfl]
  have hc' : c ≤ 2*s := hc.2.le.trans (by
    dsimp only [y]; linarith only [mul_le_mul_of_nonneg_right hη₁ hs.le])
  have hBc : |B c| ≤ 4*d/η := by
    have he := (div_eq_div_iff hc₀.ne' (mul_pos hη hs).ne').mp hmc
    have h := congrArg abs he
    simp only [abs_mul, abs_of_pos hs, abs_of_pos hη, abs_of_pos hc₀] at h
    apply (le_div_iff₀ hη).mpr
    apply (mul_le_mul_iff_left₀ hs).mp
    have h₁ := mul_le_mul hdiff hc' hc₀.le (by positivity)
    nlinarith only [h, h₁]
  have hBdiff : |B c - B s| ≤ K*η := by
    have hB (t) (ht : t ∈ Icc s c) :
        HasDerivWithinAt B (deriv B t) (Icc s c) t := by
      obtain ⟨b, hb', _⟩ := hb t ht.1
      rw [hb'.deriv]
      exact hb'.hasDerivWithinAt
    have hbound (t) (ht : t ∈ Ico s c) : ‖deriv B t‖ ≤ K/s := by
      obtain ⟨b, hb', hle⟩ := hb t ht.1
      rw [hb'.deriv, Real.norm_eq_abs]
      exact hle.trans (div_le_div_of_nonneg_left hK hs ht.1)
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hB hbound c (right_mem_Icc.mpr hc.1.le)
    rw [Real.norm_eq_abs] at h
    apply h.trans
    calc
      _ ≤ K/s * (y-s) := mul_le_mul_of_nonneg_left (sub_le_sub_right hc.2.le s) (by positivity)
      _ = _ := by rw [hstep]; field_simp [hs.ne']
  calc
    _ = |B c - (B c - B s)| := by ring_nf
    _ ≤ |B c| + |B c - B s| := abs_sub _ _
    _ ≤ _ := add_le_add hBc hBdiff

/-- Uniform convergence of all members of a family implies uniform decay of the
logarithmic derivatives when their logarithmic derivatives are uniformly Lipschitz. -/
theorem eventually_log_derivative_small {ι : Type*} {F B : ι → ℝ → ℝ} {L : ι → ℝ}
    {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ᶠ t in atTop, ∀ i, HasDerivAt (F i) (B i t / t) t)
    (hb : ∀ᶠ t in atTop, ∀ i, ∃ b, HasDerivAt (B i) b t ∧ |b| ≤ K / t)
    (hF : ∀ d > 0, ∀ᶠ t in atTop, ∀ i, |F i t - L i| ≤ d) :
    ∀ ε > 0, ∀ᶠ t in atTop, ∀ i, |B i t| ≤ ε := by
  intro ε hε
  let η := min 1 (ε/(2*(K+1)))
  have hk : 0 < 2*(K+1) := by linarith
  have hη : 0 < η := lt_min one_pos (div_pos hε hk)
  have hη₁ : η ≤ 1 := min_le_left ..
  have hη₂ : η * (2*(K+1)) ≤ ε := (le_div_iff₀ hk).mp (min_le_right ..)
  let d := η*ε/8
  have hd₀ : 0 < d := by dsimp only [d]; positivity
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hd.and (hb.and (hF d hd₀)))
  filter_upwards [eventually_ge_atTop R, eventually_gt_atTop (0 : ℝ)] with s hs hs₀
  intro i
  have h := log_derivative_bound hs₀ hη hη₁ hK hd₀.le
    (fun t ht => (hR t (hs.trans ht)).1 i)
    (fun t ht => (hR t (hs.trans ht)).2.1 i)
    (fun t ht => (hR t (hs.trans ht)).2.2 i)
  apply h.trans
  have he : 4*d/η = ε/2 := by dsimp only [d]; field_simp [hη.ne'] ; norm_num
  rw [he]
  linarith only [hη₂, hη]

end BryantBlueprint
