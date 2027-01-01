/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! # Sharp positive-time Riccati bound without zero-time data -/

set_option autoImplicit false
open Set
namespace RicciFlow.Analysis.Calculus
/-- A backward Riccati subsolution on positive times has the sharp reciprocal
upper bound, with no assumption or value at time zero. -/
theorem le_inv_mul_of_riccati {f f' : ℝ → ℝ} {T c : ℝ}
    (hT : 0 < T) (hc : 0 < c)
    (hd : ∀ r ∈ Ioc 0 T, HasDerivWithinAt f (f' r) (Ioc 0 T) r)
    (hineq : ∀ r ∈ Ioo 0 T, f' r ≤ -c * f r ^ 2) :
    f T ≤ 1 / (c * T) := by
  have hf : ContinuousOn f (Ioc 0 T) := fun r hr => (hd r hr).continuousWithinAt
  have hdr (r : ℝ) (hr : r ∈ Ioo 0 T) : HasDerivAt f (f' r) r :=
    (hd r ⟨hr.1, hr.2.le⟩).hasDerivAt (Ioc_mem_nhds hr.1 hr.2)
  have hanti : AntitoneOn f (Ioc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 T) hf
    · intro r hr
      rw [interior_Ioc] at hr
      exact (hdr r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ioc] at hr
      rw [(hdr r hr).deriv]
      exact (hineq r hr).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
        (sq_nonneg _))
  by_cases hpos : 0 < f T
  · have hp (r : ℝ) (hr : r ∈ Ioc 0 T) : 0 < f r :=
      hpos.trans_le (hanti hr ⟨hT,le_rfl⟩ hr.2)
    have hg : ContinuousOn (fun r => (f r)⁻¹) (Ioc 0 T) :=
      hf.inv₀ (fun r hr => (hp r hr).ne')
    have hg' (r : ℝ) (hr : r ∈ Ioo 0 T) :
        HasDerivAt (fun r => (f r)⁻¹) (-f' r / (f r)^2) r :=
      (hdr r hr).inv (hp r ⟨hr.1,hr.2.le⟩).ne'
    have hgrowth (r : ℝ) (hr : r ∈ Ioc 0 T) :
        c * (T - r) ≤ (f T)⁻¹ - (f r)⁻¹ := by
      apply (convex_Ioc 0 T).mul_sub_le_image_sub_of_le_deriv hg
      · intro q hq
        rw [interior_Ioc] at hq
        exact (hg' q hq).differentiableAt.differentiableWithinAt
      · intro q hq
        rw [interior_Ioc] at hq
        rw [(hg' q hq).deriv]
        apply (le_div_iff₀ (sq_pos_of_pos (hp q ⟨hq.1,hq.2.le⟩))).mpr
        linarith [hineq q hq]
      · exact hr
      · exact ⟨hT,le_rfl⟩
      · exact hr.2
    have hinv : c * T ≤ (f T)⁻¹ := by
      apply le_of_forall_pos_le_add
      intro ε hε
      let r := min (T / 2) (ε / (2 * c))
      have hrpos : 0 < r := lt_min (by positivity) (by positivity)
      have hrT : r ≤ T := (min_le_left _ _).trans (by linarith)
      have hrc : c * r ≤ ε / 2 := by
        have hh := (le_div_iff₀ (show 0 < 2 * c by positivity)).mp
          (show r ≤ ε / (2 * c) from min_le_right _ _)
        nlinarith
      have hh := hgrowth r ⟨hrpos,hrT⟩
      have hri : 0 ≤ (f r)⁻¹ := (inv_pos.mpr (hp r ⟨hrpos,hrT⟩)).le
      nlinarith
    exact (le_one_div (mul_pos hc hT) hpos).mp (by simpa only [one_div] using hinv)
  · exact (le_of_not_gt hpos).trans (by positivity)
end RicciFlow.Analysis.Calculus
