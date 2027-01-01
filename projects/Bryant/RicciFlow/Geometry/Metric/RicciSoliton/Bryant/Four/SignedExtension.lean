/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-! # Reflection of smooth radial profiles

Glue a profile on a symmetric tip interval to a positive-distance profile.
Their agreement on the overlap gives agreement of germs at both endpoints,
so the signed extension has the same smoothness as either local profile.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantFour

/-- Glue two overlapping smooth functions and reflect with either parity.
Both input functions agree with the extension on neighborhoods of all points
of their respective open domains. -/
theorem exists_signed_extension {e a : ℝ} (ha : 0 < a) (hae : a < e)
    {σ : ℝ} (hσ : σ ^ 2 = 1) {l t : ℝ → ℝ}
    (hl : ContDiffOn ℝ ∞ l (Ioo (-e) e)) (ht : ContDiffOn ℝ ∞ t (Ioi a))
    (hpar : ∀ r, l (-r) = σ * l r) (hm : EqOn l t (Ioo a e)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ r, g (-r) = σ * g r) ∧
      (∀ r ∈ Ioo (-e) e, g =ᶠ[𝓝 r] l) ∧ (∀ r ∈ Ioi a, g =ᶠ[𝓝 r] t) := by
  let g := fun r => if |r| < e then l r else if r < 0 then σ * t (-r) else t r
  have he := ha.trans hae
  have gp (r : ℝ) : g (-r) = σ * g r := by
    dsimp only [g]
    rw [abs_neg]
    by_cases h : |r| < e
    · simpa only [ite_eq_left h] using hpar r
    simp only [ite_eq_right h, neg_neg]
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · rw [ite_eq_left hr, ite_eq_right (by linarith : ¬ -r < 0), ← mul_assoc]
      rw [← sq, hσ, one_mul]
    · exact (h (by simpa using he)).elim
    · rw [ite_eq_right hr.not_gt, ite_eq_left (by linarith : -r < 0)]
  have gl (r : ℝ) (hr : r ∈ Ioo (-e) e) : g =ᶠ[𝓝 r] l := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    exact ite_eq_left (abs_lt.mpr hx)
  have gt (r : ℝ) (hr : r ∈ Ioi a) : g =ᶠ[𝓝 r] t := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
    have hx' : 0 < x := ha.trans hx
    dsimp only [g]
    rw [abs_of_pos hx', ite_eq_right hx'.not_gt]
    by_cases hxe : x < e
    · simpa only [ite_eq_left hxe] using hm ⟨hx, hxe⟩
    · exact ite_eq_right hxe
  refine ⟨g, contDiff_iff_contDiffAt.mpr ?_, gp, gl, gt⟩
  intro r
  by_cases hr : r ∈ Ioo (-e) e
  · exact (hl.contDiffAt (isOpen_Ioo.mem_nhds hr)).congr_of_eventuallyEq (gl r hr)
  by_cases hp : a < r
  · exact (ht.contDiffAt (isOpen_Ioi.mem_nhds hp)).congr_of_eventuallyEq (gt r hp)
  have hn : a < -r := by
    by_contra! hx
    exact hr ⟨by linarith, by linarith⟩
  have refl : g =ᶠ[𝓝 r] fun x => σ * t (-x) := by
    have h := (gt (-r) hn).comp_tendsto (continuousAt_neg (x := r)).tendsto
    filter_upwards [h] with x hx
    change g (-x) = t (-x) at hx
    simpa only [neg_neg, hx] using gp (-x)
  exact (contDiffAt_const.mul ((ht.contDiffAt (isOpen_Ioi.mem_nhds hn)).comp r
    contDiffAt_id.neg)).congr_of_eventuallyEq refl

end BryantFour
