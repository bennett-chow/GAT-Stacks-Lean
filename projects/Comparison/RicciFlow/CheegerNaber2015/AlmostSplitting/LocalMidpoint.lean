/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # A continuous locally midpoint-affine coordinate is affine along an entire segment -/

noncomputable section

open Set Metric

namespace Metric

/-- Local midpoint equality on the real unit interval. Distances select
how far the two symmetric observations may be from their center. -/
def IsLocallyMidpointAffine (f : unitInterval → ℝ) : Prop :=
  ∀ t : unitInterval, ∃ r > 0, ∀ s w : unitInterval,
    dist s t < r → dist w t < r → (s : ℝ) + (w : ℝ) = 2 * (t : ℝ) →
    f s + f w = 2 * f t

private theorem nonpos_of_local_midpoint (f : unitInterval → ℝ) (hf : Continuous f)
    (hmid : IsLocallyMidpointAffine f) (h0 : f 0 ≤ 0) (h1 : f 1 ≤ 0) :
    ∀ s, f s ≤ 0 := by
  obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
  have hmax (s : unitInterval) : f s ≤ f t := ht (mem_univ s)
  suffices f t ≤ 0 from fun s => (hmax s).trans this
  by_contra! hp
  let S := {s : unitInterval | f s = f t}
  have hopen : IsOpen S := by
    apply isOpen_iff.mpr
    intro c hc
    change f c = f t at hc
    have hc0 : 0 < (c : ℝ) := by
      by_contra! hneg
      have he : c = 0 := Subtype.ext (le_antisymm hneg c.property.1)
      rw [he] at hc
      linarith
    have hc1 : (c : ℝ) < 1 := by
      by_contra! hhi
      have he : c = 1 := Subtype.ext (le_antisymm c.property.2 hhi)
      rw [he] at hc
      linarith
    obtain ⟨r, hr, hloc⟩ := hmid c
    let a := min r (min (c : ℝ) (1 - c))
    have ha : 0 < a := lt_min hr (lt_min hc0 (sub_pos.mpr hc1))
    have har : a ≤ r := min_le_left ..
    have hac : a ≤ (c : ℝ) := (min_le_right ..).trans (min_le_left ..)
    have hac' : a ≤ 1 - (c : ℝ) := (min_le_right ..).trans (min_le_right ..)
    refine ⟨a, ha, ?_⟩
    intro s hs
    have habs : |(s : ℝ) - c| < a := hs
    obtain ⟨hleft,hright⟩ := abs_lt.mp habs
    let w : unitInterval := ⟨2 * (c : ℝ) - s, by constructor <;> linarith⟩
    have hw : dist w c < r := by
      change |2 * (c : ℝ) - s - c| < r
      rw [show 2 * (c : ℝ) - s - c = -((s : ℝ) - c) by ring, abs_neg]
      exact habs.trans_le har
    have h := hloc s w (habs.trans_le har) hw (by dsimp [w]; ring)
    change f s = f t
    linarith [hmax s, hmax w]
  have hclosed : IsClosed S := isClosed_eq hf continuous_const
  have hfull := (show IsClopen S from ⟨hclosed, hopen⟩).eq_univ ⟨t, rfl⟩
  have hmem : (0 : unitInterval) ∈ S := hfull ▸ mem_univ _
  change f 0 = f t at hmem
  linarith

/-- A continuous locally midpoint-affine scalar function on a segment
agrees with the linear interpolation of its two endpoint values. -/
theorem IsLocallyMidpointAffine.eq_linear_interpolation {f : unitInterval → ℝ}
    (h : IsLocallyMidpointAffine f) (hf : Continuous f) (s : unitInterval) :
    f s = (1 - (s : ℝ)) * f 0 + (s : ℝ) * f 1 := by
  let g (t : unitInterval) := f t - ((1 - (t : ℝ)) * f 0 + (t : ℝ) * f 1)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have h0 : g 0 = 0 := by simp [g]
  have h1 : g 1 = 0 := by simp [g]
  have hm : IsLocallyMidpointAffine g := by
    intro t
    obtain ⟨r, hr, ht⟩ := h t
    refine ⟨r, hr, fun a b ha hb he => ?_⟩
    dsimp only [g]
    have hval := ht a b ha hb he
    have hA := congrArg (fun z : ℝ => z * f 0) he
    have hB := congrArg (fun z : ℝ => z * f 1) he
    linarith only [hval, hA, hB]
  have hn : IsLocallyMidpointAffine (fun t => -g t) := by
    intro t
    obtain ⟨r, hr, ht⟩ := hm t
    exact ⟨r, hr, fun a b ha hb he => by linarith [ht a b ha hb he]⟩
  have hle := nonpos_of_local_midpoint g hg hm h0.le h1.le s
  have hge := nonpos_of_local_midpoint (fun t => -g t) hg.neg hn
    (by simp [h0]) (by simp [h1]) s
  change f s - _ ≤ 0 at hle
  change -(f s - _) ≤ 0 at hge
  linarith

end Metric
