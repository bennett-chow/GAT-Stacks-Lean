import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Explicit straightening of the reentrant boundary at a plumbing seam. -/
noncomputable section
open Set Topology
namespace Smoothability.EightPlumbing

/-- Relative to the two unit radii, the plumbed region is min(a,b) ≤ 0. The radial
difference and the lesser radial excess give a genuine global straightening of this corner. -/
def radialCorner : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (z.1 - z.2, min z.1 z.2)
  invFun z := (z.2 + max z.1 0, z.2 + max (-z.1) 0)
  left_inv := by
    rintro ⟨a, b⟩
    change (min a b + max (a - b) 0, min a b + max (-(a - b)) 0) = _
    by_cases h : a ≤ b
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), max_eq_left (by linarith)]
      exact Prod.ext (by ring) (by ring)
    · have hba := le_of_not_ge h
      rw [min_eq_right hba, max_eq_left (sub_nonneg.mpr hba), max_eq_right (by linarith)]
      exact Prod.ext (by ring) (by ring)
  right_inv := by
    rintro ⟨d, m⟩
    change ((m + max d 0) - (m + max (-d) 0), min (m + max d 0) (m + max (-d) 0)) = _
    by_cases h : 0 ≤ d
    · rw [max_eq_left h, max_eq_right (by linarith), add_zero, min_eq_right (by linarith)]
      exact Prod.ext (by ring) rfl
    · have hn := le_of_not_ge h
      rw [max_eq_right hn, max_eq_left (by linarith), add_zero, min_eq_left (by linarith)]
      exact Prod.ext (by ring) rfl
  continuous_toFun := (continuous_fst.sub continuous_snd).prodMk (continuous_fst.min continuous_snd)
  continuous_invFun := (continuous_snd.add (continuous_fst.max continuous_const)).prodMk
    (continuous_snd.add (continuous_fst.neg.max continuous_const))

/-- The union of the two closed radial sides of the seam is modeled by a single half-plane. -/
theorem radialCorner_halfPlane (a b : ℝ) :
    (radialCorner (a, b)).2 ≤ 0 ↔ a ≤ 0 ∨ b ≤ 0 := min_le_iff

/-- The physical boundary is where one radial excess is zero and the other is nonnegative. -/
theorem radialCorner_face (a b : ℝ) :
    (radialCorner (a, b)).2 = 0 ↔ (a = 0 ∧ 0 ≤ b) ∨ (b = 0 ∧ 0 ≤ a) := by
  change min a b = 0 ↔ _
  by_cases h : a ≤ b
  · rw [min_eq_left h]
    constructor
    · intro he
      exact Or.inl ⟨he, he ▸ h⟩
    · rintro (⟨he, _⟩ | ⟨he, ha⟩)
      · exact he
      · linarith
  · have hba := le_of_not_ge h
    rw [min_eq_right hba]
    constructor
    · intro he
      exact Or.inr ⟨he, he ▸ hba⟩
    · rintro (⟨he, hb⟩ | ⟨he, _⟩)
      · linarith
      · exact he

end Smoothability.EightPlumbing
