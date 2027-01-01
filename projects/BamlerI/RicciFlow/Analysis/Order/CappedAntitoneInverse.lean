/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A capped generalized inverse for decreasing profiles

The inverse is a specified real supremum, with zero adjoined to the defining set.
Its elementary order laws require no regularity. Right continuity supplies the
strict-superlevel identity. A quantitative decrease bound gives a global
Lipschitz bound, even when the original profile has downward jumps.

This construction is useful for radial rearrangement with plateau values. It
contains no measure, manifold, or equimeasurability claim.
-/

open Set Filter
open scoped Topology

namespace RicciFlow.Analysis

/-- The upper generalized inverse of a real profile on `[0, M]`, capped between
zero and `M` when `0 ≤ M`. The defining set always contains zero. -/
noncomputable def cappedAntitoneInverse (r : ℝ → ℝ) (M ρ : ℝ) : ℝ :=
  sSup (insert 0 {s | s ∈ Icc 0 M ∧ ρ < r s})

private theorem inverseSet_bddAbove (r : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M) (ρ : ℝ) :
    BddAbove (insert 0 {s | s ∈ Icc 0 M ∧ ρ < r s}) := by
  refine ⟨M, ?_⟩
  rintro s (rfl | hs)
  · exact hM
  · exact hs.1.2

/-- The adjoined zero gives a nonnegative inverse value. -/
theorem cappedAntitoneInverse_nonneg (r : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M) (ρ : ℝ) :
    0 ≤ cappedAntitoneInverse r M ρ :=
  le_csSup (inverseSet_bddAbove r hM ρ) (mem_insert 0 _)

/-- Every inverse value is bounded above by the cap. -/
theorem cappedAntitoneInverse_le (r : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M) (ρ : ℝ) :
    cappedAntitoneInverse r M ρ ≤ M := by
  apply csSup_le (insert_nonempty 0 _)
  rintro s (rfl | hs)
  · exact hM
  · exact hs.1.2

/-- The inverse is antitone in its radius parameter, even for an arbitrary profile. -/
theorem cappedAntitoneInverse_antitone (r : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    Antitone (cappedAntitoneInverse r M) := by
  intro x y hxy
  apply csSup_le_csSup (inverseSet_bddAbove r hM x) (insert_nonempty 0 _)
  rintro s (rfl | hs)
  · exact mem_insert 0 _
  · exact mem_insert_of_mem 0 ⟨hs.1, hxy.trans_lt hs.2⟩

/-- An antitone profile gives inverse value zero at and beyond its initial radius. -/
theorem cappedAntitoneInverse_eq_zero_of_ge
    {r : ℝ → ℝ} {M ρ : ℝ} (hM : 0 ≤ M)
    (hr : AntitoneOn r (Icc 0 M)) (hρ : r 0 ≤ ρ) :
    cappedAntitoneInverse r M ρ = 0 := by
  apply le_antisymm _ (cappedAntitoneInverse_nonneg r hM ρ)
  apply csSup_le (insert_nonempty 0 _)
  rintro s (rfl | hs)
  · exact le_rfl
  · exact False.elim ((not_lt_of_ge ((hr ⟨le_rfl, hM⟩ hs.1 hs.1.1).trans hρ)) hs.2)

/-- Right continuity gives the exact strict-superlevel identity, including jumps
of the original profile and the lower value endpoint. -/
theorem cappedAntitoneInverse_gt_iff
    {r : ℝ → ℝ} {M ρ s : ℝ} (hs : s ∈ Ico 0 M)
    (hr : AntitoneOn r (Icc 0 M)) (hc : ContinuousWithinAt r (Ioi s) s) :
    s < cappedAntitoneInverse r M ρ ↔ ρ < r s := by
  have hM : 0 ≤ M := hs.1.trans hs.2.le
  constructor
  · intro h
    obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup (insert_nonempty 0 _) h
    rcases ht with rfl | ht
    · exact False.elim ((not_lt_of_ge hs.1) hst)
    · exact ht.2.trans_le (hr ⟨hs.1, hs.2.le⟩ ht.1 hst.le)
  · intro hρ
    have hval : ∀ᶠ t in 𝓝[>] s, ρ < r t := hc.eventually (eventually_gt_nhds hρ)
    have hupper : ∀ᶠ t in 𝓝[>] s, t < M :=
      mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hs.2)
    have hlower : ∀ᶠ t in 𝓝[>] s, s < t := self_mem_nhdsWithin
    obtain ⟨t, ⟨hst, htM⟩, htρ⟩ := ((hlower.and hupper).and hval).exists
    exact hst.trans_le (le_csSup (inverseSet_bddAbove r hM ρ)
      (mem_insert_of_mem 0 ⟨⟨hs.1.trans hst.le, htM.le⟩, htρ⟩))

/-- If every value below the cap is admissible, the inverse equals the cap.
This also covers the zero cap and the constant extension to negative radii. -/
theorem cappedAntitoneInverse_eq_cap
    {r : ℝ → ℝ} {M ρ : ℝ} (hM : 0 ≤ M)
    (hr : ∀ s ∈ Ico 0 M, ρ < r s) :
    cappedAntitoneInverse r M ρ = M := by
  apply le_antisymm (cappedAntitoneInverse_le r hM ρ)
  by_contra h
  obtain ⟨s, hlow, hhigh⟩ := exists_between (lt_of_not_ge h)
  have hs : s ∈ Ico 0 M :=
    ⟨(cappedAntitoneInverse_nonneg r hM ρ).trans hlow.le, hhigh⟩
  have hle := le_csSup (inverseSet_bddAbove r hM ρ)
    (mem_insert_of_mem 0 ⟨⟨hs.1, hs.2.le⟩, hr s hs⟩)
  exact (not_lt_of_ge hle) hlow

/-- A quantitative decrease bound controls increments of the generalized inverse.
No continuity assumption on the profile is needed. -/
theorem cappedAntitoneInverse_sub_le
    {r : ℝ → ℝ} {M c x y : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (hr : ∀ a ∈ Icc 0 M, ∀ b ∈ Icc 0 M, a < b → c * (b - a) ≤ r a - r b)
    (hxy : x ≤ y) :
    cappedAntitoneInverse r M x - cappedAntitoneInverse r M y ≤ (y - x) / c := by
  have hD : 0 ≤ (y - x) / c := div_nonneg (sub_nonneg.mpr hxy) hc.le
  have hy0 := cappedAntitoneInverse_nonneg r hM y
  suffices h : cappedAntitoneInverse r M x ≤ cappedAntitoneInverse r M y + (y - x) / c by
    linarith
  apply csSup_le (insert_nonempty 0 _)
  rintro s (rfl | hs)
  · exact add_nonneg hy0 hD
  · by_contra h
    have hgap : cappedAntitoneInverse r M y < s - (y - x) / c := by linarith
    obtain ⟨t, hyt, hts⟩ := exists_between hgap
    have ht0 : 0 ≤ t := hy0.trans hyt.le
    have hts' : t < s := lt_of_lt_of_le hts (sub_le_self _ hD)
    have htM : t ≤ M := hts'.le.trans hs.1.2
    have hrt : r t ≤ y := by
      by_contra hrt
      have hle : t ≤ cappedAntitoneInverse r M y :=
        le_csSup (inverseSet_bddAbove r hM y)
          (mem_insert_of_mem 0 ⟨⟨ht0, htM⟩, lt_of_not_ge hrt⟩)
      exact (not_lt_of_ge hle) hyt
    have hdec := hr t ⟨ht0, htM⟩ s hs.1 hts'
    have hdiff : (y - x) / c < s - t := by linarith
    have hlarge := (div_lt_iff₀ hc).mp hdiff
    nlinarith [hs.2]

/-- The generalized inverse of a profile decreasing at least at rate `c` is
globally Lipschitz with constant `c⁻¹`; downward jumps are permitted. -/
theorem cappedAntitoneInverse_lipschitz
    {r : ℝ → ℝ} {M : ℝ} {c : NNReal} (hM : 0 ≤ M) (hc : 0 < c)
    (hr : ∀ a ∈ Icc 0 M, ∀ b ∈ Icc 0 M, a < b → (c : ℝ) * (b - a) ≤ r a - r b) :
    LipschitzWith c⁻¹ (cappedAntitoneInverse r M) := by
  have hc' : 0 < (c : ℝ) := hc
  apply LipschitzWith.of_le_add_mul
  intro x y
  rcases le_total x y with hxy | hyx
  · have h := cappedAntitoneInverse_sub_le hM hc' hr hxy
    have hd : dist x y = y - x := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    rw [hd, NNReal.coe_inv]
    rw [div_eq_mul_inv, mul_comm] at h
    linarith
  · exact (cappedAntitoneInverse_antitone r hM hyx).trans
      (le_add_of_nonneg_right (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg))

/-- For an antitone function, a linear decrease bound in an open interval extends
to its closed endpoints without any continuity assumption. -/
theorem antitoneOn_decrease_Icc_of_Ioo
    {r : ℝ → ℝ} {l u c a b : ℝ}
    (hr : AntitoneOn r (Icc l u))
    (hgap : ∀ s ∈ Ioo l u, ∀ t ∈ Ioo l u, s < t → c * (t - s) ≤ r s - r t)
    (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (hab : a < b) :
    c * (b - a) ≤ r a - r b := by
  have hinner : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2),
      c * ((b - δ * (b - a)) - (a + δ * (b - a))) ≤ r a - r b := by
    intro δ hδ
    have hpos : 0 < δ * (b - a) := mul_pos hδ.1 (sub_pos.mpr hab)
    have hhalf : δ * (b - a) < (b - a) / 2 := by
      nlinarith [mul_lt_mul_of_pos_right hδ.2 (sub_pos.mpr hab)]
    have hs : a + δ * (b - a) ∈ Ioo l u := by constructor <;> linarith [ha.1, hb.2]
    have ht : b - δ * (b - a) ∈ Ioo l u := by constructor <;> linarith [ha.1, hb.2]
    have hst : a + δ * (b - a) < b - δ * (b - a) := by linarith
    have h1 := hgap _ hs _ ht hst
    have h2 := hr ha ⟨hs.1.le, hs.2.le⟩ (by linarith)
    have h3 := hr ⟨ht.1.le, ht.2.le⟩ hb (by linarith)
    linarith
  have hcont : Continuous (fun δ : ℝ => c * ((b - δ * (b - a)) - (a + δ * (b - a)))) :=
    continuous_const.mul ((continuous_const.sub (continuous_id.mul continuous_const)).sub
      (continuous_const.add (continuous_id.mul continuous_const)))
  have hzero : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) (1 / 2)) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1 / 2)]
    constructor <;> norm_num
  have h := le_on_closure hinner hcont.continuousOn continuousOn_const hzero
  simpa using h

/-- An interior decrease estimate suffices for the global inverse Lipschitz bound,
provided the original profile is antitone through both endpoints. -/
theorem cappedAntitoneInverse_lipschitz_of_Ioo
    {r : ℝ → ℝ} {M : ℝ} {c : NNReal} (hM : 0 ≤ M) (hc : 0 < c)
    (hr : AntitoneOn r (Icc 0 M))
    (hgap : ∀ a ∈ Ioo 0 M, ∀ b ∈ Ioo 0 M, a < b → (c : ℝ) * (b - a) ≤ r a - r b) :
    LipschitzWith c⁻¹ (cappedAntitoneInverse r M) :=
  cappedAntitoneInverse_lipschitz hM hc fun _ ha _ hb hab =>
    antitoneOn_decrease_Icc_of_Ioo hr hgap ha hb hab

/-- The canonical inverse with all laws needed for radial rearrangement. The same
supremum formula handles negative radii, and the zero cap is allowed. This is a
scalar construction theorem; it makes no geometric or measure-theoretic claim. -/
theorem cappedAntitoneInverse_spec
    {r : ℝ → ℝ} {M : ℝ} {c : NNReal} (hM : 0 ≤ M) (hc : 0 < c)
    (hr : AntitoneOn r (Icc 0 M))
    (hcont : ∀ s ∈ Ico 0 M, ContinuousWithinAt r (Ioi s) s)
    (hpos : ∀ s ∈ Ico 0 M, 0 < r s)
    (hgap : ∀ a ∈ Ioo 0 M, ∀ b ∈ Ioo 0 M, a < b → (c : ℝ) * (b - a) ≤ r a - r b) :
    LipschitzWith c⁻¹ (cappedAntitoneInverse r M) ∧
    Antitone (cappedAntitoneInverse r M) ∧
    (∀ ρ, cappedAntitoneInverse r M ρ ∈ Icc 0 M) ∧
    (∀ ρ ≤ 0, cappedAntitoneInverse r M ρ = M) ∧
    (∀ ρ, r 0 ≤ ρ → cappedAntitoneInverse r M ρ = 0) ∧
    (∀ s ∈ Ico 0 M, ∀ ρ, s < cappedAntitoneInverse r M ρ ↔ ρ < r s) := by
  refine ⟨cappedAntitoneInverse_lipschitz_of_Ioo hM hc hr hgap,
    cappedAntitoneInverse_antitone r hM, ?_, ?_, ?_, ?_⟩
  · intro ρ
    exact ⟨cappedAntitoneInverse_nonneg r hM ρ, cappedAntitoneInverse_le r hM ρ⟩
  · intro ρ hρ
    exact cappedAntitoneInverse_eq_cap hM fun s hs => hρ.trans_lt (hpos s hs)
  · intro ρ hρ
    exact cappedAntitoneInverse_eq_zero_of_ge hM hr hρ
  · intro s hs ρ
    exact cappedAntitoneInverse_gt_iff hs hr (hcont s hs)

end RicciFlow.Analysis
