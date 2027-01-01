/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Order.CappedAntitoneInverse
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Actual inverse laws and derivatives of the capped supremum inverse -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace RicciFlow.Analysis

/-- Strict decrease identifies the specified supremum inverse at every interior
value, without assuming continuity of the radius profile at other values. -/
theorem cappedAntitoneInverse_apply_radius {r : ℝ → ℝ} {M s : ℝ}
    (hs : s ∈ Ioo 0 M) (hr : StrictAntiOn r (Icc 0 M)) :
    cappedAntitoneInverse r M (r s) = s := by
  apply le_antisymm
  · apply csSup_le (insert_nonempty 0 _)
    rintro t (rfl | ht)
    · exact hs.1.le
    · by_contra hts
      exact (not_lt_of_ge (hr.antitoneOn ⟨hs.1.le, hs.2.le⟩ ht.1
        (le_of_not_ge hts))) ht.2
  · by_contra h
    have hlow := cappedAntitoneInverse_nonneg r (hs.1.le.trans hs.2.le) (r s)
    obtain ⟨t, hφt, hts⟩ := exists_between (lt_of_not_ge h)
    have ht : t ∈ Icc 0 M := ⟨hlow.trans hφt.le, hts.le.trans hs.2.le⟩
    have hmem : t ∈ insert 0 {a | a ∈ Icc 0 M ∧ r s < r a} :=
      mem_insert_of_mem 0 ⟨ht, hr ht ⟨hs.1.le, hs.2.le⟩ hts⟩
    have hb : BddAbove (insert 0 {a | a ∈ Icc 0 M ∧ r s < r a}) := by
      refine ⟨M, ?_⟩
      rintro a (rfl | ha)
      · exact hs.1.le.trans hs.2.le
      · exact ha.1.2
    exact (not_lt_of_ge (le_csSup hb hmem)) hφt

/-- At an interior inverse value where the radius is continuous, the radius
recovers the original argument. This permits jumps elsewhere in the profile. -/
theorem radius_apply_cappedAntitoneInverse {r : ℝ → ℝ} {M ρ : ℝ}
    (hr : AntitoneOn r (Icc 0 M))
    (hval : cappedAntitoneInverse r M ρ ∈ Ioo 0 M)
    (hc : ContinuousAt r (cappedAntitoneInverse r M ρ)) :
    r (cappedAntitoneInverse r M ρ) = ρ := by
  let a := cappedAntitoneInverse r M ρ
  have ha : a ∈ Ioo 0 M := hval
  apply le_antisymm
  · exact le_of_not_gt (fun h => (lt_irrefl a)
      ((cappedAntitoneInverse_gt_iff ⟨ha.1.le, ha.2⟩ hr hc.continuousWithinAt).mpr h))
  · by_contra h
    have hρ : r a < ρ := lt_of_not_ge h
    have he : ∀ᶠ t in 𝓝[<] a, r t < ρ :=
      mem_nhdsWithin_of_mem_nhds (hc.eventually (eventually_lt_nhds hρ))
    have hl : ∀ᶠ t in 𝓝[<] a, 0 < t :=
      mem_nhdsWithin_of_mem_nhds (eventually_gt_nhds ha.1)
    have hh : ∀ᶠ t in 𝓝[<] a, t < a := self_mem_nhdsWithin
    obtain ⟨t, ⟨htr, ht0⟩, hta⟩ := ((he.and hl).and hh).exists
    have hφ : a ≤ t := by
      apply csSup_le (insert_nonempty 0 _)
      rintro s (rfl | hs)
      · exact ht0.le
      · by_contra hst
        have hts : t ≤ s := (lt_of_not_ge hst).le
        have hrt := hr ⟨ht0.le, hta.le.trans ha.2.le⟩ hs.1 hts
        exact (not_lt_of_ge (hrt.trans htr.le)) hs.2
    exact (not_lt_of_ge hφ) hta

/-- Quantitative decrease gives strict decrease, including the endpoints by
antitonicity, while retaining jumps and the open-interval hypothesis. -/
theorem strictAntiOn_of_decrease_Ioo {r : ℝ → ℝ} {M c : ℝ} (hc : 0 < c)
    (hr : AntitoneOn r (Icc 0 M))
    (hgap : ∀ a ∈ Ioo 0 M, ∀ b ∈ Ioo 0 M, a < b → c * (b - a) ≤ r a - r b) :
    StrictAntiOn r (Icc 0 M) := by
  intro a ha b hb hab
  have hg := antitoneOn_decrease_Icc_of_Ioo hr hgap ha hb hab
  have hp := mul_pos hc (sub_pos.mpr hab)
  linarith

/-- At every regular interior value, the actual capped inverse has the inverse
derivative. Regularity is required only on the open regular-value set. -/
theorem hasDerivAt_cappedAntitoneInverse {r r' : ℝ → ℝ} {M : ℝ} {c : ℝ≥0}
    (hM : 0 ≤ M) (hc : 0 < c) (hr : AntitoneOn r (Icc 0 M))
    (hgap : ∀ a ∈ Ioo 0 M, ∀ b ∈ Ioo 0 M, a < b →
      (c : ℝ) * (b - a) ≤ r a - r b)
    {G : Set ℝ} (hG : IsOpen G) (hGI : G ⊆ Ioo 0 M)
    (hder : ∀ s ∈ G, HasDerivAt r (r' s) s)
    {s : ℝ} (hs : s ∈ G) (hne : r' s ≠ 0) :
    HasDerivAt (cappedAntitoneInverse r M) (r' s)⁻¹ (r s) := by
  have hstrict := strictAntiOn_of_decrease_Ioo hc hr hgap
  have hinv := cappedAntitoneInverse_apply_radius (hGI hs) hstrict
  have hφ := cappedAntitoneInverse_lipschitz_of_Ioo hM hc hr hgap
  have hfg : ∀ᶠ ρ in 𝓝 (r s), r (cappedAntitoneInverse r M ρ) = ρ := by
    have he : ∀ᶠ ρ in 𝓝 (r s), cappedAntitoneInverse r M ρ ∈ G :=
      hφ.continuous.continuousAt.eventually (hG.mem_nhds (hinv.symm ▸ hs))
    filter_upwards [he] with ρ hρ
    exact radius_apply_cappedAntitoneInverse hr (hGI hρ) (hder _ hρ).continuousAt
  apply HasDerivAt.of_local_left_inverse hφ.continuous.continuousAt
    (f := r) (by simpa only [hinv] using hder s hs) hne hfg

/-- The image of the regular-value set is exactly its preimage under the
specified inverse. No global continuity of the radius is used. -/
theorem image_radius_eq_preimage_cappedAntitoneInverse {r : ℝ → ℝ} {M : ℝ}
    (hr : StrictAntiOn r (Icc 0 M)) {G : Set ℝ} (hGI : G ⊆ Ioo 0 M)
    (hc : ∀ s ∈ G, ContinuousAt r s) :
    r '' G = {ρ | cappedAntitoneInverse r M ρ ∈ G} := by
  ext ρ
  constructor
  · rintro ⟨s, hs, rfl⟩
    change cappedAntitoneInverse r M (r s) ∈ G
    rw [cappedAntitoneInverse_apply_radius (hGI hs) hr]
    exact hs
  · intro hρ
    exact ⟨cappedAntitoneInverse r M ρ, hρ,
      radius_apply_cappedAntitoneInverse hr.antitoneOn (hGI hρ) (hc _ hρ)⟩

end RicciFlow.Analysis
