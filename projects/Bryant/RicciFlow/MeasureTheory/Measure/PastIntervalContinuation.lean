/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Forward continuation of almost-everywhere data on an ancient interval -/
open Set MeasureTheory
namespace MeasureTheory.Measure
variable {μ : Measure ℝ} [NullSingletonClass μ] {P : ℝ → Prop} {b T : ℝ}

/-- A strict extension at every possible endpoint propagates almost-everywhere
data on a past ray up to the target time. No uniform step or measurability of the
predicate is needed. The rational intermediary makes the union at the supremum countable. -/
theorem ae_on_past_ray_of_right_extension (hb : b < T) (hbase : ∀ᵐ t ∂μ, t < b → P t)
    (hext : ∀ c ∈ Ico b T, (∀ᵐ t ∂μ, t < c → P t) → ∃ d > c, ∀ᵐ t ∂μ, t ∈ Ioo c d → P t) :
    ∀ᵐ t ∂μ, t < T → P t := by
  let S := {c : ℝ | (∀ᵐ t ∂μ, t < c → P t) ∧ c ≤ T}
  have hbS : b ∈ S := ⟨hbase,hb.le⟩
  have hne : S.Nonempty := ⟨b,hbS⟩
  have hB : T ∈ upperBounds S := fun _ hc => hc.2
  let c := sSup S
  have hbc : b ≤ c := le_csSup ⟨T,hB⟩ hbS
  have hcT : c ≤ T := csSup_le hne hB
  have hq (q : ℚ) : ∀ᵐ t : ℝ ∂μ, (q : ℝ) < c → t < (q : ℝ) → P t := by
    by_cases h : (q:ℝ) < c
    · obtain ⟨d,hdS,hqd⟩ := exists_lt_of_lt_csSup hne h
      exact hdS.1.mono fun _ hp _ ht => hp (ht.trans hqd)
    · exact Filter.Eventually.of_forall fun _ hc _ => (h hc).elim
  have hc : ∀ᵐ t ∂μ, t < c → P t := by
    filter_upwards [ae_all_iff.mpr hq] with t ht htc
    obtain ⟨q,htq,hqc⟩ := exists_rat_btwn htc
    exact ht q hqc htq
  have heq : c = T := by
    apply hcT.eq_of_not_lt
    intro hlt
    obtain ⟨d,hcd,Hd⟩ := hext c ⟨hbc,hlt⟩ hc
    let u := min T d
    have hcu : c < u := lt_min hlt hcd
    have hnew : u ∈ S := by
      refine ⟨?_,min_le_left _ _⟩
      filter_upwards [hc,Hd,μ.ae_ne c] with t htc htd hne' htu
      rcases lt_or_gt_of_ne hne' with hl | hr
      · exact htc hl
      · exact htd ⟨hr,htu.trans_le (min_le_right _ _)⟩
    exact hcu.not_ge (le_csSup ⟨T,hB⟩ hnew)
  rwa [← heq]

/-- A buffered pointwise conclusion gives every time, including the null set left
by the almost-everywhere continuation. Only a finite interval before each time is tested. -/
theorem forall_on_past_ray_of_buffered_extension (hb : b < T) (hbase : ∀ᵐ t ∂μ, t < b → P t)
    (hext : ∀ c < T, (∀ᵐ t ∂μ, t ∈ Ioo (c - 1) c → P t) →
      ∃ δ > (0 : ℝ), ∀ t ∈ Icc c (c + δ), P t) :
    ∀ t < T, P t := by
  have H := ae_on_past_ray_of_right_extension hb hbase (fun c hc hpre => by
    obtain ⟨δ,hδ,hd⟩ := hext c hc.2 (hpre.mono fun _ ht h => ht h.2)
    exact ⟨c+δ,lt_add_of_pos_right c hδ,Filter.Eventually.of_forall fun t ht =>
      hd t (Ioo_subset_Icc_self ht)⟩)
  intro t ht
  obtain ⟨δ,hδ,hd⟩ := hext t ht (H.mono fun _ hx h => hx (h.2.trans ht))
  exact hd t ⟨le_rfl,le_add_of_nonneg_right hδ.le⟩
end MeasureTheory.Measure
