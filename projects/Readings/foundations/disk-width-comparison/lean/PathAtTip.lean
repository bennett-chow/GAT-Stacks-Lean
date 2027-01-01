/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Length comparison for paths through collapsed regions

The incoming and outgoing paths can take values in different spaces.
The hypothesis off the contact set bounds the distance of two images
by a multiple of the incoming variation on their own subinterval.
There is no restriction on how many times the path meets the tip.
-/

open Set
open scoped ENNReal

noncomputable section

namespace RicciFlow.Poincare.PathAtTip

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
  {u : ℝ → X} {v : ℝ → Y} {C : ℝ≥0∞} {a b : ℝ}

/-- Inside U, all times in the closed set T map to the same tip.
Only a closed interval avoiding T needs an endpoint estimate. -/
def OneTipOn (u : ℝ → X) (v : ℝ → Y) (C : ℝ≥0∞) (U : Set ℝ) : Prop :=
  ∃ (T : Set ℝ) (p : Y), IsClosed T ∧ (∀ t ∈ U ∩ T, v t = p) ∧
    ∀ s t : ℝ, s ≤ t → Icc s t ⊆ U → Disjoint (Icc s t) T →
      edist (v s) (v t) ≤ C * eVariationOn u (Icc s t)

-- BEGIN READER first_last
/-- Only the initial and final arcs are needed to bound the endpoint distance. -/
theorem first_last {r w : ℝ} (har : a ≤ r) (hrw : r ≤ w) (hwb : w ≤ b)
    (hv : ContinuousOn v (Icc a b)) (heq : v r = v w)
    (hleft : ∀ t ∈ Ico a r, edist (v a) (v t) ≤ C * eVariationOn u (Icc a t))
    (hright : ∀ t ∈ Ioc w b, edist (v t) (v b) ≤ C * eVariationOn u (Icc t b)) :
    edist (v a) (v b) ≤ C * (eVariationOn u (Icc a r) + eVariationOn u (Icc w b)) := by
  have hl : edist (v a) (v r) ≤ C * eVariationOn u (Icc a r) := by
    rcases har.eq_or_lt with h | h
    · simp [h]
    have hc : ContinuousOn (fun t => edist (v a) (v t)) (closure (Ico a r)) := by
      rw [closure_Ico h.ne]
      exact continuous_edist.comp_continuousOn
        (continuousOn_const.prodMk (hv.mono (Icc_subset_Icc_right (hrw.trans hwb))))
    refine le_on_closure (g := fun _ => C * eVariationOn u (Icc a r))
      (fun t ht => (hleft t ht).trans ?_) hc continuousOn_const (x := r) ?_
    · exact mul_le_mul_of_nonneg_left (eVariationOn.mono u
        (Icc_subset_Icc_right ht.2.le)) zero_le
    · rw [closure_Ico h.ne]
      exact ⟨har, le_rfl⟩
  have hr : edist (v w) (v b) ≤ C * eVariationOn u (Icc w b) := by
    rcases hwb.eq_or_lt with h | h
    · simp [h]
    have hc : ContinuousOn (fun t => edist (v t) (v b)) (closure (Ioc w b)) := by
      rw [closure_Ioc h.ne]
      exact continuous_edist.comp_continuousOn
        ((hv.mono (Icc_subset_Icc_left (har.trans hrw))).prodMk continuousOn_const)
    refine le_on_closure (g := fun _ => C * eVariationOn u (Icc w b))
      (fun t ht => (hright t ht).trans ?_) hc continuousOn_const (x := w) ?_
    · exact mul_le_mul_of_nonneg_left (eVariationOn.mono u
        (Icc_subset_Icc_left ht.1.le)) zero_le
    · rw [closure_Ioc h.ne]
      exact ⟨le_rfl, hwb⟩
  rw [mul_add]
  rw [← heq] at hr
  exact (edist_triangle (v a) (v r) (v b)).trans (add_le_add hl hr)
-- END READER first_last

-- BEGIN READER across_tip
/-- Extract the two extreme contacts by compactness, even for an interval of contacts. -/
theorem across_tip {U : Set ℝ} (hab : a ≤ b) (hU : Icc a b ⊆ U)
    (hv : ContinuousOn v (Icc a b)) (h : OneTipOn u v C U) :
    edist (v a) (v b) ≤ C * eVariationOn u (Icc a b) := by
  obtain ⟨T, p, hclosed, htip, hoff⟩ := h
  by_cases meet : (Icc a b ∩ T).Nonempty
  · have compact : IsCompact (Icc a b ∩ T) := isCompact_Icc.inter_right hclosed
    obtain ⟨r, hr⟩ := compact.exists_isLeast meet
    obtain ⟨w, hw⟩ := compact.exists_isGreatest meet
    have hrw : r ≤ w := hr.2 hw.1
    have heq : v r = v w := (htip r ⟨hU hr.1.1, hr.1.2⟩).trans
      (htip w ⟨hU hw.1.1, hw.1.2⟩).symm
    have hadd : eVariationOn u (Icc a r) + eVariationOn u (Icc r b) =
        eVariationOn u (Icc a b) := by
      simpa only [univ_inter] using eVariationOn.Icc_add_Icc u hr.1.1.1 hr.1.1.2 (mem_univ r)
    refine (first_last (u := u) (C := C) hr.1.1.1 hrw hw.1.1.2 hv heq ?_ ?_).trans ?_
    · intro t ht
      have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right (ht.2.le.trans hr.1.1.2)
      refine hoff a t ht.1 (sub.trans hU) (disjoint_left.mpr ?_)
      exact fun z hz hzT => ht.2.not_ge ((hr.2 ⟨sub hz, hzT⟩).trans hz.2)
    · intro t ht
      have sub : Icc t b ⊆ Icc a b := Icc_subset_Icc_left (hw.1.1.1.trans ht.1.le)
      refine hoff t b ht.2 (sub.trans hU) (disjoint_left.mpr ?_)
      exact fun z hz hzT => ht.1.not_ge (hz.1.trans (hw.2 ⟨sub hz, hzT⟩))
    · rw [← hadd]
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (eVariationOn.mono u (Icc_subset_Icc_left hrw))) zero_le
  · exact hoff a b hab hU (disjoint_left.mpr fun z hz hzT => meet ⟨z, hz, hzT⟩)
-- END READER across_tip

-- BEGIN READER variation_of_one_tip
/-- Apply the endpoint estimate again on every part of every partition. -/
theorem variation_of_one_tip {U : Set ℝ} (hU : Icc a b ⊆ U)
    (hv : ContinuousOn v (Icc a b)) (h : OneTipOn u v C U) :
    eVariationOn v (Icc a b) ≤ C * eVariationOn u (Icc a b) := by
  apply iSup_le
  rintro ⟨n, t, ht, hs⟩
  have sub (i : ℕ) : Icc (t i) (t (i + 1)) ⊆ Icc a b :=
    Icc_subset_Icc (hs i).1 (hs (i + 1)).2
  calc
    _ ≤ ∑ i ∈ Finset.range n, C * eVariationOn u (Icc (t i) (t (i + 1))) := by
      refine Finset.sum_le_sum fun i _ => ?_
      change edist (v (t (i + 1))) (v (t i)) ≤ _
      rw [edist_comm]
      exact across_tip (ht (Nat.le_succ i)) ((sub i).trans hU) (hv.mono (sub i)) h
    _ = C * eVariationOn u (Icc (t 0) (t n)) := by rw [← Finset.mul_sum, eVariationOn.sum' u ht]
    _ ≤ _ := mul_le_mul_of_nonneg_left (eVariationOn.mono u
      (Icc_subset_Icc (hs 0).1 (hs n).2)) zero_le
-- END READER variation_of_one_tip

-- BEGIN READER variation_of_local_tips
/-- The tip and contact set may change between neighborhoods. Keep the same C. -/
theorem variation_of_local_tips (hab : a ≤ b) (hv : ContinuousOn v (Icc a b))
    (h : ∀ t ∈ Icc a b, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ OneTipOn u v C (U ∩ Icc a b)) :
    eVariationOn v (Icc a b) ≤ C * eVariationOn u (Icc a b) := by
  choose U ho hm hloc using fun t : Icc a b => h t t.property
  obtain ⟨t, ha, ht, ⟨n, hn⟩, hcover⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab
      (c := fun i => Subtype.val ⁻¹' U i)
      (fun i => (ho i).preimage continuous_subtype_val)
      (fun i _ => mem_iUnion.mpr ⟨i, hm i⟩)
  let s : ℕ → ℝ := fun i => t i
  have hs : Monotone s := fun _ _ hij => ht hij
  have hsa : s 0 = a := ha
  have hsb : s n = b := hn n le_rfl
  have piece (i : ℕ) : eVariationOn v (Icc (s i) (s (i + 1))) ≤
      C * eVariationOn u (Icc (s i) (s (i + 1))) := by
    obtain ⟨j, hj⟩ := hcover i
    have sub : Icc (s i) (s (i + 1)) ⊆ Icc a b :=
      Icc_subset_Icc (t i).property.1 (t (i + 1)).property.2
    refine variation_of_one_tip ?_ (hv.mono sub) (hloc j)
    intro z hz
    exact ⟨hj (show (⟨z, sub hz⟩ : Icc a b) ∈ Icc (t i) (t (i + 1)) from hz), sub hz⟩
  calc
    _ = ∑ i ∈ Finset.range n, eVariationOn v (Icc (s i) (s (i + 1))) := by
      rw [eVariationOn.sum' v hs, hsa, hsb]
    _ ≤ ∑ i ∈ Finset.range n, C * eVariationOn u (Icc (s i) (s (i + 1))) :=
      Finset.sum_le_sum fun i _ => piece i
    _ = _ := by rw [← Finset.mul_sum, eVariationOn.sum' u hs, hsa, hsb]
-- END READER variation_of_local_tips

end RicciFlow.Poincare.PathAtTip
