/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Quantitative two-segment detours around countable obstacles

In dimension at least two, countably many obstacles can be avoided inside an
open convex region with arbitrarily small excess over the original chord length.
The transverse-parameter argument retains the given norm and actual segments.
-/

open Set Metric
open scoped Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem countable_bad_segments {s : Set E} (hs : s.Countable)
    (c x y : E) (hy : LinearIndependent ℝ ![x, y]) (hc : c + x ∉ s) :
    Set.Countable {t : ℝ | (segment ℝ (c + x) (c + t • y) ∩ s).Nonempty} := by
  apply countable_ofPred_nonempty_of_disjoint _ (fun t ↦ inter_subset_right) hs
  intro t t' htt'
  apply disjoint_iff_inter_eq_empty.2
  have hn : {c + x} ∩ s = ∅ := by simpa only [singleton_inter_eq_empty] using hc
  rw [inter_assoc, inter_comm s, inter_assoc, inter_self, ← inter_assoc,
    ← subset_empty_iff, ← hn]
  apply inter_subset_inter_left
  exact (segment_inter_eq_endpoint_of_linearIndependent_of_ne hy htt'.symm c).subset

/-- Countably many obstacles admit two-segment detours of arbitrarily small excess length
inside the same open convex region. -/
theorem Set.Countable.exists_segment_detour {s U : Set E} (hs : s.Countable)
    (hdim : 1 < Module.rank ℝ E) (hU : IsOpen U) (hconv : Convex ℝ U)
    {a b : E} (ha : a ∈ U \ s) (hb : b ∈ U \ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ U \ s, segment ℝ a z ⊆ U \ s ∧ segment ℝ z b ⊆ U \ s ∧
      dist a z + dist z b < dist a b + ε := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨a, ha, by simpa using ha, by simpa using ha, by simpa using hε⟩
  let c := (2 : ℝ)⁻¹ • (a + b)
  let x := (2 : ℝ)⁻¹ • (b - a)
  have ia : c - x = a := by dsimp [c, x]; module
  have ib : c + x = b := by dsimp [c, x]; module
  have hx : x ≠ 0 := by simpa [x] using sub_ne_zero.mpr hab.symm
  obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_rank hdim hx
  have hm : c = midpoint ℝ a b := by rw [midpoint_eq_smul_add, invOf_eq_inv]
  have hc : c ∈ U := hm ▸ hconv.midpoint_mem ha.1 hb.1
  have hd : dist a c + dist c b = dist a b := by
    rw [hm, dist_left_midpoint, dist_midpoint_right]
    norm_num
    ring
  have hbads₁ := countable_bad_segments hs c x y hy (by simpa [ib] using hb.2)
  have hy' : LinearIndependent ℝ ![-x, y] := by
    convert! hy.units_smul ![-1, 1]
    simp [← List.ofFn_inj]
  have hbads₂ := countable_bad_segments hs c (-x) y hy' (by simpa [← sub_eq_add_neg, ia] using ha.2)
  let p : ℝ → E := fun t ↦ c + t • y
  have hp : Continuous p := by fun_prop
  let O : Set ℝ := {t | p t ∈ U ∧ dist a (p t) + dist (p t) b < dist a b + ε}
  have ho : IsOpen O := (hU.preimage hp).inter
    (isOpen_lt ((continuous_const.dist hp).add (hp.dist continuous_const)) continuous_const)
  have hz : 0 ∈ O := by
    constructor
    · simpa [p] using hc
    · simpa [p, hd] using lt_add_of_pos_right (dist a b) hε
  obtain ⟨t, ht⟩ := ((hbads₁.union hbads₂).dense_compl ℝ).inter_open_nonempty O ho ⟨0, hz⟩
  have htO : t ∈ O := ht.1
  have htbad := ht.2
  simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or,
    not_nonempty_iff_eq_empty] at htbad
  have hleft : segment ℝ a (p t) ⊆ sᶜ := by
    rw [subset_compl_iff_disjoint_right, disjoint_iff_inter_eq_empty]
    simpa only [← sub_eq_add_neg, ia, p] using htbad.2
  have hright : segment ℝ (p t) b ⊆ sᶜ := by
    rw [segment_symm, subset_compl_iff_disjoint_right, disjoint_iff_inter_eq_empty]
    simpa only [ib, p] using htbad.1
  refine ⟨p t, ⟨htO.1, hleft (right_mem_segment ℝ a (p t))⟩, ?_, ?_, htO.2⟩
  · exact fun q hq ↦ ⟨hconv.segment_subset ha.1 htO.1 hq, hleft hq⟩
  · exact fun q hq ↦ ⟨hconv.segment_subset htO.1 hb.1 hq, hright hq⟩
