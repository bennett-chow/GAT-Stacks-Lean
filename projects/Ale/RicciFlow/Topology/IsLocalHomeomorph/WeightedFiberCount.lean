/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.IsLocalHomeomorph.NormalizedWeights
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Actual weighted fiber sums and cutoff sheet counts

Unit weights on an inner set bound the actual denominator from below.
Nonnegative scalar weights have zero differential at every zero, so disappearing
branches do not contribute to the total derivative estimate.
-/

noncomputable section
open Set Function Filter
open scoped Topology
namespace IsLocalHomeomorph
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Unit weights on an inner set bound the genuine fiber sum by the actual
inner fiber count. Finiteness is proved from compact support and local invertibility. -/
theorem ncard_fiber_le_fiberSum [T2Space Y] {f : X → Y} (hf : IsLocalHomeomorph f)
    {w : X → ℝ} {K A : Set X} (hK : IsCompact K) (hw : support w ⊆ K)
    (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z ∈ A, w z = 1) (y : Y) :
    ({z : X | z ∈ A ∧ f z = y}.ncard : ℝ) ≤ fiberSum f w y := by
  classical
  let F := {z : X | z ∈ A ∧ f z = y}
  let fw := fun z => if f z = y then w z else 0
  have hfinite : (support fw).Finite := hf.finite_support_fiberWeight hK hw y
  have hF : F.Finite := (hf.finite_compact_fiber hK y).subset (fun z hz => by
    refine ⟨hw ?_, hz.2⟩
    simp only [mem_support, hw1 z hz.1, ne_eq, one_ne_zero, not_false_eq_true])
  have hsub : hF.toFinset ⊆ hfinite.toFinset := by
    intro z hz
    have hzF : z ∈ F := hF.mem_toFinset.mp hz
    apply hfinite.mem_toFinset.mpr
    simp only [fw, mem_support, ite_eq_left hzF.2, hw1 z hzF.1,
      ne_eq, one_ne_zero, not_false_eq_true]
  have hone : ∑ z ∈ hF.toFinset, fw z = (F.ncard : ℝ) := by
    have heq : ∀ z ∈ hF.toFinset, fw z = 1 := by
      intro z hz
      have hzF := hF.mem_toFinset.mp hz
      simp only [fw, ite_eq_left hzF.2, hw1 z hzF.1]
    rw [Finset.sum_congr rfl heq]
    simp [Set.ncard_eq_toFinset_card F hF]
  rw [show fiberSum f w y = ∑ z ∈ hfinite.toFinset, fw z from
    finsum_eq_sum_of_support_subset fw (fun z hz => hfinite.mem_toFinset.mpr hz)]
  rw [← hone]
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro z _ _
  dsimp only [fw]
  split_ifs
  · exact hw0 z
  · exact le_rfl

section NormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Only the nonzero cutoff branches contribute to the derivative sum. Their
values are distinct points of the actual outer fiber, including when other
branches disappear at the evaluation point. -/
theorem sum_norm_fderiv_inverseBranch_weights_le_ncard
    (s : Finset X) (e : X → OpenPartialHomeomorph X E) {f : X → E}
    {w : X → ℝ} {y : E} (he : ∀ x ∈ s, f = e x ∧ y ∈ (e x).target)
    (hd : (s : Set X).PairwiseDisjoint (fun x => (e x).source))
    (hw0 : ∀ z, 0 ≤ w z) {A : Set X} (hwA : support w ⊆ A)
    (hA : {z : X | z ∈ A ∧ f z = y}.Finite)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i : s, ‖fderiv ℝ (w ∘ (e i).symm) y‖ ≤ B) :
    (∑ i : s, ‖fderiv ℝ (w ∘ (e i).symm) y‖) ≤
      B * ({z : X | z ∈ A ∧ f z = y}.ncard : ℝ) := by
  classical
  let t : Finset s := Finset.univ.filter (fun i => w ((e i).symm y) ≠ 0)
  have hzero (i : s) (hi : i ∉ t) : fderiv ℝ (w ∘ (e i).symm) y = 0 := by
    have hz : w ((e i).symm y) = 0 := by simpa only [t, Finset.mem_filter,
      Finset.mem_univ, true_and, not_not] using hi
    have hm : IsLocalMin (w ∘ (e i).symm) y := by
      apply Filter.Eventually.of_forall
      intro z
      simpa only [Function.comp_apply, hz] using hw0 ((e i).symm z)
    exact hm.fderiv_eq_zero
  have hcard : t.card ≤ {z : X | z ∈ A ∧ f z = y}.ncard := by
    have h := Set.ncard_le_ncard_of_injOn (fun i : s => (e i).symm y)
      (s := (t : Set s)) (t := {z : X | z ∈ A ∧ f z = y})
      (fun i hi => by
        refine ⟨hwA ?_, ?_⟩
        · exact (Finset.mem_filter.mp hi).2
        · rw [(he i i.property).1]
          exact (e i).right_inv (he i i.property).2)
      (fun i _ j _ hij => by
        change (e (i : X)).symm y = (e (j : X)).symm y at hij
        apply Subtype.ext
        by_contra hne
        have hi := (e i).map_target (he i i.property).2
        have hj := (e j).map_target (he j j.property).2
        exact Set.disjoint_left.mp (hd i.property j.property hne) hi (by rw [hij]; exact hj)) hA
    simpa only [Finset.coe_sort_coe, Set.ncard_coe_finset] using h
  calc
    (∑ i : s, ‖fderiv ℝ (w ∘ (e i).symm) y‖) =
        ∑ i ∈ t, ‖fderiv ℝ (w ∘ (e i).symm) y‖ := by
      symm
      apply Finset.sum_subset (Finset.subset_univ t)
      intro i _ hi
      rw [hzero i hi, norm_zero]
    _ ≤ ∑ _i ∈ t, B := Finset.sum_le_sum (fun i _ => hB i)
    _ = B * (t.card : ℝ) := by simp [mul_comm]
    _ ≤ B * ({z : X | z ∈ A ∧ f z = y}.ncard : ℝ) := by
      gcongr

/-- Normalization by the actual fiber sum costs only twice the ratio of actual
outer to inner sheet counts. In particular the number of listed inverse branches
does not appear in the estimate. -/
theorem sum_norm_fderiv_normalized_inverseBranch_weights_le_sheet_ratio
    {f : X → E} (hf : IsLocalHomeomorph f) {w : X → ℝ}
    {K Ainner Aouter : Set X} (hK : IsCompact K) (hwK : support w ⊆ K)
    (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z ∈ Ainner, w z = 1)
    (hwA : support w ⊆ Aouter)
    (s : Finset X) (e : X → OpenPartialHomeomorph X E)
    {U : Set E} (hU : IsOpen U)
    (he : ∀ x ∈ s, f = e x ∧ U ⊆ (e x).target)
    (hd : (s : Set X).PairwiseDisjoint (fun x => (e x).source))
    (hc : ∀ z ∈ support w, f z ∈ U → ∃ x ∈ s, z ∈ (e x).source)
    {y : E} (hy : y ∈ U) (hw : ∀ i : s, DifferentiableAt ℝ (w ∘ (e i).symm) y)
    (hinner : 0 < ({z : X | z ∈ Ainner ∧ f z = y}.ncard : ℝ))
    (houter : {z : X | z ∈ Aouter ∧ f z = y}.Finite)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i : s, ‖fderiv ℝ (w ∘ (e i).symm) y‖ ≤ B) :
    (∑ i : s, ‖fderiv ℝ (fun z => w ((e i).symm z) / fiberSum f w z) y‖) ≤
      (2 * B) * (({z : X | z ∈ Aouter ∧ f z = y}.ncard : ℝ) /
        ({z : X | z ∈ Ainner ∧ f z = y}.ncard : ℝ)) := by
  have hden := hf.ncard_fiber_le_fiberSum hK hwK hw0 hw1 y
  have hpos := hinner.trans_le hden
  have hsum := sum_norm_fderiv_inverseBranch_weights_le_ncard s e
    (fun x hx => ⟨(he x hx).1, (he x hx).2 hy⟩) hd hw0 hwA houter hB0 hB
  calc
    _ ≤ (2 / fiberSum f w y) * ∑ i : s, ‖fderiv ℝ (w ∘ (e i).symm) y‖ :=
      sum_norm_fderiv_normalized_inverseBranch_weights_le s e hU he hd hc hy hw
        (fun i => hw0 _) hpos
    _ ≤ (2 / fiberSum f w y) *
        (B * ({z : X | z ∈ Aouter ∧ f z = y}.ncard : ℝ)) := by
      gcongr
    _ ≤ (2 / ({z : X | z ∈ Ainner ∧ f z = y}.ncard : ℝ)) *
        (B * ({z : X | z ∈ Aouter ∧ f z = y}.ncard : ℝ)) := by
      gcongr
    _ = _ := by ring

end NormedSpace

variable {E : Type*} [NormedAddCommGroup E]

/-- For an orthonormal basis, the full directional L2 norm of a scalar
differential is exactly its operator norm. Thus the same actual sheet ratio
controls the full gradient sum with no additional dimension factor. -/
theorem sum_sqrt_sum_sq_fderiv_normalized_inverseBranch_weights_le_sheet_ratio
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {f : X → E} (hf : IsLocalHomeomorph f) {w : X → ℝ}
    {K Ainner Aouter : Set X} (hK : IsCompact K) (hwK : support w ⊆ K)
    (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z ∈ Ainner, w z = 1)
    (hwA : support w ⊆ Aouter)
    (s : Finset X) (e : X → OpenPartialHomeomorph X E)
    {U : Set E} (hU : IsOpen U)
    (he : ∀ x ∈ s, f = e x ∧ U ⊆ (e x).target)
    (hd : (s : Set X).PairwiseDisjoint (fun x => (e x).source))
    (hc : ∀ z ∈ support w, f z ∈ U → ∃ x ∈ s, z ∈ (e x).source)
    {y : E} (hy : y ∈ U) (hw : ∀ i : s, DifferentiableAt ℝ (w ∘ (e i).symm) y)
    (hinner : 0 < ({z : X | z ∈ Ainner ∧ f z = y}.ncard : ℝ))
    (houter : {z : X | z ∈ Aouter ∧ f z = y}.Finite)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i : s, ‖fderiv ℝ (w ∘ (e i).symm) y‖ ≤ B) :
    (∑ i : s, Real.sqrt
      (∑ j, (fderiv ℝ (fun z => w ((e i).symm z) / fiberSum f w z) y (b j)) ^ 2)) ≤
      (2 * B) * (({z : X | z ∈ Aouter ∧ f z = y}.ncard : ℝ) /
        ({z : X | z ∈ Ainner ∧ f z = y}.ncard : ℝ)) := by
  simp_rw [← b.norm_dual, Real.sqrt_sq (norm_nonneg _)]
  exact sum_norm_fderiv_normalized_inverseBranch_weights_le_sheet_ratio hf
    hK hwK hw0 hw1 hwA s e hU he hd hc hy hw hinner houter hB0 hB

end IsLocalHomeomorph
