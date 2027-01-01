/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Manifold.NormalizedWeights
import RicciFlow.Topology.IsLocalHomeomorph.WeightedFiberCount
import DifferentialGeometry.Topology.Manifold.LocalExtrema

/-! # Actual normalized fiber weights in manifold tangent coordinates

Disjoint inverse branches and the actual sheet ratio control the total
normalized differential after any tangent parametrization. This includes the
actual Riemannian norm when that parametrization is orthonormal.
-/

noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology
namespace IsLocalHomeomorph
variable {X : Type*} [TopologicalSpace X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
section Normed
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Only the nonzero cutoff branches contribute to the derivative sum. Their
values are distinct points of the actual outer fiber, including when other
branches disappear at the evaluation point. -/
theorem sum_norm_mvfderiv_inverseBranch_weights_comp_le_ncard
    (s : Finset X) (e : X → OpenPartialHomeomorph X M) {f : X → M}
    {w : X → ℝ} {y : M} (he : ∀ x ∈ s, f = e x ∧ y ∈ (e x).target)
    (hd : (s : Set X).PairwiseDisjoint (fun x => (e x).source))
    (hw0 : ∀ z, 0 ≤ w z) {A : Set X} (hwA : support w ⊆ A)
    (hA : {z : X | z ∈ A ∧ f z = y}.Finite)
    (L : V →L[ℝ] TangentSpace I y)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i : s, ‖(mvfderiv I (w ∘ (e i).symm) y).comp L‖ ≤ B) :
    (∑ i : s, ‖(mvfderiv I (w ∘ (e i).symm) y).comp L‖) ≤
      B * ({z : X | z ∈ A ∧ f z = y}.ncard : ℝ) := by
  classical
  let t : Finset s := Finset.univ.filter (fun i => w ((e i).symm y) ≠ 0)
  have hzero (i : s) (hi : i ∉ t) : mvfderiv I (w ∘ (e i).symm) y = 0 := by
    have hz : w ((e i).symm y) = 0 := by simpa only [t, Finset.mem_filter,
      Finset.mem_univ, true_and, not_not] using hi
    have hm : IsLocalMin (w ∘ (e i).symm) y := by
      apply Filter.Eventually.of_forall
      intro z
      simpa only [Function.comp_apply, hz] using hw0 ((e i).symm z)
    exact hm.mvfderiv_eq_zero BoundarylessManifold.isInteriorPoint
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
    (∑ i : s, ‖(mvfderiv I (w ∘ (e i).symm) y).comp L‖) =
        ∑ i ∈ t, ‖(mvfderiv I (w ∘ (e i).symm) y).comp L‖ := by
      symm
      apply Finset.sum_subset (Finset.subset_univ t)
      intro i _ hi
      rw [hzero i hi, ContinuousLinearMap.zero_comp, norm_zero]
    _ ≤ ∑ _i ∈ t, B := Finset.sum_le_sum (fun i _ => hB i)
    _ = B * (t.card : ℝ) := by simp [mul_comm]
    _ ≤ B * ({z : X | z ∈ A ∧ f z = y}.ncard : ℝ) := by
      gcongr

/-- The actual normalized inverse-branch differentials are controlled by the
actual outer-to-inner sheet ratio in any fixed tangent parametrization. -/
theorem sum_norm_mvfderiv_normalized_inverseBranch_weights_comp_le_sheet_ratio
    [T2Space M] {f : X → M} (hf : IsLocalHomeomorph f) {w : X → ℝ}
    {K Ainner Aouter : Set X} (hK : IsCompact K) (hwK : support w ⊆ K)
    (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z ∈ Ainner, w z = 1)
    (hwA : support w ⊆ Aouter)
    (s : Finset X) (e : X → OpenPartialHomeomorph X M)
    {U : Set M} (hU : IsOpen U)
    (he : ∀ x ∈ s, f = e x ∧ U ⊆ (e x).target)
    (hd : (s : Set X).PairwiseDisjoint (fun x => (e x).source))
    (hc : ∀ z ∈ support w, f z ∈ U → ∃ x ∈ s, z ∈ (e x).source)
    {y : M} (hy : y ∈ U) (L : V →L[ℝ] TangentSpace I y)
    (hw : ∀ i : s, MDifferentiableAt I 𝓘(ℝ, ℝ) (w ∘ (e i).symm) y)
    (hinner : 0 < ({z : X | z ∈ Ainner ∧ f z = y}.ncard : ℝ))
    (houter : {z : X | z ∈ Aouter ∧ f z = y}.Finite)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i : s, ‖(mvfderiv I (w ∘ (e i).symm) y).comp L‖ ≤ B) :
    (∑ i : s, ‖(mvfderiv I
      (fun z => w ((e i).symm z) / fiberSum f w z) y).comp L‖) ≤
      (2 * B) * (({z : X | z ∈ Aouter ∧ f z = y}.ncard : ℝ) /
        ({z : X | z ∈ Ainner ∧ f z = y}.ncard : ℝ)) := by
  have hden := hf.ncard_fiber_le_fiberSum hK hwK hw0 hw1 y
  have hpos := hinner.trans_le hden
  have heq : fiberSum f w y = ∑ i : s, w ((e i).symm y) := by
    rw [fiberSum_eq_sum_inverseBranches s e he hd hc hy]
    exact (Finset.sum_attach s (fun x => w ((e x).symm y))).symm
  have hdq (i : s) :
      mvfderiv I (fun z => w ((e i).symm z) / fiberSum f w z) y =
        mvfderiv I (fun z => w ((e i).symm z) / ∑ j : s, w ((e j).symm z)) y := by
    apply Filter.EventuallyEq.mvfderiv_eq
    filter_upwards [hU.mem_nhds hy] with z hz
    rw [fiberSum_eq_sum_inverseBranches s e he hd hc hz]
    exact congrArg (fun D => w ((e i).symm z) / D)
      (Finset.sum_attach s (fun x => w ((e x).symm z))).symm
  have hnorm :
      (∑ i : s, ‖(mvfderiv I
        (fun z => w ((e i).symm z) / fiberSum f w z) y).comp L‖) ≤
      (2 / fiberSum f w y) * ∑ i : s, ‖(mvfderiv I (w ∘ (e i).symm) y).comp L‖ := by
    simp_rw [hdq]
    rw [heq] at hpos ⊢
    exact Real.sum_norm_mvfderiv_normalizedWeight_comp_le L hw (fun i => hw0 _) hpos
  have hsum := sum_norm_mvfderiv_inverseBranch_weights_comp_le_ncard s e
    (fun x hx => ⟨(he x hx).1, (he x hx).2 hy⟩) hd hw0 hwA houter L hB0 hB
  calc
    _ ≤ _ := hnorm
    _ ≤ (2 / fiberSum f w y) *
        (B * ({z : X | z ∈ Aouter ∧ f z = y}.ncard : ℝ)) := by gcongr
    _ ≤ (2 / ({z : X | z ∈ Ainner ∧ f z = y}.ncard : ℝ)) *
        (B * ({z : X | z ∈ Aouter ∧ f z = y}.ncard : ℝ)) := by gcongr
    _ = _ := by ring

end Normed
end IsLocalHomeomorph
