/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.IsLocalHomeomorph.CompactFiberSum
import RicciFlow.Analysis.Calculus.NormalizedWeights

/-! # Quantitative normalization by the actual local-diffeomorphism fiber sum

The denominator below is the actual fiber sum. Compact support gives its
finite support; one positive branch gives a lower bound. Local finite inverse
branches compute the same denominator near the point, so their normalized
derivatives satisfy the total estimate without a branch-count factor.
-/

noncomputable section
open Set Filter Function
open scoped Topology
namespace IsLocalHomeomorph
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A genuine branch weight bounds the actual fiber sum from below.
Finite support is proved from compactness and local invertibility. -/
theorem weight_le_fiberSum [T2Space Y] {f : X → Y} (hf : IsLocalHomeomorph f)
    {w : X → ℝ} {K : Set X} (hK : IsCompact K) (hw : support w ⊆ K)
    (hw0 : ∀ z, 0 ≤ w z) {x : X} {y : Y} (hxy : f x = y) :
    w x ≤ fiberSum f w y := by
  classical
  have hfinite := hf.finite_support_fiberWeight hK hw y
  have h := single_le_finsum x hfinite (fun z => by
    split_ifs
    · exact hw0 z
    · exact le_rfl)
  simpa only [fiberSum, ite_eq_left hxy] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : X → E} {w : X → ℝ}

omit [NormedSpace ℝ E] in
private theorem normalized_branch_eventuallyEq
    (s : Finset X) (e : X → OpenPartialHomeomorph X E)
    {U : Set E} (hU : IsOpen U)
    (he : ∀ x ∈ s, f = e x ∧ U ⊆ (e x).target)
    (hd : (s : Set X).PairwiseDisjoint (fun x => (e x).source))
    (hc : ∀ z ∈ support w, f z ∈ U → ∃ x ∈ s, z ∈ (e x).source)
    {y : E} (hy : y ∈ U) (i : s) :
    (fun z => w ((e i).symm z) / fiberSum f w z) =ᶠ[𝓝 y]
      (fun z => w ((e i).symm z) / ∑ j : s, w ((e j).symm z)) := by
  filter_upwards [hU.mem_nhds hy] with z hz
  rw [fiberSum_eq_sum_inverseBranches s e he hd hc hz]
  exact congrArg (fun D => w ((e i).symm z) / D)
    (Finset.sum_attach s (fun x => w ((e x).symm z))).symm

/-- Total operator norm of the actual normalized inverse-branch differentials.
The local finite-branch data are precisely those produced from compact support. -/
theorem sum_norm_fderiv_normalized_inverseBranch_weights_le
    (s : Finset X) (e : X → OpenPartialHomeomorph X E)
    {U : Set E} (hU : IsOpen U)
    (he : ∀ x ∈ s, f = e x ∧ U ⊆ (e x).target)
    (hd : (s : Set X).PairwiseDisjoint (fun x => (e x).source))
    (hc : ∀ z ∈ support w, f z ∈ U → ∃ x ∈ s, z ∈ (e x).source)
    {y : E} (hy : y ∈ U) (hw : ∀ i : s, DifferentiableAt ℝ (w ∘ (e i).symm) y)
    (hw0 : ∀ i : s, 0 ≤ w ((e i).symm y)) (hpos : 0 < fiberSum f w y) :
    (∑ i : s, ‖fderiv ℝ (fun z => w ((e i).symm z) / fiberSum f w z) y‖) ≤
      (2 / fiberSum f w y) * ∑ i : s, ‖fderiv ℝ (w ∘ (e i).symm) y‖ := by
  have heq : fiberSum f w y = ∑ i : s, w ((e i).symm y) := by
    rw [fiberSum_eq_sum_inverseBranches s e he hd hc hy]
    exact (Finset.sum_attach s (fun x => w ((e x).symm y))).symm
  have hdq (i : s) :=
    (normalized_branch_eventuallyEq s e hU he hd hc hy i).fderiv_eq (𝕜 := ℝ)
  simp_rw [hdq]
  rw [heq] at hpos ⊢
  exact Real.sum_norm_fderiv_normalizedWeight_le hw hw0 hpos

/-- Total full finite-direction L2 norm for those same actual normalized
inverse-branch weights, retaining branch multiplicities and zero entries. -/
theorem sum_sqrt_sum_sq_fderiv_normalized_inverseBranch_weights_le
    (s : Finset X) (e : X → OpenPartialHomeomorph X E)
    {U : Set E} (hU : IsOpen U)
    (he : ∀ x ∈ s, f = e x ∧ U ⊆ (e x).target)
    (hd : (s : Set X).PairwiseDisjoint (fun x => (e x).source))
    (hc : ∀ z ∈ support w, f z ∈ U → ∃ x ∈ s, z ∈ (e x).source)
    {y : E} (hy : y ∈ U) (hw : ∀ i : s, DifferentiableAt ℝ (w ∘ (e i).symm) y)
    (hw0 : ∀ i : s, 0 ≤ w ((e i).symm y)) (hpos : 0 < fiberSum f w y)
    {α : Type*} [Fintype α] (v : α → E) :
    (∑ i : s, Real.sqrt
      (∑ j, (fderiv ℝ (fun z => w ((e i).symm z) / fiberSum f w z) y (v j))^2)) ≤
      (2 / fiberSum f w y) *
        ∑ i : s, Real.sqrt (∑ j, (fderiv ℝ (w ∘ (e i).symm) y (v j))^2) := by
  have heq : fiberSum f w y = ∑ i : s, w ((e i).symm y) := by
    rw [fiberSum_eq_sum_inverseBranches s e he hd hc hy]
    exact (Finset.sum_attach s (fun x => w ((e x).symm y))).symm
  have hdq (i : s) :=
    (normalized_branch_eventuallyEq s e hU he hd hc hy i).fderiv_eq (𝕜 := ℝ)
  simp_rw [hdq]
  rw [heq] at hpos ⊢
  exact Real.sum_sqrt_sum_sq_fderiv_normalizedWeight_le hw hw0 hpos v

end IsLocalHomeomorph
