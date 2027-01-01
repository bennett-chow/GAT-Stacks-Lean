import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Intrinsic

open Set Filter Topology

section TopologicalModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {s t : Set E} {x y : E}

private theorem exists_mem_openSegment_of_mem_intrinsicInterior
    (hx : x ∈ intrinsicInterior ℝ s) (hy : y ∈ affineSpan ℝ s) :
    ∃ z ∈ s, x ∈ openSegment ℝ y z := by
  obtain ⟨x', hx', rfl⟩ := hx
  let L (a : ℝ) : affineSpan ℝ s :=
    ⟨AffineMap.lineMap y (x' : E) a, AffineMap.lineMap_mem a hy x'.property⟩
  have hL : Continuous L := AffineMap.lineMap_continuous.subtype_mk _
  have hL1 : L 1 = x' := Subtype.ext (AffineMap.lineMap_apply_one y x')
  have hevent : ∀ᶠ a : ℝ in 𝓝 1, (L a : E) ∈ s := by
    exact hL.continuousAt.eventually (by
      rw [hL1]
      exact mem_interior_iff_mem_nhds.mp hx')
  have hwithin : ∀ᶠ a : ℝ in 𝓝[>] 1, (L a : E) ∈ s :=
    hevent.filter_mono nhdsWithin_le_nhds
  obtain ⟨a, ha, ha1⟩ := (hwithin.and (self_mem_nhdsWithin (s := Ioi (1 : ℝ)))).exists
  have ha0 : 0 < a := lt_trans zero_lt_one ha1
  refine ⟨L a, ha, ?_⟩
  simpa only [L, AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ ha0.ne',
    AffineMap.lineMap_apply_one] using
    lineMap_mem_openSegment ℝ y (AffineMap.lineMap y (x' : E) a)
      ⟨inv_pos.mpr ha0, inv_lt_one_of_one_lt₀ ha1⟩

theorem IsExtreme.eq_of_mem_intrinsicInterior (h : IsExtreme ℝ s t)
    (hxt : x ∈ t) (hx : x ∈ intrinsicInterior ℝ s) : t = s := by
  apply Subset.antisymm h.subset
  intro y hy
  obtain ⟨z, hz, hseg⟩ := exists_mem_openSegment_of_mem_intrinsicInterior hx
    (subset_affineSpan ℝ s hy)
  exact h.left_mem_of_mem_openSegment hy hz hxt hseg

theorem IsExtreme.subset_intrinsicFrontier (h : IsExtreme ℝ s t) (hts : t ≠ s) :
    t ⊆ intrinsicFrontier ℝ s := by
  intro x hx
  let x' : affineSpan ℝ s := ⟨x, subset_affineSpan ℝ s (h.subset hx)⟩
  refine ⟨x', ?_, rfl⟩
  change x' ∈ closure (Subtype.val ⁻¹' s) ∧ x' ∉ interior (Subtype.val ⁻¹' s)
  refine ⟨subset_closure (h.subset hx), ?_⟩
  intro hxi
  exact hts (h.eq_of_mem_intrinsicInterior hx ⟨x', hxi, rfl⟩)

end TopologicalModule

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s t : Set E} {x : E}

theorem IsExtreme.inter_affineSpan (h : IsExtreme ℝ s t) (ht : Convex ℝ t) :
    s ∩ (affineSpan ℝ t : Set E) = t := by
  apply Subset.antisymm ?_ (subset_inter h.subset (subset_affineSpan ℝ t))
  intro y hy
  obtain rfl | htne := t.eq_empty_or_nonempty
  · simpa using hy.2
  obtain ⟨x, hx⟩ := htne.intrinsicInterior ht
  obtain ⟨z, hz, hseg⟩ := exists_mem_openSegment_of_mem_intrinsicInterior hx hy.2
  exact h.left_mem_of_mem_openSegment hy.1 (h.subset hz) (intrinsicInterior_subset hx) hseg

theorem IsExtreme.affineSpan_lt (h : IsExtreme ℝ s t) (ht : Convex ℝ t) (hts : t ≠ s) :
    affineSpan ℝ t < affineSpan ℝ s := by
  refine lt_of_le_of_ne (affineSpan_mono ℝ h.subset) ?_
  intro heq
  apply hts
  rw [← h.inter_affineSpan ht, heq]
  exact inter_eq_left.mpr (subset_affineSpan ℝ s)

theorem IsExtreme.notMem_affineSpan_of_mem_intrinsicInterior
    (h : IsExtreme ℝ s t) (ht : Convex ℝ t) (hts : t ≠ s)
    (hx : x ∈ intrinsicInterior ℝ s) : x ∉ affineSpan ℝ t := by
  intro hxt
  have hxt' : x ∈ t := by
    rw [← h.inter_affineSpan ht]
    exact ⟨intrinsicInterior_subset hx, hxt⟩
  exact hts (h.eq_of_mem_intrinsicInterior hxt' hx)

theorem IsExtreme.finrank_direction_lt (h : IsExtreme ℝ s t) (ht : Convex ℝ t)
    (hts : t ≠ s) (htne : t.Nonempty) :
    Module.finrank ℝ (affineSpan ℝ t).direction < Module.finrank ℝ (affineSpan ℝ s).direction :=
  Submodule.finrank_lt_finrank_of_lt
    (AffineSubspace.direction_lt_of_nonempty (h.affineSpan_lt ht hts) (htne.affineSpan ℝ))

end NormedSpace
