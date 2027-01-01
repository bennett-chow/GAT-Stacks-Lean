import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Smooth cutoffs with closed support inside a prescribed open set. -/

open Set Filter
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [NormalSpace M] [SigmaCompactSpace M] {n : ℕ∞}

/-- A closed set inside an open set admits a smooth cutoff equal to one near the
closed set, valued in `[0,1]`, with its closed support inside the open set. -/
theorem exists_contMDiffMap_one_nhds_tsupport_subset
    {K U : Set M} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : C^n⟮I, M; 𝓘(ℝ), ℝ⟯, (∀ᶠ x in 𝓝ˢ K, χ x = 1) ∧
      tsupport χ ⊆ U ∧ ∀ x, χ x ∈ Icc 0 1 := by
  obtain ⟨χ, hzero, hone, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I
    hU.isClosed_compl hK (disjoint_left.mpr (fun _ hx hk => hx (hKU hk))) (n := n)
  refine ⟨χ, hone, ?_, hχ⟩
  intro x hx
  by_contra hxu
  have hz : (χ : M → ℝ) =ᶠ[𝓝 x] 0 := hzero.filter_mono (nhds_le_nhdsSet hxu)
  exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hx
