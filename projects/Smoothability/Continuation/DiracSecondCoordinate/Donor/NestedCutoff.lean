import Mathlib.Geometry.Manifold.PartitionOfUnity
import Continuation.SpinCCompatibility.Donor.HermitianSectionChartL2

/-! Selected literal chart-derivative producers; no higher Sobolev carrier assumed. -/
noncomputable section
namespace IndexTheory.Index.NestedChartCutoff
open Bundle Filter Set
open scoped Manifold ContDiff Topology
universe uE uH uM uF uV
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {F : Type uF} [TopologicalSpace F] {V : M → Type uV}
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]

omit [TopologicalSpace F] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] in
/-- Construct a compactly supported smooth scalar equal to one near any
compact K inside an actual open manifold region. -/
theorem exists_smooth_cutoff_of_compact_subset {K Ω : Set M}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ η : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ Ω ∧ (∀ᶠ x in 𝓝ˢ K, η x = 1) ∧ ∀ x, η x ∈ Icc 0 1 := by
  obtain ⟨L,hL,hKL,hLΩ⟩ := exists_compact_between hK hΩ hKΩ
  obtain ⟨η,hη1,hη0,hηrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I hK.isClosed hKL (n := ⊤)
  have hs : tsupport (η : M → ℝ) ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro x hx
    by_contra hn
    exact hx (hη0 x hn)
  exact ⟨η,η.contMDiff,hL.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans hLΩ,hη1,hηrange⟩

/-- The larger cutoff retains BOTH independent original chart domains and is
identically one on a neighborhood of the whole smaller closed support. -/
theorem exists_nested_chart_cutoff (a b : M) (χ : M → ℝ)
    (hχa : tsupport χ ⊆ (chartAt H a).source)
    (hχb : tsupport χ ⊆ (trivializationAt F V b).baseSet) :
    ∃ η : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ η ∧
      tsupport η ⊆ (chartAt H a).source ∧
      tsupport η ⊆ (trivializationAt F V b).baseSet ∧
      (∀ᶠ x in 𝓝ˢ (tsupport χ), η x = 1) ∧ ∀ x, η x ∈ Icc 0 1 := by
  obtain ⟨η,hη,_,hs,he,hr⟩ := exists_smooth_cutoff_of_compact_subset I
    (isClosed_tsupport χ).isCompact
    ((chartAt H a).open_source.inter (trivializationAt F V b).open_baseSet)
    (subset_inter hχa hχb)
  exact ⟨η,hη,fun x hx => (hs hx).1,fun x hx => (hs hx).2,he,hr⟩

end IndexTheory.Index.NestedChartCutoff
