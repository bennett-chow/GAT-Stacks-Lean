import Continuation.SignatureSmoothMayerVietoris.OpenSupport
import Continuation.SignatureSmoothNaturality.Composition
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-! Compact support of native real smooth chains and lifting a cycle to an open stage. -/

noncomputable section
open Manifold TopologicalSpace
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- A finite smooth chain is carried by the compact union of the images of its closed simplices. -/
theorem exists_isCompact_smoothChainsIn (k : ℕ) (c : SmoothChain I M k) :
    ∃ K : Set M, IsCompact K ∧ c ∈ chainsIn I K k := by
  classical
  let _ : CompactSpace (stdSimplexAff k) := (stdSimplexAffHomeomorph k).symm.compactSpace
  refine ⟨⋃ σ ∈ c.support, Set.range σ.1, c.support.isCompact_biUnion
    (fun σ _ => isCompact_range σ.continuous), ?_⟩
  rw [chainsIn, Finsupp.mem_supported]
  intro σ hσ x
  exact Set.mem_iUnion₂.mpr ⟨σ, hσ, x, rfl⟩

/-- A chain in an open subset is a cycle when its image under the actual inclusion is a cycle. -/
theorem smoothChainMap_val_mem_smoothCycles_iff (W : Opens M) (k : ℕ) (b : SmoothChain I W k) :
    smoothChainMap (Subtype.val : W → M) contMDiff_subtype_val k b ∈ smoothCycles I M k ↔
      b ∈ smoothCycles I W k := by
  constructor
  · cases k with
    | zero =>
      intro _
      rw [smoothCycles_zero]
      exact Submodule.mem_top
    | succ k =>
      rw [mem_smoothCycles_succ, mem_smoothCycles_succ, smoothBoundary_smoothChainMap]
      intro hb
      apply smoothChainMap_val_injective W k
      rw [hb, map_zero]
  · exact smoothChainMap_mem_smoothCycles _ _

/-- If the stages absorb every compact subset of an open set, every smooth homology class of that
open set is the image of a class under one of the actual stage inclusions. -/
theorem exists_smoothHomologyMap_inclusion_eq_of_compact_absorption {J : Type*}
    (U : J → Opens M) (V : Opens M) (hUV : ∀ i, U i ≤ V)
    (hK : ∀ K : Set V, IsCompact K → ∃ i, Set.MapsTo (Subtype.val : V → M) K (U i))
    (k : ℕ) (x : smoothSingularHomology I V k) :
    ∃ i, ∃ a : smoothSingularHomology I (U i) k,
      smoothHomologyMap (Opens.inclusion (hUV i)) (contMDiff_inclusion (hUV i)) k a = x := by
  obtain ⟨z, rfl⟩ := smoothCycleClass_surjective k x
  obtain ⟨K, hcK, hzK⟩ := exists_isCompact_smoothChainsIn k z.val
  obtain ⟨i, hi⟩ := hK K hcK
  have hz := smoothChainMap_mem_chainsIn (I := I) (J := I)
    (Subtype.val : V → M) contMDiff_subtype_val hi hzK
  obtain ⟨b, hb⟩ := exists_smoothChainMap_val_eq hz
  have hcycle : b ∈ smoothCycles I (U i) k := by
    apply (smoothChainMap_val_mem_smoothCycles_iff (U i) k b).mp
    rw [hb]
    exact smoothChainMap_mem_smoothCycles _ _ z.property
  have he : smoothChainMap (Opens.inclusion (hUV i)) (contMDiff_inclusion (hUV i)) k b = z.val := by
    apply smoothChainMap_val_injective V k
    rw [smoothChainMap_comp]
    exact hb
  refine ⟨i, smoothCycleClass k ⟨b, hcycle⟩, ?_⟩
  rw [smoothHomologyMap_smoothCycleClass]
  exact congrArg (smoothCycleClass (I := I) (M := V) k) (Subtype.ext he)

end IndexTheory.DeRham
