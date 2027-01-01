import IndexTheory.Topology.ExteriorCollarTruncation
import Mathlib.Topology.Compactness.SigmaCompact

/-! # Countable compact exhaustion from an actual exterior collar -/
noncomputable section
open Set
open scoped Topology
namespace IndexTheory
variable {M L : Type*} [TopologicalSpace M] [TopologicalSpace L] {K : Set M}

/-- Integer-radius coordinate truncations already exhaust the entire manifold. -/
theorem iUnion_nat_exteriorCollarTruncation
    (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ)) :
    (⋃ N : ℕ, exteriorCollarTruncation e (N : ℝ)) = univ := by
  apply eq_univ_of_forall
  intro x
  have hx : x ∈ ⋃ R : ℝ, exteriorCollarTruncation e R := by
    rw [iUnion_exteriorCollarTruncation e]
    exact mem_univ x
  obtain ⟨R,hR⟩ := mem_iUnion.mp hx
  obtain ⟨N,hN⟩ := exists_nat_ge R
  exact mem_iUnion.mpr ⟨N,monotone_exteriorCollarTruncation e hN hR⟩

/-- A compact core and compact collar link supply sigma compactness of the
ambient space; it is not an additional geometric hypothesis. -/
theorem sigmaCompactSpace_of_exterior_collar [CompactSpace L]
    (hK : IsCompact K) (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ)) :
    SigmaCompactSpace M :=
  SigmaCompactSpace_iff_exists_compact_covering.mpr
    ⟨fun N : ℕ => exteriorCollarTruncation e (N : ℝ),
      fun N => isCompact_exteriorCollarTruncation hK e N,
      iUnion_nat_exteriorCollarTruncation e⟩

end IndexTheory
