/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming point hypotheses.
-/
import Mathlib

/-! # Connected varieties with domain stalks

At a common point of two components the range of the local spectrum
contains both generic points. Consequently the two components coincide.
Finiteness makes each component open as well as closed.
-/

open Set AlgebraicGeometry

namespace MMPCheck

/-- A component through a point is determined by the local scheme at that point. -/
theorem component_from_stalk {X : Scheme} (x : X) [IsDomain (X.presheaf.stalk x)]
    {Z : Set X} (hz : Z ∈ irreducibleComponents X) (hx : x ∈ Z) :
    Z = closure (range (X.fromSpecStalk x)) := by
  have gen := hz.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hz)
  have hx' : hz.1.genericPoint ∈ range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact gen.specializes hx
  have sub : Z ⊆ closure (range (X.fromSpecStalk x)) := by
    rw [← gen.def]
    exact closure_mono (singleton_subset_iff.mpr hx')
  have irr : IsIrreducible (range (X.fromSpecStalk x)) := by
    rw [← image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _
      (X.fromSpecStalk x).continuous.continuousOn
  exact sub.antisymm (hz.2 irr.closure sub)

/-- For a normal connected projective scheme one uses the domain part of
normality here. Integral closedness is retained for the fiber argument. -/
theorem integral_of_connected_domain_stalks (X : Scheme) [ConnectedSpace X]
    [AlgebraicGeometry.IsNoetherian X] [∀ x : X, IsDomain (X.presheaf.stalk x)] :
    IsIntegral X := by
  obtain ⟨x⟩ := ‹ConnectedSpace X›.toNonempty
  let Z := irreducibleComponent x
  have hz : Z ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents x
  have eq : Zᶜ = ⋃₀ (irreducibleComponents X \ {Z}) := by
    ext y
    constructor
    · intro hy
      exact mem_sUnion.mpr ⟨irreducibleComponent y,
        ⟨irreducibleComponent_mem_irreducibleComponents y, fun e =>
          hy ((show irreducibleComponent y = Z from e) ▸ mem_irreducibleComponent)⟩,
        mem_irreducibleComponent⟩
    intro h hy
    obtain ⟨W, ⟨hw, ne⟩, hwy⟩ := mem_sUnion.mp h
    exact ne ((component_from_stalk y hw hwy).trans (component_from_stalk y hz hy).symm)
  have co : IsClopen Z := by
    refine ⟨isClosed_of_mem_irreducibleComponents _ hz, ?_⟩
    rw [← isClosed_compl_iff, eq, sUnion_eq_biUnion]
    exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
      fun W hW => isClosed_of_mem_irreducibleComponents W hW.1
  apply (isIntegral_iff_irreducibleSpace_and_isReduced X).mpr
  refine ⟨(irreducibleSpace_def _).mpr ?_, isReduced_of_isReduced_stalk X⟩
  change IsIrreducible (univ : Set X)
  rw [← co.eq_univ hz.1.1]
  exact hz.1

end MMPCheck
