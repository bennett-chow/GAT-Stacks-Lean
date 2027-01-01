import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Orbifolds.ThinRegionQuotient

/-! # The elementary geometry of short motions in hyperbolic three-space

The geometric library at bafefb7ce5ce7e40417641d67e6e95727b7bba1f uses
the projective Lorentz group. A singleton label fixes a point at infinity
with conformal factor one. A pair label preserves two distinct ideal points.
-/

set_option autoImplicit false
noncomputable section
open Set
open DifferentialGeometry
open ProjectiveOrthogonalGroup Hyperbolic HyperbolicAction HyperbolicBoundary
open ElementaryEnds BoundaryStabilizer OrbifoldThinRegions

namespace RicciFlowStacksProject.ElementaryThin
local notation "threePos" => (Nat.succ_le_succ (Nat.zero_le 2))
local notation "Short" => Margulis.smallSubgroup threePos

/-- Assuming virtual nilpotence and infinitude of the group at the marked
point, there is exactly one ideal label in the hyperbolic model. -/
-- BEGIN READER unique_ideal_set
theorem unique_ideal_set (Γ : Subgroup (PO 3 1)) (hΓ : IsDiscrete (SetLike.coe Γ))
    (μ : ℝ) (x : HUpper 3) [Infinite (Short Γ μ x)]
    (hv : Group.IsVirtuallyNilpotent (Short Γ μ x)) :
    ∃! S : Set (BoundaryH 3), HasEnds threePos (Short Γ μ x) S := by
  obtain ⟨S, hS⟩ := exists_ends threePos (Short Γ μ x)
    (smallSubgroup_geometry threePos Γ hΓ μ x hv)
  refine ⟨S,hS,fun T hT => ?_⟩
  exact HasEnds.unique (hΓ.mono (Margulis.smallSubgroup_le threePos Γ μ x)) hT hS
-- END READER unique_ideal_set

/-- A genuine hyperbolic displacement inequality puts each of a pair
of motions inside the same small subgroup. Its ideal label works for
every element of both cyclic motion groups. -/
-- BEGIN READER intersecting_short_elements
theorem intersecting_short_elements (Γ : Subgroup (PO 3 1)) (hΓ : IsDiscrete (SetLike.coe Γ))
    (μ : ℝ) (x : HUpper 3) [Infinite (Short Γ μ x)]
    (hv : Group.IsVirtuallyNilpotent (Short Γ μ x)) {a b : PO 3 1}
    (ha : a ∈ Γ) (hb : b ∈ Γ)
    (hax : dist ((poMulAction threePos).smul a x) x < μ)
    (hbx : dist ((poMulAction threePos).smul b x) x < μ) :
    ∃ S : Set (BoundaryH 3), HasEnds threePos (Short Γ μ x) S ∧
      HasEnds threePos (Subgroup.zpowers a) S ∧ HasEnds threePos (Subgroup.zpowers b) S := by
  obtain ⟨S,hS,_⟩ := unique_ideal_set Γ hΓ μ x hv
  have ha' : a ∈ Short Γ μ x := Subgroup.subset_closure ⟨ha,hax⟩
  have hb' : b ∈ Short Γ μ x := Subgroup.subset_closure ⟨hb,hbx⟩
  exact ⟨S,hS,hS.mono (Subgroup.zpowers_le.mpr ha'), hS.mono (Subgroup.zpowers_le.mpr hb')⟩
-- END READER intersecting_short_elements

/-- The actual orbit map from the interior of the library's labeled thin
region, quotiented by the ideal stabilizer, is an open topological embedding. -/
-- BEGIN READER geometric_component_embedding
theorem geometric_component_embedding (Γ : Subgroup (PO 3 1)) (hΓ : IsDiscrete (SetLike.coe Γ))
    (r : ℝ) (S : Set (BoundaryH 3)) :
    _root_.Topology.IsOpenEmbedding (thinRegionQuotientInclusion threePos Γ r S) := by
  exact isOpenEmbedding_thinRegionQuotientInclusion threePos Γ r S hΓ
-- END READER geometric_component_embedding

end RicciFlowStacksProject.ElementaryThin

#print axioms RicciFlowStacksProject.ElementaryThin.unique_ideal_set
#print axioms RicciFlowStacksProject.ElementaryThin.intersecting_short_elements
#print axioms RicciFlowStacksProject.ElementaryThin.geometric_component_embedding
