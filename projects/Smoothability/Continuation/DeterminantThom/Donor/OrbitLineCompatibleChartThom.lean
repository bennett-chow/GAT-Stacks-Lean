/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Donor.OrbitLineGlobalClassGluing
import Continuation.DeterminantThom.Donor.OrbitLineThomNormalization

/-! # OrbitLineCompatibleChartThom
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineCompatibleChartThom
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set Topology Bundle
open OrbitPrincipalFiber OrbitAssociatedLine OrbitLineMayerVietoris IntegralRelativeMayerVietoris
open OrbitLineRegionCohomology OrbitLineFiniteClassUniqueness OrbitLineGlobalClassGluing
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

/-- Actual chart restriction identifies every fiber restriction with the
SAME normalized generator already constructed on the original line fiber. -/
theorem normalized_of_chart_restrictions {ι : Type*} (n : ℤ)
    (e : ι → Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [∀ i, MemTrivializationAtlas (e i)] (t : Finset ι)
    (hcover : unionSet (fun i => (e i).baseSet) t = univ)
    (τ : integralRelativeCohomology 2 (OrbitLineSmallPair.puncturedTotal (X := X) n))
    (hτ : ∀ i, globalRestriction 2 n (e i).baseSet τ = OrbitLineLocalThom.localClass n (e i)) :
    OrbitLineThomNormalization.IsNormalized n τ := by
  intro q
  have hq : q ∈ unionSet (fun i => (e i).baseSet) t := hcover.symm ▸ mem_univ q
  obtain ⟨i, hqi⟩ := mem_iUnion.mp hq
  obtain ⟨_hi, hqi⟩ := mem_iUnion.mp hqi
  let f := OrbitLineLocalThom.fiberInclusion n (e i) q hqi
  let g := singularSubspaceInclusion (totalSet n (e i).baseSet)
  have hf := OrbitLineLocalThom.fiberInclusion_mapsTo n (e i) q hqi
  have hg : MapsTo g (onSubspace (totalSet n (e i).baseSet)
      (OrbitLineSmallPair.puncturedTotal n)) (OrbitLineSmallPair.puncturedTotal n) := fun _ h => h
  have h := LinearMap.congr_fun (integralRelativeCohomologyMap_comp 2 f g hf hg) τ
  change integralRelativeCohomologyMap 2 (OrbitLineThomNormalization.fiberInclusion n q)
      (OrbitLineThomNormalization.fiberInclusion_mapsTo n q) τ =
    integralRelativeCohomologyMap 2 f hf (globalRestriction 2 n (e i).baseSet τ) at h
  rw [hτ i] at h
  exact h.trans (OrbitLineLocalThom.localClass_restrict_fiber n (e i) q hqi)

/-- CONDITIONAL global normalized Thom construction: actual finite chart
geometry and WHOLE-overlap equality of the already constructed chart classes
produce the original global class. Whole-overlap equality remains an explicit
unproved producer; this theorem does not replace it by fiberwise agreement. -/
theorem from_whole_chart_compatibility {ι : Type*} (n : ℤ)
    (e : ι → Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [∀ i, MemTrivializationAtlas (e i)] (t : Finset ι)
    (hcover : unionSet (fun i => (e i).baseSet) t = univ)
    (hab : ∀ i j,
      restriction 2 n (e i).baseSet ((e i).baseSet ∩ (e j).baseSet) inter_subset_left
          (OrbitLineLocalThom.localClass n (e i)) =
        restriction 2 n (e j).baseSet ((e i).baseSet ∩ (e j).baseSet) inter_subset_right
          (OrbitLineLocalThom.localClass n (e j))) :
    ∃! τ : integralRelativeCohomology 2 (OrbitLineSmallPair.puncturedTotal (X := X) n),
      OrbitLineThomNormalization.IsNormalized n τ ∧
        ∀ i, globalRestriction 2 n (e i).baseSet τ = OrbitLineLocalThom.localClass n (e i) := by
  obtain ⟨τ, hτ, hu⟩ := family_original_existsUnique n (fun i => (e i).baseSet)
    (fun i => (e i).open_baseSet) e (fun _ => Subset.rfl)
    (fun i => OrbitLineLocalThom.localClass n (e i)) t hcover hab
  exact ⟨τ, ⟨normalized_of_chart_restrictions n e t hcover τ hτ, hτ⟩,
    fun σ hσ => hu σ hσ.2⟩

/-- Compactness supplies the finite cover for the actual canonical native
charts. The sole compatibility premise is still equality of their WHOLE
original relative classes. No unconditional Thom or Chern theorem is claimed. -/
theorem compact_from_whole_canonical_compatibility
    [CompactSpace (QuotientBase (X := X))] (n : ℤ) :
    let e := fun q : QuotientBase (X := X) => trivializationAt Circle (Fiber (X := X)) q
    (∀ q r,
      restriction 2 n (e q).baseSet ((e q).baseSet ∩ (e r).baseSet) inter_subset_left
          (OrbitLineLocalThom.localClass n (e q)) =
        restriction 2 n (e r).baseSet ((e q).baseSet ∩ (e r).baseSet) inter_subset_right
          (OrbitLineLocalThom.localClass n (e r))) →
    ∃! τ : integralRelativeCohomology 2 (OrbitLineSmallPair.puncturedTotal (X := X) n),
      OrbitLineThomNormalization.IsNormalized n τ ∧
        ∀ q, globalRestriction 2 n (e q).baseSet τ = OrbitLineLocalThom.localClass n (e q) := by
  intro e hab
  have hc : (univ : Set (QuotientBase (X := X))) ⊆ ⋃ q, (e q).baseSet := by
    intro q _
    exact mem_iUnion.mpr ⟨q, FiberBundle.mem_baseSet_trivializationAt Circle (Fiber (X := X)) q⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun q => (e q).baseSet)
    (fun q => (e q).open_baseSet) hc
  exact from_whole_chart_compatibility n e t (Subset.antisymm (subset_univ _) ht) hab

end IndexTheory.Index.OrbitLineCompatibleChartThom
