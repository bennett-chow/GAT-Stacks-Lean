/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.CocycleClosedCoverComparison
public import Smoothability.Topology.CocycleHemisphereSections
public import Smoothability.Topology.SphereEquator
public import Smoothability.Topology.SpinFourFreeCircleCode
/-! # Actual principal bundles over the two-sphere from their equatorial transitions. -/
public section
noncomputable section
open Bundle Set TopologicalSpace TauCeti
namespace Smoothability

variable {ι G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : ι → Opens Sphere2) (hU : ⋃ i, (U i : Set Sphere2) = univ)
  (g : CechContinuousCochain (fun i => (U i : Set Sphere2)) G 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set Sphere2)) g)
  (sN : C(ClosedHemisphereTwo 1, (cechCocycleBundleCore U g hg hU).TotalSpace))
  (sS : C(ClosedHemisphereTwo (-1), (cechCocycleBundleCore U g hg hU).TotalSpace))
  (hsN : ∀ x, (sN x).proj = x.val) (hsS : ∀ x, (sS x).proj = x.val)

/-- The actual equatorial transition from the southern section to the northern section. -/
@[expose] def cechCocycleBundleSphereTransition : C(Sphere1, G) :=
  cechCocycleBundleDivisionOfMaps U hU g hg
    (sS.comp (circleToHemisphereTwo (-1))) (sN.comp (circleToHemisphereTwo 1))
    (fun z => (hsS (circleToHemisphereTwo (-1) z)).trans
      (hsN (circleToHemisphereTwo 1 z)).symm)

variable {κ : Type} (V : κ → Opens Sphere2) (hV : ⋃ i, (V i : Set Sphere2) = univ)
  (h : CechContinuousCochain (fun i => (V i : Set Sphere2)) G 1)
  (hh : IsCechOneCocycle (fun i => (V i : Set Sphere2)) h)
  (tN : C(ClosedHemisphereTwo 1, (cechCocycleBundleCore V h hh hV).TotalSpace))
  (tS : C(ClosedHemisphereTwo (-1), (cechCocycleBundleCore V h hh hV).TotalSpace))
  (htN : ∀ x, (tN x).proj = x.val) (htS : ∀ x, (tS x).proj = x.val)

/-- Homotopic actual equatorial transitions give an isomorphism of the original
principal bundles over the identity, intertwining their original group actions. -/
theorem cechCocycleBundleSphere_homeomorph_of_transition_homotopic
    (hhom : (cechCocycleBundleSphereTransition U hU g hg sN sS hsN hsS).Homotopic
      (cechCocycleBundleSphereTransition V hV h hh tN tS htN htS)) :
    ∃ e : (cechCocycleBundleCore U g hg hU).TotalSpace ≃ₜ
        (cechCocycleBundleCore V h hh hV).TotalSpace,
      (∀ p, (e p).proj = p.proj) ∧
      ∀ p a, e (cechCocycleBundleRightTranslation U hU g hg a p) =
        cechCocycleBundleRightTranslation V hV h hh a (e p) := by
  let f := cechCocycleBundleSphereTransition U hU g hg sN sS hsN hsS
  let f' := cechCocycleBundleSphereTransition V hV h hh tN tS htN htS
  obtain ⟨u, hu⟩ := exists_diskExtension_mul_inv_of_homotopic f f' hhom
  let v : C(ClosedHemisphereTwo (-1), G) := u.comp (hemisphereTwoToDisk (-1))
  have hv (z : Sphere1) : v (circleToHemisphereTwo (-1) z) = f' z * (f z)⁻¹ := by
    change u (hemisphereTwoToDisk (-1) (circleToHemisphereTwo (-1) z)) = _
    rw [← diskToHemisphereTwo_boundary (-1) (by norm_num),
      hemisphereTwoToDisk_diskToHemisphereTwo]
    exact hu z
  let tS' : C(ClosedHemisphereTwo (-1), (cechCocycleBundleCore V h hh hV).TotalSpace) :=
    ⟨fun x => cechCocycleBundleRightTranslation V hV h hh (v x) (tS x),
      (cechCocycleBundleRightTranslation_continuous V hV h hh).comp
        (tS.continuous.prodMk v.continuous)⟩
  have htS' (x : ClosedHemisphereTwo (-1)) : (tS' x).proj = x.val := htS x
  let A : Set Sphere2 := {x | 0 ≤ (1 : ℝ) * x.val 0}
  let B : Set Sphere2 := {x | 0 ≤ (-1 : ℝ) * x.val 0}
  have hseam (x : Sphere2) (hxA : x ∈ A) (hxB : x ∈ B) :
      cechCocycleBundleDivision U hU g hg
        ⟨(sS ⟨x, hxB⟩, sN ⟨x, hxA⟩), (hsS ⟨x, hxB⟩).trans (hsN ⟨x, hxA⟩).symm⟩ =
      cechCocycleBundleDivision V hV h hh
        ⟨(tS' ⟨x, hxB⟩, tN ⟨x, hxA⟩), (htS' ⟨x, hxB⟩).trans (htN ⟨x, hxA⟩).symm⟩ := by
    have hx0 : x.val 0 = 0 := by
      change 0 ≤ (1 : ℝ) * x.val 0 at hxA
      change 0 ≤ (-1 : ℝ) * x.val 0 at hxB
      linarith
    obtain ⟨z, rfl⟩ := exists_sphereTwoEquator_eq x hx0
    change f z = ((id (α := G) (tS (circleToHemisphereTwo (-1) z)).2) *
      v (circleToHemisphereTwo (-1) z))⁻¹ *
      (id (α := G) (tN (circleToHemisphereTwo 1 z)).2)
    rw [mul_inv_rev, mul_assoc]
    change f z = (v (circleToHemisphereTwo (-1) z))⁻¹ * f' z
    rw [hv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  have hcover : A ∪ B = univ := by
    simpa only [A, B, one_mul, neg_one_mul, neg_nonneg] using hemisphereTwo_union
  let e := cechCocycleBundleClosedCoverComparison U hU g hg V hV h hh
    A B sN sS tN tS' hsN hsS htN htS' hseam
    (isClosed_hemisphereTwo 1) (isClosed_hemisphereTwo (-1)) hcover
  refine ⟨e, ?_, ?_⟩
  · exact cechCocycleBundleClosedCoverComparison_proj U hU g hg V hV h hh
      A B sN sS tN tS' hsN hsS htN htS' hseam
      (isClosed_hemisphereTwo 1) (isClosed_hemisphereTwo (-1)) hcover
  · exact cechCocycleBundleClosedCoverComparison_equivariant U hU g hg V hV h hh
      A B sN sS tN tS' hsN hsS htN htS' hseam
      (isClosed_hemisphereTwo 1) (isClosed_hemisphereTwo (-1)) hcover

end Smoothability
