/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.CocycleSphereClutching
/-! # A two-valued comparison code for actual SO(4) principal bundles over the sphere. -/
public section
noncomputable section
open TopologicalSpace TauCeti
namespace Smoothability

/-- Choose one of the actual sections whose existence was proved by disk lifting. -/
@[expose] def cechCocycleBundleHemisphereSection
    {ι G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U : ι → Opens Sphere2) (hU : ⋃ i, (U i : Set Sphere2) = Set.univ)
    (g : CechContinuousCochain (fun i => (U i : Set Sphere2)) G 1)
    (hg : IsCechOneCocycle (fun i => (U i : Set Sphere2)) g)
    (s : ℝ) (hs : s ^ 2 = 1) :
    C(ClosedHemisphereTwo s, (cechCocycleBundleCore U g hg hU).TotalSpace) :=
  (cechCocycleBundle_exists_hemisphereSection U g hg hU s hs).choose

/-- The chosen section retains the original bundle projection. -/
theorem cechCocycleBundleHemisphereSection_proj
    {ι G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U : ι → Opens Sphere2) (hU : ⋃ i, (U i : Set Sphere2) = Set.univ)
    (g : CechContinuousCochain (fun i => (U i : Set Sphere2)) G 1)
    (hg : IsCechOneCocycle (fun i => (U i : Set Sphere2)) g)
    (s : ℝ) (hs : s ^ 2 = 1) (x : ClosedHemisphereTwo s) :
    (cechCocycleBundleHemisphereSection U hU g hg s hs x).proj = x.val :=
  (cechCocycleBundle_exists_hemisphereSection U g hg hU s hs).choose_spec x

local notation "SO₄" => QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)
variable {ι κ : Type}
  (U : ι → Opens Sphere2) (hU : ⋃ i, (U i : Set Sphere2) = Set.univ)
  (g : CechContinuousCochain (fun i => (U i : Set Sphere2)) SO₄ 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set Sphere2)) g)

/-- The two-valued monodromy of the actual transition between chosen hemisphere sections.
Equal values imply isomorphic original bundles. No converse or section-independence is needed. -/
def spinFourSphereBundleCode : Multiplicative (ZMod 2) :=
  spinFourFreeCircleCode (cechCocycleBundleSphereTransition U hU g hg
    (cechCocycleBundleHemisphereSection U hU g hg 1 (by norm_num))
    (cechCocycleBundleHemisphereSection U hU g hg (-1) (by norm_num))
    (cechCocycleBundleHemisphereSection_proj U hU g hg 1 (by norm_num))
    (cechCocycleBundleHemisphereSection_proj U hU g hg (-1) (by norm_num)))

/-- Equal codes give an actual equivariant homeomorphism of the original principal bundles.
Thus the supplied SO(4) cocycle bundles over the sphere have at most two isomorphism classes. -/
theorem spinFourSphereBundleCode_eq_imp_homeomorph
    (V : κ → Opens Sphere2) (hV : ⋃ i, (V i : Set Sphere2) = Set.univ)
    (h : CechContinuousCochain (fun i => (V i : Set Sphere2)) SO₄ 1)
    (hh : IsCechOneCocycle (fun i => (V i : Set Sphere2)) h)
    (hc : spinFourSphereBundleCode U hU g hg = spinFourSphereBundleCode V hV h hh) :
    ∃ e : (cechCocycleBundleCore U g hg hU).TotalSpace ≃ₜ
        (cechCocycleBundleCore V h hh hV).TotalSpace,
      (∀ p, (e p).proj = p.proj) ∧
      ∀ p a, e (cechCocycleBundleRightTranslation U hU g hg a p) =
        cechCocycleBundleRightTranslation V hV h hh a (e p) := by
  exact cechCocycleBundleSphere_homeomorph_of_transition_homotopic U hU g hg
    (cechCocycleBundleHemisphereSection U hU g hg 1 (by norm_num))
    (cechCocycleBundleHemisphereSection U hU g hg (-1) (by norm_num))
    (cechCocycleBundleHemisphereSection_proj U hU g hg 1 (by norm_num))
    (cechCocycleBundleHemisphereSection_proj U hU g hg (-1) (by norm_num))
    V hV h hh
    (cechCocycleBundleHemisphereSection V hV h hh 1 (by norm_num))
    (cechCocycleBundleHemisphereSection V hV h hh (-1) (by norm_num))
    (cechCocycleBundleHemisphereSection_proj V hV h hh 1 (by norm_num))
    (cechCocycleBundleHemisphereSection_proj V hV h hh (-1) (by norm_num))
    (spinFourFreeCircleCode_eq_imp_homotopic _ _ hc)

end Smoothability
