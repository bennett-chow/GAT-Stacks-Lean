/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.CocycleDiskSections
public import Smoothability.Topology.SphereHemisphere
/-! # Actual principal bundle sections over the closed hemispheres. -/
public section
noncomputable section
open TopologicalSpace TauCeti
namespace Smoothability
variable {ι G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : ι → Opens Sphere2)
  (g : CechContinuousCochain (fun i => (U i : Set Sphere2)) G 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set Sphere2)) g)
  (hU : ⋃ i, (U i : Set Sphere2) = Set.univ)

/-- Every original continuous cocycle bundle has a genuine section over either closed
hemisphere. The section retains the original projection and total-space topology. -/
theorem cechCocycleBundle_exists_hemisphereSection (s : ℝ) (hs : s ^ 2 = 1) :
    ∃ σ : C(ClosedHemisphereTwo s, (cechCocycleBundleCore U g hg hU).TotalSpace),
      ∀ x, (σ x).proj = x.val := by
  obtain ⟨l, hl⟩ := cechCocycleBundle_exists_diskLift U g hg hU (diskToSphereTwo s hs)
  let e := closedDiskTwoHemisphereHomeomorph s hs
  refine ⟨l.comp ⟨e.symm, e.symm.continuous⟩, ?_⟩
  intro x
  change (l (e.symm x)).proj = x.val
  rw [hl]
  exact congrArg Subtype.val (e.apply_symm_apply x)

end Smoothability
