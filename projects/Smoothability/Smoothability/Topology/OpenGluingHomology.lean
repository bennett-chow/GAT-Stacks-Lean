/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OpenGluing
public import Smoothability.Topology.ModuleHomologyCover

/-! # Actual homology decomposition for gluing along an acyclic overlap -/

public section
noncomputable section

open Set Topology TopologicalSpace

namespace Smoothability.OpenGluing

variable (k : Type) [CommRing k]
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {U : Opens X} {V : Opens Y} (e : U ≃ₜ V) (n : ℕ)

/-- The sum of the original inclusions is an equivalence when two adjacent overlap groups vanish. -/
@[expose] def moduleHomologyEquiv
    [Subsingleton (singularModuleHomology k n U)]
    [Subsingleton (singularModuleHomology k (n + 1) U)] :
    (singularModuleHomology k (n + 1) X × singularModuleHomology k (n + 1) Y) ≃ₗ[k]
      singularModuleHomology k (n + 1) (OpenGluing e) := by
  let : Subsingleton (singularModuleHomology k n ↥(range (left e) ∩ range (right e))) :=
    (singularModuleHomologyHomeomorph k n (overlapHomeomorph e).symm).injective.subsingleton
  let : Subsingleton (singularModuleHomology k (n + 1)
      ↥(range (left e) ∩ range (right e))) :=
    (singularModuleHomologyHomeomorph k (n + 1)
      (overlapHomeomorph e).symm).injective.subsingleton
  exact ((singularModuleHomologyHomeomorph k (n + 1) (leftHomeomorph e)).prodCongr
    (singularModuleHomologyHomeomorph k (n + 1) (rightHomeomorph e))).trans
      (moduleHomologyCoverEquiv k (isOpenEmbedding_left e).isOpen_range
        (isOpenEmbedding_right e).isOpen_range (range_left_union_range_right e) n)

/-- The displayed decomposition really uses the two original gluing inclusions. -/
theorem moduleHomologyEquiv_apply
    [Subsingleton (singularModuleHomology k n U)]
    [Subsingleton (singularModuleHomology k (n + 1) U)]
    (a : singularModuleHomology k (n + 1) X) (b : singularModuleHomology k (n + 1) Y) :
    moduleHomologyEquiv k e n (a, b) =
      singularModuleHomologyMap k (n + 1) (left e) a +
        singularModuleHomologyMap k (n + 1) (right e) b := by
  change moduleHomologyCoverInclusion k _ _ _
    ((singularModuleHomologyHomeomorph k (n + 1) (leftHomeomorph e)) a,
      (singularModuleHomologyHomeomorph k (n + 1) (rightHomeomorph e)) b) = _
  rw [moduleHomologyCoverInclusion_apply, singularModuleHomologyHomeomorph_apply,
    singularModuleHomologyHomeomorph_apply]
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← singularModuleHomologyMap_comp, ← singularModuleHomologyMap_comp]
  rfl

end Smoothability.OpenGluing
