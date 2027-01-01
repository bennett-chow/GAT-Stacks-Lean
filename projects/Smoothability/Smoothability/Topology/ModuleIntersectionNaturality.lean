/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SingularIntegerEvaluation
public import Smoothability.Topology.SingularIntegerCohomologyNaturality

/-! # Naturality of the actual cup intersection, including integral coefficient images -/

public section
noncomputable section

open CategoryTheory MonoidalCategory

namespace Smoothability

variable (k : Type) [CommRing k]
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The actual ordinary intersection transforms by the actual induced homology map. -/
theorem singularModuleIntersection_naturality (f : C(X, Y))
    (u : singularModuleHomology k 4 X) (a b : singularModuleCohomology k 2 Y) :
    singularModuleIntersection k u
      (singularModuleCohomologyMap k 2 f a) (singularModuleCohomologyMap k 2 f b) =
    singularModuleIntersection k (singularModuleHomologyMap k 4 f u) a b := by
  have h := TopCat.singularCup_naturality (TopCat.ofHom f) k
    (λ_ (ModuleCat.of k k)).inv (λ_ (ModuleCat.of k k)).hom 2 2 4 rfl a b
  change singularModuleCup k 2 2 4 rfl
    (singularModuleCohomologyMap k 2 f a) (singularModuleCohomologyMap k 2 f b) =
    singularModuleCohomologyMap k 4 f (singularModuleCup k 2 2 4 rfl a b) at h
  rw [singularModuleIntersection_apply, h, singularModuleEvaluation_natural]
  rfl

/-- For actual integral coefficient images, preservation of the original integer cycle
gives an isometry after coefficient change, with the original pullbacks retained. -/
theorem singularIntegerCast_intersection_invariant (f : C(X, X))
    (u : singularModuleHomology ℤ 4 X) (hu : singularModuleHomologyMap ℤ 4 f u = u)
    (a b : singularModuleCohomology ℤ 2 X) :
    singularModuleIntersection k (singularHomologyIntegerCast k X 4 u)
      (singularModuleCohomologyMap k 2 f (singularCohomologyIntegerCast k X 2 a))
      (singularModuleCohomologyMap k 2 f (singularCohomologyIntegerCast k X 2 b)) =
    singularModuleIntersection k (singularHomologyIntegerCast k X 4 u)
      (singularCohomologyIntegerCast k X 2 a) (singularCohomologyIntegerCast k X 2 b) := by
  rw [← singularCohomologyIntegerCast_naturality, ← singularCohomologyIntegerCast_naturality,
    singularIntegerCast_intersection, singularIntegerCast_intersection,
    singularModuleIntersection_naturality, hu]

end Smoothability
