/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechNervePoint
public import TauCeti.AlgebraicTopology.Cohomology.Additivity.Basic

/-! # Cohomology of the actual degree-zero Čech nerve -/

public section
noncomputable section
open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace Smoothability
variable {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)

/-- The original disjoint cover space maps to the degree-zero nerve by its sole component. -/
@[expose] def cechCoverToNerveZero : TopCat.of (Σ i, U i) ⟶ CechNerveSpace U 0 :=
  WidePullback.lift (TauCeti.TopCat.openCoverMap U) (fun _ => 𝟙 _)
    (fun _ => Category.id_comp _)

/-- The degree-zero nerve is the actual disjoint union of the original cover members. -/
@[expose] def cechNerveZeroIsoCover : CechNerveSpace U 0 ≅ TopCat.of (Σ i, U i) where
  hom := cechNerveComponent U 0 0
  inv := cechCoverToNerveZero U
  hom_inv_id := by
    apply WidePullback.hom_ext
    · intro i
      change Fin 1 at i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change (_ ≫ WidePullback.lift _ _ _) ≫ _ = _
      rw [Category.assoc, WidePullback.lift_π, Category.comp_id, Category.id_comp]
      rfl
    · change (_ ≫ WidePullback.lift _ _ _) ≫ _ = _
      rw [Category.assoc, WidePullback.lift_base, Category.id_comp]
      exact WidePullback.π_arrow _ 0
  inv_hom_id := WidePullback.lift_π _ _ _ _ 0

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

/-- If each actual cover member has zero degree-`n` cohomology, so does their original
coproduct, equivalently the actual degree-zero nerve. -/
theorem cechNerveZero_cohomology_isZero (n : ℕ)
    (h : ∀ i, IsZero (TopCat.singularCohomology (ModuleCat.of R R) R M (TopCat.of (U i)) n)) :
    IsZero (TopCat.singularCohomology (ModuleCat.of R R) R M (CechNerveSpace U 0) n) := by
  let F := TauCeti.singularCohomologyFunctor (ModuleCat.of R R) R M n
  have hs : IsZero (TopCat.singularCohomology (ModuleCat.of R R) R M
      (TopCat.of (Σ i, U i)) n) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply Fan.IsLimit.hom_ext (TauCeti.isLimitFanSingularCohomology
      (fun i => TopCat.of (U i)) (ModuleCat.{u} R) (ModuleCat.of R R) R M n)
    intro i
    exact (h i).eq_of_tgt _ _
  exact hs.of_iso (F.mapIso (cechNerveZeroIsoCover U).op).symm

end Smoothability
