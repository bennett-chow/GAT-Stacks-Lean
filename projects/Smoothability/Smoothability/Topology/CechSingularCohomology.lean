/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeCochainComparison
public import TauCeti.AlgebraicTopology.Singular.Cech.QuasiIso

/-! # Cohomology of the actual Čech–singular total complex

The augmentation computes cohomology with arbitrary module coefficients. Projectivity of the
actual chain modules is proved explicitly before applying the contravariant Hom functor.
No contractibility or connectedness assumption is imposed on the cover intersections.
-/

public section
noncomputable section
open CategoryTheory Limits AlgebraicTopology TopologicalSpace Opposite

universe u

namespace Smoothability
variable {R : Type u} [CommRing R] {X : TopCat.{u}} {ι : Type u}
  (U : ι → Opens X) (P M : ModuleCat.{u} R) [Module.Projective R P]

/-- Each actual singular-chain module in the Čech bicomplex is projective. -/
theorem cechSingularBidegree_projective (p q : ℕ) :
    Projective (((TauCeti.TopCat.openCoverSingularBicomplex U P).X p).X q) := by
  have : Module.Projective R
      (((TauCeti.TopCat.openCoverSingularBicomplex U P).X p).X q) :=
    SSet.projective_chainComplex_X _ P q
  exact ModuleCat.projective_of_categoryTheory_projective _

/-- Total Čech–singular chain modules are projective coproducts of the actual bidegrees. -/
theorem cechSingularTotal_projective (n : ℕ) :
    Projective ((TauCeti.TopCat.openCoverSingularTotal U P).X n) := by
  let F := (TauCeti.TopCat.openCoverSingularBicomplex U P).toGradedObject.mapObjFun
    (ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)) n
  have : ∀ a, Projective (F a) := fun a =>
    cechSingularBidegree_projective U P a.1.1 a.1.2
  change Projective (∐ F)
  refine ⟨fun f e _ => ⟨Sigma.desc (fun a => Projective.factorThru (Sigma.ι F a ≫ f) e), ?_⟩⟩
  apply Sigma.hom_ext
  intro a
  simp only [Sigma.ι_comp_desc_assoc, Projective.factorThru_comp]

/-- Cochains on the original Čech–singular total complex with module coefficients. -/
abbrev CechSingularCochainComplex :=
  (TauCeti.TopCat.openCoverSingularTotal U P).linearYonedaObj R M

/-- Pull back genuine singular cochains along the original total augmentation. -/
@[expose] def singularToCechSingularCochainMap :
    TopCat.singularCochainComplex P R M X ⟶ CechSingularCochainComplex U P M :=
  (TauCeti.ChainComplex.linearYonedaFunctor R M).map
    (TauCeti.TopCat.openCoverSingularTotalAugmentation U P).op

/-- For an open cover, the actual cochain comparison is a quasi-isomorphism for arbitrary
coefficient modules over the given ring. -/
theorem singularToCechSingularCochainMap_quasiIso
    (hU : ⋃ i, (U i : Set X) = Set.univ) :
    QuasiIso (singularToCechSingularCochainMap U P M) := by
  have : ∀ n, Projective ((TauCeti.TopCat.openCoverSingularTotal U P).X n) :=
    cechSingularTotal_projective U P
  have : ∀ n, Projective (((singularChainComplexFunctor (ModuleCat.{u} R)).obj P).obj X |>.X n) :=
    fun n => by
      have : Module.Projective R ((TopCat.toSSet.obj X).chainComplex P |>.X n) :=
        SSet.projective_chainComplex_X _ P n
      change Projective ((TopCat.toSSet.obj X).chainComplex P |>.X n)
      exact ModuleCat.projective_of_categoryTheory_projective _
  have : QuasiIso (TauCeti.TopCat.openCoverSingularTotalAugmentation U P) :=
    TauCeti.TopCat.quasiIso_openCoverSingularTotalAugmentation U P hU
  exact quasiIso_linearYonedaMap_of_projective R M _

/-- The original total-complex augmentation induces an isomorphism on cohomology in every degree. -/
theorem singularToCechSingularCohomologyMap_isIso
    (hU : ⋃ i, (U i : Set X) = Set.univ) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (singularToCechSingularCochainMap U P M) n) := by
  have := singularToCechSingularCochainMap_quasiIso U P M hU
  infer_instance

/-- Actual singular cohomology is canonically isomorphic to the cohomology of the cover's
Čech–singular total complex, without any acyclicity hypothesis on intersections. -/
@[expose] def singularCechSingularCohomologyIso
    (hU : ⋃ i, (U i : Set X) = Set.univ) (n : ℕ) :
    TopCat.singularCohomology P R M X n ≅ (CechSingularCochainComplex U P M).homology n := by
  have := singularToCechSingularCohomologyMap_isIso U P M hU n
  exact asIso (HomologicalComplex.homologyMap (singularToCechSingularCochainMap U P M) n)

end Smoothability
