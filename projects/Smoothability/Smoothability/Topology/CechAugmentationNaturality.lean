/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechTotalNaturality

/-! # Naturality of the original Čech–singular augmentation -/

public section
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology Limits

universe u

namespace Smoothability
variable {X Y : TopCat.{u}} {ι κ : Type u} (U : ι → Opens X) (V : κ → Opens Y)
  (f : X ⟶ Y) (r : ι → κ) (hf : ∀ i, Set.MapsTo f (U i) (V (r i)))
  {R : Type u} [CommRing R]

/-- The original total-chain augmentation commutes with maps of covered spaces. -/
theorem cechCoveredSingularAugmentation_natural :
    HomologicalComplex₂.total.map (cechCoveredSingularBicomplexMap (R := R) U V f r hf)
        (ComplexShape.down ℕ) ≫
      TauCeti.TopCat.openCoverSingularTotalAugmentation V (ModuleCat.of R R) =
        TauCeti.TopCat.openCoverSingularTotalAugmentation U (ModuleCat.of R R) ≫
          SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of R R) := by
  let aU : (TauCeti.TopCat.openCoverSingularBicomplex U (ModuleCat.of R R)).total
      (ComplexShape.down ℕ) ⟶
        ((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj X :=
    TauCeti.TopCat.openCoverSingularTotalAugmentation U (ModuleCat.of R R)
  let aV : (TauCeti.TopCat.openCoverSingularBicomplex V (ModuleCat.of R R)).total
      (ComplexShape.down ℕ) ⟶
        ((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj Y :=
    TauCeti.TopCat.openCoverSingularTotalAugmentation V (ModuleCat.of R R)
  change HomologicalComplex₂.total.map
    (cechCoveredSingularBicomplexMap (R := R) U V f r hf) (ComplexShape.down ℕ) ≫ aV =
      aU ≫ SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of R R)
  apply HomologicalComplex.Hom.ext
  funext n
  change (HomologicalComplex₂.total.map
    (cechCoveredSingularBicomplexMap (R := R) U V f r hf) (ComplexShape.down ℕ)).f n ≫
    aV.f n =
      aU.f n ≫
        (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of R R)).f n
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  rw [HomologicalComplex₂.ιTotal_map_assoc]
  cases p with
  | zero =>
      have hq : q = n := by simpa using hpq
      subst q
      let F := (singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)
      have hU : (TauCeti.TopCat.openCoverSingularBicomplex U (ModuleCat.of R R)).ιTotal
          (ComplexShape.down ℕ) 0 n n hpq ≫ aU.f n = (F.map (cechNerveBase U 0)).f n :=
        TauCeti.TopCat.ιTotal_openCoverSingularTotalAugmentation_f_zero U _ n
      have hV : (TauCeti.TopCat.openCoverSingularBicomplex V (ModuleCat.of R R)).ιTotal
          (ComplexShape.down ℕ) 0 n n hpq ≫ aV.f n = (F.map (cechNerveBase V 0)).f n :=
        TauCeti.TopCat.ιTotal_openCoverSingularTotalAugmentation_f_zero V _ n
      have hbase : cechCoveredNerveMap U V f r hf 0 ≫ cechNerveBase V 0 =
          cechNerveBase U 0 ≫ f := by
        ext x
        exact cechCoveredNerveMap_base U V f r hf 0 x
      have hmap : (F.map (cechCoveredNerveMap U V f r hf 0)).f n ≫
          (F.map (cechNerveBase V 0)).f n =
            (F.map (cechNerveBase U 0)).f n ≫ (F.map f).f n := by
        rw [← HomologicalComplex.comp_f, ← Functor.map_comp,
          ← HomologicalComplex.comp_f, ← Functor.map_comp, hbase]
      exact (congrArg (fun φ =>
        ((cechCoveredSingularBicomplexMap (R := R) U V f r hf).f 0).f n ≫ φ) hV).trans
          (hmap.trans ((congrArg (fun φ => φ ≫ (F.map f).f n) hU).symm.trans
            (Category.assoc _ _ _)))
  | succ p =>
      have hU := TauCeti.TopCat.ιTotal_openCoverSingularTotalAugmentation_f_succ
        U (ModuleCat.of R R) p q n hpq
      have hV := TauCeti.TopCat.ιTotal_openCoverSingularTotalAugmentation_f_succ
        V (ModuleCat.of R R) p q n hpq
      have lhs := congrArg (fun φ =>
        ((cechCoveredSingularBicomplexMap (R := R) U V f r hf).f (p + 1)).f q ≫ φ) hV
      have rhs := congrArg (fun φ =>
        φ ≫ (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of R R)).f n) hU
      exact lhs.trans ((comp_zero).trans ((zero_comp).symm.trans
        (rhs.symm.trans (Category.assoc _ _ _))))

variable {A : Type u} [AddCommGroup A] [Module R A]

/-- Pullback of the augmentation comparison commutes with the actual map of bases. -/
theorem singularToCechSingularCochainMap_natural :
    TopCat.singularCochainComplexMap (R := ModuleCat.of R R) (k := R)
      (M := ModuleCat.of R A) f ≫ singularToCechSingularCochainMap U
        (ModuleCat.of R R) (ModuleCat.of R A) =
      singularToCechSingularCochainMap V (ModuleCat.of R R) (ModuleCat.of R A) ≫
        cechSingularCoveredCochainMap (R := R) (A := A) U V f r hf := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  have h := congrArg (fun φ => φ.f n)
    (cechCoveredSingularAugmentation_natural (R := R) U V f r hf)
  exact congrArg (fun φ => φ ≫ c) h.symm

end Smoothability
