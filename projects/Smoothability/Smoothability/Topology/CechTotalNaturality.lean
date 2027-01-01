/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechCoveredNerve
public import Smoothability.Topology.CechTotalDifferential

/-! # Naturality of the actual continuous Čech to total-cochain comparison -/

public section
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology

universe u

namespace Smoothability
variable {X Y : TopCat.{u}} {ι κ : Type u} (U : ι → Opens X) (V : κ → Opens Y)
  (f : X ⟶ Y) (r : ι → κ) (hf : ∀ i, Set.MapsTo f (U i) (V (r i)))
  {R A : Type u} [CommRing R] [AddCommGroup A] [Module R A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul R A]

/-- The induced map of the original singular Čech bicomplexes, retaining the actual point maps. -/
@[expose] def cechCoveredSingularBicomplexMap :
    TauCeti.TopCat.openCoverSingularBicomplex U (ModuleCat.of R R) ⟶
      TauCeti.TopCat.openCoverSingularBicomplex V (ModuleCat.of R R) :=
  (alternatingFaceMapComplex (ChainComplex (ModuleCat.{u} R) ℕ)).map <|
    ((SimplicialObject.whiskering TopCat.{u} (ChainComplex (ModuleCat.{u} R) ℕ)).obj
      ((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R))).map
        (Arrow.mapCechNerve (cechCoveredArrowMap U V f r hf))

/-- Vertex evaluation on the nerve commutes with the original map of covered spaces. -/
theorem cechNerveSingularZeroCochain_coveredPullback (n : ℕ)
    (c : CechContinuousCochain (fun j => (V j : Set Y)) A n) :
    ((cechCoveredSingularBicomplexMap (R := R) U V f r hf).f n).f 0 ≫
      cechNerveSingularZeroCochain (R := R) V n c =
        cechNerveSingularZeroCochain U n
          (cechCoveredPullback (fun i => (U i : Set X)) (fun j => (V j : Set Y))
            f.hom r hf n c) := by
  change (SSet.chainComplexMap (TopCat.toSSet.map (cechCoveredNerveMap U V f r hf n))
    (ModuleCat.of R R)).f 0 ≫ singularZeroCochain _ _ = singularZeroCochain _ _
  rw [singularZeroCochain_natural]
  apply congrArg (singularZeroCochain (R := R) (CechNerveSpace U n))
  funext x
  exact cechNerveCochainValue_coveredPullback U V f r hf n c x

/-- The actual total cochain retains its coefficient values under maps of covered spaces. -/
theorem cechTotalCochain_coveredPullback (n : ℕ)
    (c : CechContinuousCochain (fun j => (V j : Set Y)) A n) :
    (HomologicalComplex₂.total.map
      (cechCoveredSingularBicomplexMap (R := R) U V f r hf)
        (ComplexShape.down ℕ)).f n ≫ cechTotalCochain (R := R) V n c =
          cechTotalCochain U n
            (cechCoveredPullback (fun i => (U i : Set X)) (fun j => (V j : Set Y))
              f.hom r hf n c) := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  rw [HomologicalComplex₂.ιTotal_map_assoc]
  cases q with
  | zero =>
      have hp : p = n := hpq
      subst p
      rw [ι_cechTotalCochain_zero, ι_cechTotalCochain_zero]
      exact cechNerveSingularZeroCochain_coveredPullback U V f r hf n c
  | succ q =>
      rw [ι_cechTotalCochain_succ, ι_cechTotalCochain_succ, Limits.comp_zero]

/-- Pullback on the actual Čech–singular total-cochain complexes. -/
@[expose] def cechSingularCoveredCochainMap :
    CechSingularCochainComplex V (ModuleCat.of R R) (ModuleCat.of R A) ⟶
      CechSingularCochainComplex U (ModuleCat.of R R) (ModuleCat.of R A) :=
  (TauCeti.ChainComplex.linearYonedaFunctor R (ModuleCat.of R A)).map
    (HomologicalComplex₂.total.map (cechCoveredSingularBicomplexMap (R := R) U V f r hf)
      (ComplexShape.down ℕ)).op

/-- The full Čech-to-total comparison is natural under the actual map of covered spaces. -/
theorem continuousCechToSingularTotal_natural [DiscreteTopology A] :
    continuousCechToSingularTotal (R := R) (A := A) V ≫
      cechSingularCoveredCochainMap U V f r hf =
        cechCoveredCochainMap (R := R) (A := A) (fun i => (U i : Set X))
          (fun j => (V j : Set Y)) f.hom r hf ≫ continuousCechToSingularTotal U := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  exact cechTotalCochain_coveredPullback U V f r hf n c

end Smoothability
