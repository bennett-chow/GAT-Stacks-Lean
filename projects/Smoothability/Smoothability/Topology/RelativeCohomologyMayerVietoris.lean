/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeCochainComparison
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.MayerVietoris
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris

/-! # Gluing relative cohomology classes

The relative chain Mayer–Vietoris sequence is degreewise split for projective coefficients.
Dualizing gives the cochain sequence with the original restriction maps. Its middle exactness
allows compatible classes on two pieces to be glued.
-/

public section
noncomputable section

open CategoryTheory Limits Opposite TauCeti.ChainComplex

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

universe w

namespace Smoothability

variable {k : Type w} [CommRing k] (R M : ModuleCat.{w} k)

/-- The cochain map induced by the original morphism of simplicial pairs. -/
abbrev simplicialPairCochainMap {P Q : SSetPair.{w}} (f : P ⟶ Q) :
    (Q.chainComplex R).linearYonedaObj k M ⟶ (P.chainComplex R).linearYonedaObj k M :=
  (linearYonedaFunctor k M).map (SSetPair.chainComplexMap f R).op

/-- Relative cochain restriction reverses composition. -/
@[reassoc]
theorem simplicialPairCochainMap_comp {P Q T : SSetPair.{w}} (f : P ⟶ Q) (g : Q ⟶ T) :
    simplicialPairCochainMap R M (f ≫ g) =
      simplicialPairCochainMap R M g ≫ simplicialPairCochainMap R M f := by
  simp [simplicialPairCochainMap, SSetPair.chainComplexMap]

/-- Relative simplicial cohomology with the displayed chain and cochain coefficient modules. -/
abbrev simplicialPairCohomology (P : SSetPair.{w}) (n : ℕ) : ModuleCat.{w} k :=
  ((P.chainComplex R).linearYonedaObj k M).homology n

/-- The relative cohomology map induced by a morphism of simplicial pairs. -/
abbrev simplicialPairCohomologyMap {P Q : SSetPair.{w}} (f : P ⟶ Q) (n : ℕ) :
    simplicialPairCohomology R M Q n ⟶ simplicialPairCohomology R M P n :=
  HomologicalComplex.homologyMap (simplicialPairCochainMap R M f) n

instance simplicialPairCohomologyMap_isIso {P Q : SSetPair.{w}} (f : P ⟶ Q)
    [IsIso f] (n : ℕ) : IsIso (simplicialPairCohomologyMap R M f n) := by
  have : IsIso (simplicialPairCochainMap R M f) := by
    have : IsIso (SSetPair.chainComplexMap f R) :=
      Functor.map_isIso ((SSetPair.chainComplexFunctor (ModuleCat.{w} k)).obj R) f
    have : IsIso (SSetPair.chainComplexMap f R).op := CategoryTheory.isIso_op _
    exact Functor.map_isIso (linearYonedaFunctor k M) _
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp (quasiIsoAt_of_isIso _ n)

/-- Relative cohomology reverses the original composition of pair maps. -/
@[reassoc]
theorem simplicialPairCohomologyMap_comp {P Q T : SSetPair.{w}}
    (f : P ⟶ Q) (g : Q ⟶ T) (n : ℕ) :
    simplicialPairCohomologyMap R M (f ≫ g) n =
      simplicialPairCohomologyMap R M g n ≫ simplicialPairCohomologyMap R M f n := by
  rw [simplicialPairCohomologyMap, simplicialPairCochainMap_comp]
  exact HomologicalComplex.homologyMap_comp _ _ n

variable {P₁ P₂ P₃ P₄ : SSetPair.{w}}
  {t : P₁ ⟶ P₂} {l : P₁ ⟶ P₃} {r : P₂ ⟶ P₄} {b : P₃ ⟶ P₄}

/-- The relative cochain Mayer–Vietoris sequence with the original restriction maps. -/
abbrev relativeMayerVietorisCochainSequence (sq : CommSq t l r b) :
    ShortComplex (CochainComplex (ModuleCat.{w} k) ℕ) :=
  ShortComplex.mk
    (biprod.lift (simplicialPairCochainMap R M r) (simplicialPairCochainMap R M b))
    (biprod.desc (simplicialPairCochainMap R M t) (-simplicialPairCochainMap R M l))
    (by simp [← simplicialPairCochainMap_comp, sq.w])

/-- The relative cochain Mayer–Vietoris sequence is short exact. The degreewise projectivity
of the relative chain quotient supplies the splitting needed to apply `Hom(-, M)`. -/
theorem shortExact_relativeMayerVietorisCochainSequence [Module.Projective k R]
    (sqL : IsPushout t.left l.left r.left b.left) [Mono t.left]
    (sqR : IsPushout t.right l.right r.right b.right) [Mono t.right] :
    (relativeMayerVietorisCochainSequence R M
      ⟨MorphismProperty.Arrow.Hom.ext sqL.w sqR.w⟩).ShortExact := by
  change (ShortComplex.mk
    (biprod.lift ((linearYonedaFunctor k M).map (SSetPair.chainComplexMap r R).op)
      ((linearYonedaFunctor k M).map (SSetPair.chainComplexMap b R).op))
    (biprod.desc ((linearYonedaFunctor k M).map (SSetPair.chainComplexMap t R).op)
      (-(linearYonedaFunctor k M).map (SSetPair.chainComplexMap l R).op)) _).ShortExact
  let S := ShortComplex.mk _ _ (SSetPair.mayerVietoris_chainComplex_zero R t l r b
    (MorphismProperty.Arrow.Hom.ext sqL.w sqR.w))
  have hS : S.ShortExact := SSetPair.shortExact_mayerVietoris R sqL sqR
  have hsplit (i : ℕ) : IsSplitMono (S.f.f i) := by
    have : Projective (S.map (HomologicalComplex.eval (ModuleCat k) (.down ℕ) i)).X₃ :=
      relativeChainModule_projective R P₄ i
    have hi := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS i
    exact hi.splittingOfProjective.isSplitMono_f
  let : ∀ i, IsSplitMono (S.f.f i) := hsplit
  have he := (linearYonedaFunctor k M).mapIso_biprod_opIso_trans_mapBiprod_inv
    (P₂.chainComplex R) (P₃.chainComplex R)
  refine ShortComplex.shortExact_of_iso (Iso.symm ?_)
    (shortExact_map_linearYonedaFunctor k M hS)
  refine ShortComplex.isoMk (Iso.refl ((linearYonedaFunctor k M).obj (op (P₄.chainComplex R))))
    (((linearYonedaFunctor k M).mapIso (biprod.opIso _ _) ≪≫
      (linearYonedaFunctor k M).mapBiprod _ _).symm)
    (Iso.refl ((linearYonedaFunctor k M).obj (op (P₁.chainComplex R)))) ?_ ?_
  · rw [Iso.symm_hom, he]
    dsimp [S, ShortComplex.op, -linearYonedaFunctor_obj]
    simp [biprod.desc_eq, ← Functor.map_comp, ← op_comp, -linearYonedaFunctor_obj]
  · rw [Iso.symm_hom, he]
    dsimp [S, ShortComplex.op, -linearYonedaFunctor_obj]
    apply biprod.hom_ext' <;>
      simp [← Functor.map_comp, ← op_comp, -linearYonedaFunctor_obj]

/-- Compatible relative cohomology classes on a simplicial pushout glue to a class on the union.
Compatibility and both conclusion equations use maps induced by the given maps of pairs. -/
theorem relativeMayerVietorisCohomology_glue [Module.Projective k R]
    (sqL : IsPushout t.left l.left r.left b.left) [Mono t.left]
    (sqR : IsPushout t.right l.right r.right b.right) [Mono t.right] (n : ℕ)
    (a₂ : ((P₂.chainComplex R).linearYonedaObj k M).homology n)
    (a₃ : ((P₃.chainComplex R).linearYonedaObj k M).homology n)
    (ha : HomologicalComplex.homologyMap (simplicialPairCochainMap R M t) n a₂ =
      HomologicalComplex.homologyMap (simplicialPairCochainMap R M l) n a₃) :
    ∃ a₄ : ((P₄.chainComplex R).linearYonedaObj k M).homology n,
      HomologicalComplex.homologyMap (simplicialPairCochainMap R M r) n a₄ = a₂ ∧
      HomologicalComplex.homologyMap (simplicialPairCochainMap R M b) n a₄ = a₃ := by
  have hS := shortExact_relativeMayerVietorisCochainSequence R M sqL sqR
  let u := (biprod.inl : _ ⟶ _ ⊞ ((P₃.chainComplex R).linearYonedaObj k M).homology n) a₂ +
    (biprod.inr : _ ⟶ ((P₂.chainComplex R).linearYonedaObj k M).homology n ⊞ _) a₃
  have hu : biprod.desc
      (HomologicalComplex.homologyMap (simplicialPairCochainMap R M t) n)
      (HomologicalComplex.homologyMap (-simplicialPairCochainMap R M l) n) u = 0 := by
    simp [u, map_add, ← ConcreteCategory.comp_apply, HomologicalComplex.homologyMap_neg, ha]
  obtain ⟨a₄, h₄⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (hS.biprod_homology_exact₂ n) u hu
  refine ⟨a₄, ?_, ?_⟩
  · have h := congrArg (fun z => (biprod.fst : _ ⊞
        ((P₃.chainComplex R).linearYonedaObj k M).homology n ⟶ _) z) h₄
    simpa [u, map_add, ← ConcreteCategory.comp_apply] using h
  · have h := congrArg (fun z => (biprod.snd :
        ((P₂.chainComplex R).linearYonedaObj k M).homology n ⊞ _ ⟶ _) z) h₄
    simpa [u, map_add, ← ConcreteCategory.comp_apply] using h

end Smoothability
