/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.MayerVietorisSign
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic

/-! # Exchanging the two open sets in singular Mayer--Vietoris -/

public section
noncomputable section

open CategoryTheory Limits Topology

universe w v u

namespace TopCat

variable {X : TopCat.{w}} {C : Type u} [Category.{v} C]
  [HasCoproducts.{w} C] [Abelian C] (R : C) {U V : Set X}

/-- The identity on points regarded as a map between the two orders of an intersection. -/
@[expose] def intersectionSwap : of ↥(U ∩ V) ⟶ of ↥(V ∩ U) :=
  ofHom ⟨fun x => ⟨x, x.property.symm⟩, continuous_subtype_val.subtype_mk _⟩

/-- Reordering an open cover negates its actual singular connecting morphism,
after the canonical identity-on-points identification of the intersections. -/
theorem mayerVietorisδ_swap (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (n m : ℕ) (h : m + 1 = n) :
    mayerVietorisδ R hV hU ((Set.union_comm V U).trans hUV) n m h =
      -mayerVietorisδ R hU hV hUV n m h ≫
        SSet.homologyMap (toSSet.map (intersectionSwap (U := U) (V := V))) R m := by
  let σ : Fin 2 → Fin 2 := Fin.rev
  have hf : ∀ i, Set.MapsTo (𝟙 X) (![U, V] i) (![V, U] (σ i)) := by
    simp [σ, Fin.forall_fin_two, Set.MapsTo]
  let φ := X.smallSingularSubcomplexMap ![U, V] ![V, U] (𝟙 X) σ hf
  have hφι : φ ≫ (X.smallSingularSubcomplex ![V, U]).ι =
      (X.smallSingularSubcomplex ![U, V]).ι := by
    dsimp only [φ]
    rw [smallSingularSubcomplexMap_ι, toSSet.map_id X, Category.comp_id]
  have hnat := SSet.mayerVietorisδ_naturality R
    (toSSet.map (intersectionSwap (U := U) (V := V))) (𝟙 _) (𝟙 _) φ
    (isPushout_toSSet_inter_smallSingularSubcomplex U V).flip
    (isPushout_toSSet_inter_smallSingularSubcomplex V U) ?_ ?_ ?_ ?_ n m h
  · have hι : SSet.homologyMap φ R n ≫
        SSet.homologyMap (X.smallSingularSubcomplex ![V, U]).ι R n =
        SSet.homologyMap (X.smallSingularSubcomplex ![U, V]).ι R n := by
      rw [← SSet.homologyMap_comp, hφι]
    have : Epi (SSet.homologyMap (X.smallSingularSubcomplex ![U, V]).ι R n) := by
      change Epi (HomologicalComplex.homologyMap
        (SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι R) n)
      rw [← TauCeti.smallSingularHomologyIso_hom R ![U, V]
        (TauCeti.isOpen_vecCons hU hV) ((TauCeti.iUnion_vecCons U V).trans hUV)]
      infer_instance
    apply (cancel_epi (SSet.homologyMap (X.smallSingularSubcomplex ![U, V]).ι R n)).mp
    rw [← hι, Category.assoc,
      homologyMap_ι_comp_mayerVietorisδ R hV hU ((Set.union_comm V U).trans hUV) n m h]
    rw [hι, Preadditive.comp_neg, ← Category.assoc,
      homologyMap_ι_comp_mayerVietorisδ R hU hV hUV n m h]
    rw [SSet.mayerVietorisδ_flip R
      (isPushout_toSSet_inter_smallSingularSubcomplex U V) n m h] at hnat
    simpa only [Preadditive.neg_comp] using hnat.symm
  · rw [Category.comp_id, ← Functor.map_comp]
    rfl
  · rw [Category.comp_id, ← Functor.map_comp]
    rfl
  · rw [Category.id_comp]
    apply (cancel_mono (X.smallSingularSubcomplex ![V, U]).ι).mp
    rw [Category.assoc, hφι, toSmallSingularSubcomplex_ι, toSmallSingularSubcomplex_ι]
  · rw [Category.id_comp]
    apply (cancel_mono (X.smallSingularSubcomplex ![V, U]).ι).mp
    rw [Category.assoc, hφι, toSmallSingularSubcomplex_ι, toSmallSingularSubcomplex_ι]

end TopCat
