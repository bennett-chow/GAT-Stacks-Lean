/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TopologicalHomeomorphismSimplicial
public import Smoothability.Topology.HomeomorphismFamilyCompactOpen
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-! # Actual homeomorphism families and the original singular complex

In degree n, the compact-open presentation consists of continuous maps from
the original standard n-simplex to the original origin-fixing homeomorphism
group. The operators are precomposition by the original affine simplex maps.
The family/compact-open equivalence is a natural isomorphism of simplicial
groups. After forgetting the group structure, Mathlib's actual singular
complex is recovered using `TopCat.toSSetObjEquiv`, which handles its ULifts.

This is a singular-complex identification. It makes no classifying-space,
universal-bundle, Kister, PL, or Kirby--Siebenmann claim.
-/

public section
noncomputable section

open CategoryTheory Convexity
open scoped Simplicial

universe u

namespace Smoothability.TopologicalHomeomorphismFamily

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Continuous simplices in the original compact-open group, with pointwise
group operations and the original continuous affine parameter pullbacks. -/
@[expose] def compactOpenSimplicial : SimplicialObject GrpCat.{u} where
  obj n := GrpCat.of C(SimplexCategory.toTop₀.obj n.unop, OriginHomeomorphism E)
  map f := GrpCat.ofHom
    (ContinuousMap.compMonoidHom' (SimplexCategory.toTop₀.map f.unop).hom)
  map_id n := by
    apply GrpCat.ext
    intro a
    change a.comp (SimplexCategory.toTop₀.map (𝟙 n.unop)).hom = a
    have h := congrArg TopCat.Hom.hom (SimplexCategory.toTop₀.map_id n.unop)
    change (SimplexCategory.toTop₀.map (𝟙 n.unop)).hom =
      ContinuousMap.id (SimplexCategory.toTop₀.obj n.unop) at h
    rw [h]
    exact ContinuousMap.comp_id a
  map_comp f g := by
    apply GrpCat.ext
    intro a
    change a.comp (SimplexCategory.toTop₀.map (g.unop ≫ f.unop)).hom =
      (a.comp (SimplexCategory.toTop₀.map f.unop).hom).comp
        (SimplexCategory.toTop₀.map g.unop).hom
    rw [Functor.map_comp, TopCat.hom_comp]
    rfl

/-- Each simplicial operator is the literal precomposition of continuous maps. -/
theorem compactOpenSimplicial_map_eq_comp {m n : SimplexCategory} (f : m ⟶ n)
    (a : C(SimplexCategory.toTop₀.obj n, OriginHomeomorphism E)) :
    (compactOpenSimplicial E).map f.op a =
      a.comp (SimplexCategory.toTop₀.map f).hom := rfl

/-- The original family/compact-open correspondence is simplicially natural
and retains the pointwise group law, including its composition order. -/
@[expose] def compactOpenSimplicialIso : simplicial E ≅ compactOpenSimplicial E :=
  NatIso.ofComponents
    (fun n => (compactOpenMulEquiv
      (P := SimplexCategory.toTop₀.obj n.unop) (E := E)).toGrpIso)
    (by
      intro m n f
      apply GrpCat.ext
      intro e
      change (pullback (SimplexCategory.toTop₀.map f.unop).hom e).asContinuousMap =
        e.asContinuousMap.comp (SimplexCategory.toTop₀.map f.unop).hom
      exact asContinuousMap_pullback (SimplexCategory.toTop₀.map f.unop).hom e)

/-- The underlying continuous-simplex object is the actual standard singular
complex. The existing equivalence removes exactly Mathlib's canonical ULifts. -/
@[expose] def compactOpenSimplicialSetIsoSingular :
    (compactOpenSimplicial E ⋙ forget GrpCat) ≅
      TopCat.toSSet.obj (TopCat.of (OriginHomeomorphism E)) :=
  NatIso.ofComponents
    (fun n => (TopCat.toSSetObjEquiv (TopCat.of (OriginHomeomorphism E)) n).symm.toIso)
    (by
      intro m n f
      apply ConcreteCategory.hom_ext
      intro a
      change (TopCat.toSSetObjEquiv (TopCat.of (OriginHomeomorphism E)) n).symm
          (a.comp (SimplexCategory.toTop₀.map f.unop).hom) =
        (TopCat.toSSet.obj (TopCat.of (OriginHomeomorphism E))).map f
          ((TopCat.toSSetObjEquiv (TopCat.of (OriginHomeomorphism E)) m).symm a)
      exact (TopCat.toSSetObjEquiv_symm_naturality
        (X := TopCat.of (OriginHomeomorphism E)) f.unop
        (show C(StdSimplex ℝ (Fin (m.unop.len + 1)), OriginHomeomorphism E) from a)).symm)

/-- Actual zero-preserving product families over standard simplices identify
with the actual singular complex of the original compact-open group. -/
@[expose] def simplicialSetIsoSingular :
    simplicialSet E ≅ TopCat.toSSet.obj (TopCat.of (OriginHomeomorphism E)) :=
  Functor.isoWhiskerRight (compactOpenSimplicialIso E) (forget GrpCat) ≪≫
    compactOpenSimplicialSetIsoSingular E

/-- Under the standard singular-simplex equivalence, the resulting simplex
is precisely the original compact-open family map. -/
theorem toSSetObjEquiv_simplicialSetIsoSingular_hom
    (n : SimplexCategoryᵒᵖ) (e : (simplicialSet E).obj n) :
    TopCat.toSSetObjEquiv (TopCat.of (OriginHomeomorphism E)) n
        ((simplicialSetIsoSingular E).hom.app n e) = e.asContinuousMap := by
  change (TopCat.toSSetObjEquiv (TopCat.of (OriginHomeomorphism E)) n)
      ((TopCat.toSSetObjEquiv (TopCat.of (OriginHomeomorphism E)) n).symm
        e.asContinuousMap) = e.asContinuousMap
  exact Equiv.apply_symm_apply _ _

/-- Forward evaluation in the singular complex is the original total map's
fibre coordinate at the same original simplex point. -/
theorem simplicialSetIsoSingular_hom_apply
    (n : SimplexCategoryᵒᵖ) (e : (simplicialSet E).obj n)
    (t : SimplexCategory.toTop₀.obj n.unop) (v : E) :
    ((TopCat.toSSetObjEquiv (TopCat.of (OriginHomeomorphism E)) n
      ((simplicialSetIsoSingular E).hom.app n e)) t).val v =
        (e.homeomorph (t, v)).2 := by
  rw [toSSetObjEquiv_simplicialSetIsoSingular_hom]
  rfl

/-- Reconstructing a family from an actual singular simplex retains the
literal fibre map, without changing the simplex or the underlying model. -/
theorem simplicialSetIsoSingular_inv_apply (n : SimplexCategoryᵒᵖ)
    (a : (TopCat.toSSet.obj (TopCat.of (OriginHomeomorphism E))).obj n)
    (t : SimplexCategory.toTop₀.obj n.unop) (v : E) :
    ((simplicialSetIsoSingular E).inv.app n a).homeomorph (t, v) =
      (t, ((TopCat.toSSetObjEquiv (TopCat.of (OriginHomeomorphism E)) n a) t).val v) :=
  rfl

/-- The inverse total map reconstructed from a singular simplex uses the
actual inverse homeomorphism at the same simplex point. -/
theorem simplicialSetIsoSingular_inv_inverse_apply (n : SimplexCategoryᵒᵖ)
    (a : (TopCat.toSSet.obj (TopCat.of (OriginHomeomorphism E))).obj n)
    (t : SimplexCategory.toTop₀.obj n.unop) (v : E) :
    ((simplicialSetIsoSingular E).inv.app n a).homeomorph.symm (t, v) =
      (t, ((TopCat.toSSetObjEquiv (TopCat.of (OriginHomeomorphism E)) n a) t).val.symm v) :=
  rfl

end Smoothability.TopologicalHomeomorphismFamily
