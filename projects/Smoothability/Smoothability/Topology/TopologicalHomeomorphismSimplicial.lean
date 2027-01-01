/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TopologicalHomeomorphismFamily
public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.SimplicialGroup

/-! # Actual homeomorphism families over the standard simplices

In degree `n`, the group consists of actual homeomorphisms of
`StdSimplex ℝ (Fin (n + 1)) × F` preserving projection and the zero section.
The simplicial maps are parameter pullbacks along the original affine maps
of standard simplices. Functoriality uses the actual parameter pullback laws.

The forgotten simplicial set is Kan by the simplicial-group theorem. No
classifying-space universal property or PL comparison is asserted.
-/

public section
noncomputable section

open CategoryTheory Convexity
open scoped Simplicial

universe u

namespace Smoothability.TopologicalHomeomorphismFamily

variable (F : Type u) [TopologicalSpace F] [Zero F]

/-- The simplicial group of genuine original zero-preserving homeomorphism
families on the standard topological simplices. -/
@[expose] def simplicial : SimplicialObject GrpCat.{u} where
  obj n := GrpCat.of (TopologicalHomeomorphismFamily
    (SimplexCategory.toTop₀.obj n.unop) F)
  map f := GrpCat.ofHom (pullback (SimplexCategory.toTop₀.map f.unop).hom)
  map_id n := by
    apply GrpCat.ext
    intro e
    change pullback (SimplexCategory.toTop₀.map (𝟙 n.unop)).hom e = e
    have h := congrArg TopCat.Hom.hom (SimplexCategory.toTop₀.map_id n.unop)
    change (SimplexCategory.toTop₀.map (𝟙 n.unop)).hom =
      ContinuousMap.id (SimplexCategory.toTop₀.obj n.unop) at h
    rw [h]
    exact pullback_id e
  map_comp f g := by
    apply GrpCat.ext
    intro e
    change pullback (SimplexCategory.toTop₀.map (g.unop ≫ f.unop)).hom e =
      pullback (SimplexCategory.toTop₀.map g.unop).hom
        (pullback (SimplexCategory.toTop₀.map f.unop).hom e)
    simpa only [Functor.map_comp, TopCat.hom_comp] using
      pullback_comp (SimplexCategory.toTop₀.map f.unop).hom
        (SimplexCategory.toTop₀.map g.unop).hom e

/-- Every simplicial operator is the canonical pullback of the original
total homeomorphism along its actual topological simplex map. -/
theorem simplicial_map_apply {m n : SimplexCategory} (f : m ⟶ n)
    (e : TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) F)
    (t : SimplexCategory.toTop₀.obj m) (v : F) :
    ((simplicial F).map f.op e).homeomorph (t, v) =
      (t, (e.homeomorph (SimplexCategory.toTop₀.map f t, v)).2) := rfl

/-- The inverse of a simplicial pullback evaluates the original inverse at
the same actual simplex parameter. -/
theorem simplicial_map_inverse_apply {m n : SimplexCategory} (f : m ⟶ n)
    (e : TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) F)
    (t : SimplexCategory.toTop₀.obj m) (v : F) :
    ((simplicial F).map f.op e).homeomorph.symm (t, v) =
      (t, (e.homeomorph.symm (SimplexCategory.toTop₀.map f t, v)).2) := rfl

/-- A face restricts the actual family along the corresponding affine
coface map of the original standard simplex. -/
theorem simplicial_face_apply {n : ℕ} (i : Fin (n + 2))
    (e : TopologicalHomeomorphismFamily (StdSimplex ℝ (Fin (n + 2))) F)
    (t : StdSimplex ℝ (Fin (n + 1))) (v : F) :
    ((simplicial F).δ i e).homeomorph (t, v) =
      (t, (e.homeomorph (StdSimplex.map (SimplexCategory.δ i).toOrderHom t, v)).2) := rfl

/-- The inverse face formula uses the original inverse, without new inverse
compatibility or continuity assumptions. -/
theorem simplicial_face_inverse_apply {n : ℕ} (i : Fin (n + 2))
    (e : TopologicalHomeomorphismFamily (StdSimplex ℝ (Fin (n + 2))) F)
    (t : StdSimplex ℝ (Fin (n + 1))) (v : F) :
    ((simplicial F).δ i e).homeomorph.symm (t, v) =
      (t, (e.homeomorph.symm (StdSimplex.map (SimplexCategory.δ i).toOrderHom t, v)).2) :=
  rfl

/-- A degeneracy pulls the actual family back along the corresponding affine
codegeneracy map, retaining the original fibre coordinate. -/
theorem simplicial_degeneracy_apply {n : ℕ} (i : Fin (n + 1))
    (e : TopologicalHomeomorphismFamily (StdSimplex ℝ (Fin (n + 1))) F)
    (t : StdSimplex ℝ (Fin (n + 2))) (v : F) :
    ((simplicial F).σ i e).homeomorph (t, v) =
      (t, (e.homeomorph (StdSimplex.map (SimplexCategory.σ i).toOrderHom t, v)).2) := rfl

/-- The inverse degeneracy formula retains the original inverse family. -/
theorem simplicial_degeneracy_inverse_apply {n : ℕ} (i : Fin (n + 1))
    (e : TopologicalHomeomorphismFamily (StdSimplex ℝ (Fin (n + 1))) F)
    (t : StdSimplex ℝ (Fin (n + 2))) (v : F) :
    ((simplicial F).σ i e).homeomorph.symm (t, v) =
      (t, (e.homeomorph.symm (StdSimplex.map (SimplexCategory.σ i).toOrderHom t, v)).2) :=
  rfl

/-- The simplicial set of actual original parameterized homeomorphisms. -/
@[expose] def simplicialSet : SSet.{u} := simplicial F ⋙ forget GrpCat

/-- The actual family simplicial set is Kan because it is the underlying
simplicial set of the constructed simplicial group. -/
instance instKanComplexSimplicialSet : (simplicialSet F).KanComplex :=
  SimplicialObject.kanComplex_comp_forget_grpCat (simplicial F)

end Smoothability.TopologicalHomeomorphismFamily
