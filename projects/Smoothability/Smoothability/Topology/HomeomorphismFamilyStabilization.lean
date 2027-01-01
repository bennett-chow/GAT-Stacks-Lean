/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TopologicalHomeomorphismSimplicial

/-! # Stabilization of original homeomorphism families

Add the identity on a pointed topological factor, using the actual product
homeomorphism and reassociation. The map is injective, respects parameter
pullback and gives the corresponding map of simplicial groups. These are
finite-stage stabilization maps, not a stable classification theorem.
-/

public section
noncomputable section

open CategoryTheory

namespace Smoothability.TopologicalHomeomorphismFamily

variable {P Q F : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace F] [Zero F]
  (V : Type*) [TopologicalSpace V] [Zero V]

/-- Stabilization is a group homomorphism on the original parameterized maps. -/
@[expose] def stabilize : TopologicalHomeomorphismFamily P F →*
    TopologicalHomeomorphismFamily P (F × V) where
  toFun e := ⟨(Homeomorph.prodAssoc P F V).symm.trans
    ((e.homeomorph.prodCongr (Homeomorph.refl V)).trans (Homeomorph.prodAssoc P F V)),
    ⟨fun z => e.projection (z.1, z.2.1), by
    intro p
    change ((e.homeomorph (p, 0)).1, ((e.homeomorph (p, 0)).2, (0 : V))) = (p, (0, 0))
    rw [e.zeroSection p]⟩⟩
  map_one' := by
    apply ext
    intro z
    rfl
  map_mul' e d := by
    apply ext
    intro z
    rfl

/-- The original moving fibre coordinate changes; the new coordinate is literally fixed. -/
theorem stabilize_apply (e : TopologicalHomeomorphismFamily P F) (p : P) (v : F) (w : V) :
    (stabilize V e).homeomorph (p, (v, w)) =
      (p, ((e.homeomorph (p, v)).2, w)) := by
  change ((e.homeomorph (p, v)).1, ((e.homeomorph (p, v)).2, w)) = _
  rw [e.projection (p, v)]

/-- The inverse stabilizes the original jointly continuous inverse. -/
theorem stabilize_inverse_apply (e : TopologicalHomeomorphismFamily P F)
    (p : P) (v : F) (w : V) :
    (stabilize V e).homeomorph.symm (p, (v, w)) =
      (p, ((e.homeomorph.symm (p, v)).2, w)) := by
  change ((e.homeomorph.symm (p, v)).1, ((e.homeomorph.symm (p, v)).2, w)) = _
  rw [e.inverse_projection (p, v)]

/-- Restriction to the zero slice recovers the original family, so stabilization is faithful. -/
theorem stabilize_injective : Function.Injective (stabilize (P := P) (F := F) V) := by
  intro e d h
  apply ext
  rintro ⟨p, v⟩
  have he := congrArg (fun a : TopologicalHomeomorphismFamily P (F × V) =>
    a.homeomorph (p, (v, 0))) h
  rw [stabilize_apply, stabilize_apply] at he
  apply Prod.ext
  · exact (e.projection (p, v)).trans (d.projection (p, v)).symm
  · exact congrArg (fun z : P × (F × V) => z.2.1) he

/-- Stabilization commutes with pullback along the specified continuous parameter map. -/
theorem stabilize_pullback (f : C(Q, P)) (e : TopologicalHomeomorphismFamily P F) :
    stabilize V (pullback f e) = pullback f (stabilize V e) := by
  apply ext
  rintro ⟨q, v, w⟩
  rw [stabilize_apply, pullback_apply, pullback_apply, stabilize_apply]

end Smoothability.TopologicalHomeomorphismFamily

universe u

namespace Smoothability.TopologicalHomeomorphismFamily

variable (F V : Type u) [TopologicalSpace F] [Zero F] [TopologicalSpace V] [Zero V]

/-- The actual finite-stage stabilization maps commute with all simplex operators. -/
@[expose] def simplicialStabilization : simplicial F ⟶ simplicial (F × V) where
  app _ := GrpCat.ofHom (stabilize V)
  naturality := by
    intro m n f
    apply GrpCat.ext
    intro e
    exact stabilize_pullback V (SimplexCategory.toTop₀.map f.unop).hom e

/-- In each simplex degree, the simplicial map is the original fibre stabilization. -/
theorem simplicialStabilization_app (n : SimplexCategoryᵒᵖ)
    (e : (simplicial F).obj n) :
    (simplicialStabilization F V).app n e = stabilize V e := rfl

end Smoothability.TopologicalHomeomorphismFamily
