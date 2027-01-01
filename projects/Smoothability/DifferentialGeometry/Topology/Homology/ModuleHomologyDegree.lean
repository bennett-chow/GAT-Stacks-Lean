/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors

Adapted from the producer source recorded in source-provenance.json for the
isolated Lean 4.36 integration. The original producer file is unchanged.
-/
module

public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ModuleHomologyMaps
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# ModuleHomologyDegree

Forward port of the recorded producer source.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v w

namespace DifferentialGeometry.Topology

variable {R : Type u} [Ring R] {ι : Type w} {shape : ComplexShape ι}
  {K L : HomologicalComplex (ModuleCat.{v} R) shape}

theorem exists_moduleCycle_map_of_eq (φ : K ⟶ L) {n t : ι} (h : n = t)
    (z : LinearMap.ker (K.sc n).g.hom) :
    ∃ z' : LinearMap.ker (L.sc t).g.hom,
      z'.val = (L.XIsoOfEq h).hom (φ.f n z.val) ∧
      moduleHomologyClass (L.sc t) z' =
        eqToHom (congrArg (fun i => L.homology i) h)
          (HomologicalComplex.homologyMap φ n (moduleHomologyClass (K.sc n) z)) := by
  subst t
  refine ⟨moduleCycleMap ((HomologicalComplex.shortComplexFunctor _ _ n).map φ) z, ?_, ?_⟩
  · rfl
  · exact (moduleHomologyClass_map ((HomologicalComplex.shortComplexFunctor _ _ n).map φ) z).symm

end DifferentialGeometry.Topology
