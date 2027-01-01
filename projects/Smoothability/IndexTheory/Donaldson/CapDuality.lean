/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors

Adapted from the producer source recorded in source-provenance.json.
The original producer file is unchanged.
-/
module

public import IndexTheory.Donaldson.IntersectionForm
public import IndexTheory.Donaldson.Model4
public import DifferentialGeometry.Topology.Homology.ManifoldCapDuality

/-!
# Cap duality for the supplied actual fundamental class

The upstream geometric theorem applies directly to the local-generator predicate.
Neither uniqueness up to sign nor simple connectivity is needed for this adapter.
-/

@[expose] public section
namespace IndexTheory.Donaldson
noncomputable section
open DifferentialGeometry.Topology

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M]

/-- Every class satisfying our actual local-generator condition gives the
middle-dimensional cap bijection. No algebraic perfectness is assumed. -/
theorem cap_two_bijective (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) :
    Function.Bijective (fun a : IntegralH2 M =>
      integralSingularCohomologyCapProduct 2 2 a u) := by
  exact integralSingularCohomologyCapProduct_bijective_of_chartedSpace_of_local_generators
    (E := Model4) (X := M) 2 2 (by simp [Model4]) u hu

/-- The actual cap map as a linear map, retaining its supplied fundamental class. -/
def capTwoLinearMap (u : integralSingularHomology 4 M) :
    IntegralH2 M →ₗ[ℤ] integralSingularHomology 2 M where
  toFun a := integralSingularCohomologyCapProduct 2 2 a u
  map_add' := by intros; simp
  map_smul' := by
    intro z a
    simp only [map_smul, integer_smul_linearMap_apply, RingHom.id_apply]
    exact (Int.cast_smul_eq_zsmul ℤ z
      (integralSingularCohomologyCapProduct 2 2 a u)).symm

/-- A genuine integral linear equivalence H² → H₂ from the chosen orientation. -/
def capTwoEquiv (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    IntegralH2 M ≃ₗ[ℤ] integralSingularHomology 2 M :=
  LinearEquiv.ofBijective (capTwoLinearMap u) (cap_two_bijective u hu)

@[simp] theorem capTwoEquiv_apply (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) (a : IntegralH2 M) :
    capTwoEquiv u hu a = integralSingularCohomologyCapProduct 2 2 a u := by rfl

end
end IndexTheory.Donaldson
