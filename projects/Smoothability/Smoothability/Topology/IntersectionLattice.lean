/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import IndexTheory.Donaldson.IntegralFiniteGeneration
public import Smoothability.LinearAlgebra.IntegralLattice.ModuleRationalization
public import TauCeti.LinearAlgebra.IntegralLattice.Even
public import TauCeti.LinearAlgebra.IntegralLattice.Signature

/-!
# The integral lattice of the actual topological intersection pairing

The ambient space is the rationalization of actual singular H². The carrier is
exactly its image under unit tensors, and the canonical carrier isometry preserves
the cap-defined integral intersection pairing.
-/

public section

noncomputable section

open IndexTheory.Donaldson DifferentialGeometry.Topology
open TauCeti.IntegralLattice.ofIntegralForm
open scoped TensorProduct

namespace Smoothability

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]

/-- The rationalized integral intersection lattice of the supplied actual orientation. -/
def intersectionLattice (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    TauCeti.IntegralLattice (ℚ ⊗[ℤ] IntegralH2 M) := by
  letI := integralH2_finite u hu
  letI := integralH2_free u hu
  exact withModule (intersectionForm u) (intersectionForm_isSymm u)

/-- The ambient form is precisely scalar extension of the actual integral pairing. -/
theorem intersectionLattice_form (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) :
    (intersectionLattice u hu).form = (intersectionForm u).baseChange ℚ := by
  let := integralH2_finite u hu
  let := integralH2_free u hu
  exact withModule_form (intersectionForm u) (intersectionForm_isSymm u)

/-- Actual cohomology embeds as exactly the unit-tensor lattice, with no auxiliary carrier. -/
theorem intersectionLattice_carrier (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) :
    (intersectionLattice u hu).carrier =
      LinearMap.range (TensorProduct.mk ℤ ℚ (IntegralH2 M) 1) := by
  let := integralH2_finite u hu
  let := integralH2_free u hu
  exact withModule_carrier (intersectionForm u) (intersectionForm_isSymm u)

/-- The canonical integral isometry retains the actual intersection form. -/
def intersectionLatticeIsometry (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) :
    (intersectionForm u).IsometryEquiv (intersectionLattice u hu).integralForm := by
  letI := integralH2_finite u hu
  letI := integralH2_free u hu
  exact withModuleIsometry (intersectionForm u) (intersectionForm_isSymm u)

@[simp]
theorem intersectionLatticeIsometry_apply_coe (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) (a : IntegralH2 M) :
    (intersectionLatticeIsometry u hu a : ℚ ⊗[ℤ] IntegralH2 M) = 1 ⊗ₜ[ℤ] a := by
  let := integralH2_finite u hu
  let := integralH2_free u hu
  change (withModuleIsometry (intersectionForm u) (intersectionForm_isSymm u) a :
    ℚ ⊗[ℤ] IntegralH2 M) = _
  exact withModuleIsometry_apply_coe _ _ a

/-- The actual intersection lattice is unimodular. -/
theorem isUnimodular_intersectionLattice (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) : (intersectionLattice u hu).IsUnimodular := by
  let := integralH2_finite u hu
  let := integralH2_free u hu
  let := intersectionForm_isPerfPair u hu
  exact withModule_isUnimodular (intersectionForm u) (intersectionForm_isSymm u)

/-- Lattice rank is the rank of the same integral singular cohomology module. -/
theorem intersectionLattice_finrank (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) :
    Module.finrank ℤ (intersectionLattice u hu) = Module.finrank ℤ (IntegralH2 M) :=
  (intersectionLatticeIsometry u hu).toLinearEquiv.finrank_eq.symm

/-- Lattice parity is exactly evenness of the actual integral intersection pairing. -/
theorem intersectionLattice_isEven_iff (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) :
    (intersectionLattice u hu).IsEven ↔ ∀ a : IntegralH2 M, Even (intersectionForm u a a) := by
  exact (intersectionLattice u hu).isEven_iff_of_integralForm_equiv (intersectionForm u)
    (intersectionLatticeIsometry u hu).toLinearEquiv
    (fun a => (intersectionLatticeIsometry u hu).map_app a a)

end Smoothability
