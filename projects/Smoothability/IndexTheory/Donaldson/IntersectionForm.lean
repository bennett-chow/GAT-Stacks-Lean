/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors

Adapted from the source recorded in source-provenance.json for the isolated
Lean 4.36 integration. The original producer file is unchanged.
-/
module

public import IndexTheory.Donaldson.IntegralForm
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CapHomology
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ZeroAugmentation

/-!
# An actual integral intersection pairing

This is constructed on the upstream singular cohomology, using two cap products
and the normalized augmentation of singular H₀. The cup-product identification,
symmetry, integral finite generation and unimodularity are separate obligations.
They are not fields assumed by this definition.
-/

@[expose] public section

namespace IndexTheory.Donaldson

noncomputable section
open DifferentialGeometry.Topology
universe u
variable {M : Type u} [TopologicalSpace M]

/-- The actual degree-two integral singular cohomology module. -/
abbrev IntegralH2 (M : Type u) [TopologicalSpace M] :=
  integralSingularCohomology 2 M

/-- An integral fundamental class specified by its actual local restrictions. -/
def IsFundamentalClass4 (u : integralSingularHomology 4 M) : Prop :=
  ∀ p : M, Function.Bijective (fun z : ℤ =>
    z • integralAbsoluteToRelative 4 ({p}ᶜ : Set M) u)

/-- Evaluation commutes with the canonical integer action on linear maps.
This avoids an upstream integer-module instance mismatch in curried cap products. -/
theorem integer_smul_linearMap_apply {A C : Type*} [AddCommGroup A] [AddCommGroup C]
    [Module ℤ A] [Module ℤ C] (f : A →ₗ[ℤ] C) (z : ℤ) (x : A) :
    (z • f) x = z • f x := by
  let ev : (A →ₗ[ℤ] C) →+ C :=
    { toFun := fun g => g x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_zsmul ev z f

/-- `ε (b cap (a cap u))`. For degree two, the intended cup convention is
`<a cup b, u>`. Its equality with the chosen cup API remains a separate theorem. -/
def intersectionForm (u : integralSingularHomology 4 M) :
    LinearMap.BilinForm ℤ (IntegralH2 M) where
  toFun a :=
    { toFun := fun b => integralZeroAugmentation
        (integralSingularCohomologyCapProduct 2 0 b
          (integralSingularCohomologyCapProduct 2 2 a u))
      map_add' := by intros; simp
      map_smul' := by intros; simp [integer_smul_linearMap_apply] }
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp [integer_smul_linearMap_apply]

@[simp] theorem intersectionForm_apply (u : integralSingularHomology 4 M)
    (a b : IntegralH2 M) :
    intersectionForm u a b = integralZeroAugmentation
      (integralSingularCohomologyCapProduct 2 0 b
        (integralSingularCohomologyCapProduct 2 2 a u)) := rfl

/-- Reversing the fundamental class changes the sign of the actual pairing. -/
@[simp] theorem intersectionForm_neg (u : integralSingularHomology 4 M) :
    intersectionForm (-u) = -intersectionForm u := by
  ext a b
  simp [intersectionForm]

theorem isFundamentalClass4_neg (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) : IsFundamentalClass4 (-u) := by
  intro p
  simpa [Function.comp_def] using
    (Equiv.neg _).bijective.comp (hu p)

/-- Sign normalization preserves the desired geometric conclusion. -/
theorem signedStandard_orientation_independent (u : integralSingularHomology 4 M) :
    IsSignedStandard (intersectionForm (-u)) ↔ IsSignedStandard (intersectionForm u) := by
  simp

end
end IndexTheory.Donaldson
