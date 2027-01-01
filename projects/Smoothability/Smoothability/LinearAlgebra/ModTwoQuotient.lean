/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.ModN

/-! # A mod-two coefficient map identifies the quotient by twice the original group -/

public section
noncomputable section

namespace Smoothability

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Module (ZMod 2) V]

/-- Any additive map into a mod-two module factors through the original quotient by two. -/
@[expose] def modTwoQuotientMap (r : G →+ V) : ModN G 2 →ₗ[ZMod 2] V :=
  (ModN.liftEquiv' (G := G) (H := V) (n := 2)).symm ⟨r, fun a => by
    rw [← Nat.cast_smul_eq_nsmul (ZMod 2)]
    simp only [ZMod.natCast_self, zero_smul]⟩

/-- The factorization retains the original coefficient map. -/
theorem modTwoQuotientMap_mkQ (r : G →+ V) (a : G) :
    modTwoQuotientMap r (ModN.mkQ 2 a) = r a := rfl

/-- Surjectivity and the exact kernel identify the entire quotient, not a selected subspace. -/
theorem modTwoQuotientMap_bijective (r : G →+ V) (hs : Function.Surjective r)
    (hk : ∀ a : G, r a = 0 ↔ ∃ b : G, a = (2 : ℤ) • b) :
    Function.Bijective (modTwoQuotientMap r) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨a, rfl⟩ := (LinearMap.range (LinearMap.lsmul ℤ G 2)).mkQ_surjective q
    obtain ⟨b, hb⟩ := (hk a).mp hq
    change Submodule.Quotient.mk a = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨b, hb.symm⟩
  · intro v
    obtain ⟨a, rfl⟩ := hs v
    exact ⟨ModN.mkQ 2 a, modTwoQuotientMap_mkQ r a⟩

/-- A surjective coefficient map with exact kernel twice the group gives its actual quotient. -/
@[expose] def modTwoQuotientEquiv (r : G →+ V) (hs : Function.Surjective r)
    (hk : ∀ a : G, r a = 0 ↔ ∃ b : G, a = (2 : ℤ) • b) :
    ModN G 2 ≃ₗ[ZMod 2] V :=
  LinearEquiv.ofBijective (modTwoQuotientMap r) (modTwoQuotientMap_bijective r hs hk)

/-- The quotient equivalence sends the class of an original element to its coefficient image. -/
theorem modTwoQuotientEquiv_mkQ (r : G →+ V) (hs : Function.Surjective r)
    (hk : ∀ a : G, r a = 0 ↔ ∃ b : G, a = (2 : ℤ) • b) (a : G) :
    modTwoQuotientEquiv r hs hk (ModN.mkQ 2 a) = r a := rfl

/-- Every genuine integral basis reduces to a basis of the entire mod-two target. -/
@[expose] def modTwoReductionBasis [hG : Module ℤ G] {ι : Type*} (b : Module.Basis ι ℤ G)
    (r : G →+ V) (hs : Function.Surjective r)
    (hk : ∀ a : G, r a = 0 ↔ ∃ c : G, a = (2 : ℤ) • c) :
    Module.Basis ι (ZMod 2) V := by
  cases (AddCommGroup.uniqueIntModule (M := G)).uniq hG
  exact (ModN.basis b).map (modTwoQuotientEquiv r hs hk)

/-- The reduced basis vectors are the images of the original basis vectors. -/
theorem modTwoReductionBasis_apply [hG : Module ℤ G] {ι : Type*} (b : Module.Basis ι ℤ G)
    (r : G →+ V) (hs : Function.Surjective r)
    (hk : ∀ a : G, r a = 0 ↔ ∃ c : G, a = (2 : ℤ) • c) (i : ι) :
    modTwoReductionBasis b r hs hk i = r (b i) := by
  cases (AddCommGroup.uniqueIntModule (M := G)).uniq hG
  rw [modTwoReductionBasis, Module.Basis.map_apply, ModN.basis_apply_eq_mkQ]
  rfl

/-- Finiteness descends from any given integral module structure to the canonical quotient. -/
theorem modTwoQuotient_finite [hG : Module ℤ G] [Module.Finite ℤ G] :
    Module.Finite (ZMod 2) (ModN G 2) := by
  cases (AddCommGroup.uniqueIntModule (M := G)).uniq hG
  infer_instance

/-- The quotient cardinality uses the rank of the given original integral module. -/
theorem modTwoQuotient_natCard [hG : Module ℤ G] [Module.Finite ℤ G] [Module.Free ℤ G] :
    Nat.card (ModN G 2) = 2 ^ Module.finrank ℤ G := by
  cases (AddCommGroup.uniqueIntModule (M := G)).uniq hG
  exact ModN.natCard_eq G 2

end Smoothability
