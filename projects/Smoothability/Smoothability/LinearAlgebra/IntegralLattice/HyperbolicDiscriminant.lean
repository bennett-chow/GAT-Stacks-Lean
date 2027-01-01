/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.FiniteQuadraticModule.HyperbolicTwo
public import TauCeti.LinearAlgebra.IntegralLattice.Examples
public import TauCeti.LinearAlgebra.IntegralLattice.Dual.Scaling
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Quadratic
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular
import Mathlib.Tactic.FinCases

/-!
# The discriminant quadratic module of the scaled hyperbolic plane

The lattice `2H` has the same integral carrier as `H` and twice its form.
Its dual consists of half-integral coordinate vectors. The half-basis classes
identify its actual discriminant quadratic module with the dyadic hyperbolic
module on `(ℤ/2)²`.
-/

public section

namespace TauCeti.IntegralLattice

/-- The hyperbolic plane with its form multiplied by two. -/
noncomputable abbrev doubledHyperbolicPlane : IntegralLattice (Fin 2 → ℚ) :=
  (2 : ℤ) • hyperbolicPlane

instance : hyperbolicPlane.IsNondegenerate :=
  ⟨hyperbolicPlane.determinant_ne_zero_iff.mp (by simp)⟩

instance : doubledHyperbolicPlane.IsNondegenerate :=
  ⟨(nondegenerate_smul_iff (by norm_num : (2 : ℤ) ≠ 0) hyperbolicPlane).mpr
    hyperbolicPlane.form_nondegenerate⟩

/-- The standard hyperbolic lattice is self-dual. -/
theorem isUnimodular_hyperbolicPlane : hyperbolicPlane.IsUnimodular :=
  hyperbolicPlane.isUnimodular_iff_discriminant_eq_one.mpr hyperbolicPlane_discriminant

/-- The dual of `2H` consists precisely of half-integral coordinate vectors. -/
theorem mem_doubledHyperbolicPlane_dualCarrier_iff (x : Fin 2 → ℚ) :
    x ∈ doubledHyperbolicPlane.dualCarrier ↔ ∀ i, ∃ n : ℤ, (n : ℚ) = 2 * x i := by
  rw [mem_dualCarrier_smul_iff,
    ← hyperbolicPlane.isUnimodular_def.mp isUnimodular_hyperbolicPlane,
    mem_hyperbolicPlane_carrier_iff]
  rfl

/-- The scaled hyperbolic lattice is even. -/
theorem isEven_doubledHyperbolicPlane : doubledHyperbolicPlane.IsEven := by
  rw [isEven_iff_forall_norm]
  intro x
  refine ⟨hyperbolicPlane.integralForm x x, ?_⟩
  rw [norm_apply, smul_form, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul, integralForm_cast]
  norm_num

/-- Its discriminant group has four elements. -/
theorem natCard_discriminantGroup_doubledHyperbolicPlane :
    Nat.card doubledHyperbolicPlane.DiscriminantGroup = 4 := by
  rw [natCard_discriminantGroup, discriminant_smul]
  simp [finrank_carrier]

/-- An integral pair specifies the corresponding half-integral dual vector. -/
def doubledHyperbolicHalfVector (a b : ℤ) : doubledHyperbolicPlane.dualCarrier :=
  ⟨![(a : ℚ) / 2, (b : ℚ) / 2],
    (mem_doubledHyperbolicPlane_dualCarrier_iff _).mpr fun i ↦ by
      fin_cases i
      · exact ⟨a, by simp; ring⟩
      · exact ⟨b, by simp; ring⟩⟩

@[simp]
theorem coe_doubledHyperbolicHalfVector (a b : ℤ) :
    (doubledHyperbolicHalfVector a b : Fin 2 → ℚ) = ![(a : ℚ) / 2, (b : ℚ) / 2] := by rfl

/-- Every dual vector has half-integral coordinates. -/
theorem exists_doubledHyperbolicHalfVector (x : doubledHyperbolicPlane.dualCarrier) :
    ∃ a b : ℤ, doubledHyperbolicHalfVector a b = x := by
  have hx := (mem_doubledHyperbolicPlane_dualCarrier_iff x).mp x.property
  obtain ⟨a, ha⟩ := hx 0
  obtain ⟨b, hb⟩ := hx 1
  refine ⟨a, b, Subtype.ext ?_⟩
  ext i
  fin_cases i
  · change (a : ℚ) / 2 = (x : Fin 2 → ℚ) 0
    linarith
  · change (b : ℚ) / 2 = (x : Fin 2 → ℚ) 1
    linarith

/-- The half-integral coordinate class in the actual discriminant quotient. -/
noncomputable def doubledHyperbolicClass (a b : ℤ) : doubledHyperbolicPlane.DiscriminantGroup :=
  Submodule.Quotient.mk (doubledHyperbolicHalfVector a b)

/-- The coordinate class is represented by the corresponding dual vector. -/
theorem doubledHyperbolicClass_eq_mk (a b : ℤ) :
    doubledHyperbolicClass a b = Submodule.Quotient.mk (doubledHyperbolicHalfVector a b) := by
  rfl

@[simp]
theorem doubledHyperbolicClass_add (a b c d : ℤ) :
    doubledHyperbolicClass (a + c) (b + d) =
      doubledHyperbolicClass a b + doubledHyperbolicClass c d := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
  rw [← Submodule.Quotient.mk_add]
  congr 1
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [doubledHyperbolicHalfVector, add_div]

/-- An integral translate of either half-coordinate does not change its class. -/
theorem doubledHyperbolicClass_even (a b : ℤ) : doubledHyperbolicClass (2 * a) (2 * b) = 0 := by
  rw [doubledHyperbolicClass, discriminantGroup_mk_eq_zero_iff,
    smul_carrier, mem_hyperbolicPlane_carrier_iff]
  intro i
  fin_cases i
  · exact ⟨a, by simp⟩
  · exact ⟨b, by simp⟩

/-- The half-coordinate class vanishes precisely when both coordinates are even. -/
theorem doubledHyperbolicClass_eq_zero_iff (a b : ℤ) :
    doubledHyperbolicClass a b = 0 ↔ (2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b := by
  constructor
  · intro h
    rw [doubledHyperbolicClass, discriminantGroup_mk_eq_zero_iff,
      smul_carrier, mem_hyperbolicPlane_carrier_iff] at h
    obtain ⟨m, hm⟩ := h 0
    obtain ⟨n, hn⟩ := h 1
    simp only [coe_doubledHyperbolicHalfVector, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hm hn
    constructor
    · refine ⟨m, ?_⟩
      exact_mod_cast (show (a : ℚ) = 2 * (m : ℚ) by linarith)
    · refine ⟨n, ?_⟩
      exact_mod_cast (show (b : ℚ) = 2 * (n : ℚ) by linarith)
  · rintro ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩
    exact doubledHyperbolicClass_even m n

private noncomputable def halfClassHom : (ℤ × ℤ) →+ doubledHyperbolicPlane.DiscriminantGroup where
  toFun x := doubledHyperbolicClass x.1 x.2
  map_zero' := by simpa using doubledHyperbolicClass_even 0 0
  map_add' x y := doubledHyperbolicClass_add x.1 x.2 y.1 y.2

private def reducePair : (ℤ × ℤ) →+ ZMod 2 × ZMod 2 :=
  (Int.castAddHom (ZMod 2)).prodMap (Int.castAddHom (ZMod 2))

private theorem reducePair_surjective : Function.Surjective reducePair := by
  rintro ⟨x, y⟩
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
  exact ⟨(a, b), rfl⟩

private theorem reducePair_ker_le : reducePair.ker ≤ halfClassHom.ker := by
  rintro ⟨a, b⟩ h
  change ((a : ZMod 2), (b : ZMod 2)) = 0 at h
  change doubledHyperbolicClass a b = 0
  rw [doubledHyperbolicClass_eq_zero_iff]
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp (congrArg Prod.fst h),
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp (congrArg Prod.snd h)⟩

/-- The half-coordinate map from `(ℤ/2)²` into the discriminant quotient. -/
noncomputable def doubledHyperbolicDiscriminantHom :
    (ZMod 2 × ZMod 2) →+ doubledHyperbolicPlane.DiscriminantGroup :=
  reducePair.liftOfSurjective reducePair_surjective ⟨halfClassHom, reducePair_ker_le⟩

@[simp]
theorem doubledHyperbolicDiscriminantHom_intCast (a b : ℤ) :
    doubledHyperbolicDiscriminantHom ((a : ZMod 2), (b : ZMod 2)) =
      doubledHyperbolicClass a b := by
  change (reducePair.liftOfSurjective reducePair_surjective
    ⟨halfClassHom, reducePair_ker_le⟩) (reducePair (a, b)) = _
  exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

/-- The half-coordinate map is an additive equivalence onto the actual discriminant group. -/
noncomputable def doubledHyperbolicDiscriminantEquiv :
    (ZMod 2 × ZMod 2) ≃+ doubledHyperbolicPlane.DiscriminantGroup :=
  AddEquiv.ofBijective doubledHyperbolicDiscriminantHom <| by
    apply (Nat.bijective_iff_injective_and_card _).mpr
    constructor
    · apply (AddMonoidHom.ker_eq_bot_iff _).mp
      apply le_antisymm _ bot_le
      rintro ⟨x, y⟩ h
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
      obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
      have hab := (doubledHyperbolicClass_eq_zero_iff a b).mp
        ((doubledHyperbolicDiscriminantHom_intCast a b).symm.trans h)
      exact Prod.ext ((ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mpr hab.1)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mpr hab.2)
    · rw [natCard_discriminantGroup_doubledHyperbolicPlane]
      norm_num

@[simp]
theorem doubledHyperbolicDiscriminantEquiv_intCast (a b : ℤ) :
    doubledHyperbolicDiscriminantEquiv ((a : ZMod 2), (b : ZMod 2)) =
      doubledHyperbolicClass a b :=
  doubledHyperbolicDiscriminantHom_intCast a b

/-- The half-norm is the product of the two integral coordinates divided by two, modulo one. -/
theorem doubledHyperbolicClass_quadratic (a b : ℤ) :
    doubledHyperbolicPlane.discriminantQuadraticMap isEven_doubledHyperbolicPlane
      (doubledHyperbolicClass a b) =
        (((a : ℚ) * (b : ℚ) / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  rw [doubledHyperbolicClass, discriminantQuadraticMap_mk, smul_form,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, hyperbolicPlane_form_apply]
  congr 1
  simp only [coe_doubledHyperbolicHalfVector, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  ring

/-- The discriminant quadratic module of the actual lattice `2H` is the dyadic
hyperbolic module on `(ℤ/2)²`, with its half-norm convention preserved. -/
noncomputable def doubledHyperbolicDiscriminantIsometry :
    FiniteQuadraticModule.Isometry (FiniteQuadraticModule.dyadicU 1)
      (doubledHyperbolicPlane.discriminantQuadraticModule isEven_doubledHyperbolicPlane) where
  toLinearEquiv := doubledHyperbolicDiscriminantEquiv.toIntLinearEquiv
  map_app' x := by
    obtain ⟨x, y⟩ := x
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
    change doubledHyperbolicPlane.discriminantQuadraticMap isEven_doubledHyperbolicPlane
      (doubledHyperbolicDiscriminantEquiv ((a : ZMod 2), (b : ZMod 2))) = _
    rw [doubledHyperbolicDiscriminantEquiv_intCast, doubledHyperbolicClass_quadratic]
    erw [FiniteQuadraticModule.dyadicU_quadratic]
    have h := (ZMod.toRatAddCircle_intCast (2 ^ 1) (a * b)).symm
    have htwo : (((2 : ℕ) ^ 1 : ℕ) : ℚ) = 2 := by norm_num
    rw [htwo] at h
    simpa only [Int.cast_mul] using h

@[simp]
theorem doubledHyperbolicDiscriminantIsometry_intCast (a b : ℤ) :
    doubledHyperbolicDiscriminantIsometry ((a : ZMod 2), (b : ZMod 2)) =
      doubledHyperbolicClass a b :=
  doubledHyperbolicDiscriminantEquiv_intCast a b

end TauCeti.IntegralLattice
