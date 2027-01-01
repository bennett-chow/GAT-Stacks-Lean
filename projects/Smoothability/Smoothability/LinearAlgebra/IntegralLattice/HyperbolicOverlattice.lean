/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.IntegralLattice.HyperbolicDiscriminant
public import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Dual
import Mathlib.Tactic.FinCases

/-!
# Even unimodular overlattices of the scaled hyperbolic plane

The two coordinate Lagrangians give the only even unimodular overlattices of
`2H`. In the common rational ambient plane these enlarge one integral axis by
one half. Each enlarged lattice is explicitly isometric to `H`.
-/

public section

namespace TauCeti.IntegralLattice

/-- The two Lagrangians in the actual discriminant module of `2H` are the
images of the two coordinate axes under the half-coordinate isometry. -/
theorem isLagrangian_doubledHyperbolicDiscriminant_iff
    (H : AddSubgroup doubledHyperbolicPlane.DiscriminantGroup) :
    (doubledHyperbolicPlane.discriminantQuadraticModule
      isEven_doubledHyperbolicPlane).IsLagrangian H ↔
    H = ((⊤ : AddSubgroup (ZMod 2)).prod (⊥ : AddSubgroup (ZMod 2))).map
      doubledHyperbolicDiscriminantIsometry.toAddEquiv.toAddMonoidHom ∨
    H = ((⊥ : AddSubgroup (ZMod 2)).prod (⊤ : AddSubgroup (ZMod 2))).map
      doubledHyperbolicDiscriminantIsometry.toAddEquiv.toAddMonoidHom := by
  obtain ⟨K, rfl⟩ := doubledHyperbolicDiscriminantIsometry.toAddEquiv.mapAddSubgroup.surjective H
  erw [FiniteQuadraticModule.Isometry.isLagrangian_map_iff,
    FiniteQuadraticModule.isLagrangian_dyadicU_one_iff]
  have hi := AddSubgroup.map_injective
    (f := doubledHyperbolicDiscriminantIsometry.toAddEquiv.toAddMonoidHom)
    doubledHyperbolicDiscriminantIsometry.toAddEquiv.injective
  exact or_congr (hi.eq_iff.symm) (hi.eq_iff.symm)

/-- Coordinate membership in the image of a discriminant subgroup is exact. -/
theorem doubledHyperbolicClass_mem_map_iff (H : AddSubgroup (ZMod 2 × ZMod 2)) (a b : ℤ) :
    doubledHyperbolicClass a b ∈ H.map
      doubledHyperbolicDiscriminantIsometry.toAddEquiv.toAddMonoidHom ↔
      ((a : ZMod 2), (b : ZMod 2)) ∈ H := by
  rw [← doubledHyperbolicDiscriminantIsometry_intCast]
  exact AddSubgroup.mem_map_iff_mem doubledHyperbolicDiscriminantIsometry.injective

/-- Unimodularity of an even intermediate lattice is equivalent to choosing
one of the two isotropic coordinate axes in the actual discriminant quotient. -/
theorem even_unimodular_doubledHyperbolic_iff
    (M : doubledHyperbolicPlane.IntermediateCarrier) (hM : IntermediateCarrier.IsEven M) :
    hM.isIntegral.toIntegralLattice.IsUnimodular ↔
    doubledHyperbolicPlane.discriminantSubgroup M =
      ((⊤ : AddSubgroup (ZMod 2)).prod (⊥ : AddSubgroup (ZMod 2))).map
        doubledHyperbolicDiscriminantIsometry.toAddEquiv.toAddMonoidHom ∨
    doubledHyperbolicPlane.discriminantSubgroup M =
      ((⊥ : AddSubgroup (ZMod 2)).prod (⊤ : AddSubgroup (ZMod 2))).map
        doubledHyperbolicDiscriminantIsometry.toAddEquiv.toAddMonoidHom := by
  have hi := (IntermediateCarrier.isEven_iff_isIsotropic_discriminantSubgroup
    isEven_doubledHyperbolicPlane M).mp hM
  rw [← isLagrangian_doubledHyperbolicDiscriminant_iff]
  erw [FiniteQuadraticModule.isLagrangian_def]
  constructor
  · intro h
    exact ⟨hi, hM.isIntegral.isUnimodular_toIntegralLattice_iff_isLagrangian.mp h⟩
  · intro h
    exact hM.isIntegral.isUnimodular_toIntegralLattice_iff_isLagrangian.mpr h.2

/-- Divide one chosen coordinate of the rational hyperbolic plane by two. -/
def hyperbolicHalfCoordinate (i : Fin 2) : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun x j := if j = i then x j / 2 else x j
  invFun x j := if j = i then 2 * x j else x j
  left_inv x := by ext j; by_cases h : j = i <;> simp [h]; ring
  right_inv x := by ext j; by_cases h : j = i <;> simp [h]
  map_add' x y := by ext j; by_cases h : j = i <;> simp [h, add_div]
  map_smul' a x := by ext j; by_cases h : j = i <;> simp [h, mul_div_assoc]

@[simp]
theorem hyperbolicHalfCoordinate_apply (i : Fin 2) (x : Fin 2 → ℚ) (j : Fin 2) :
    hyperbolicHalfCoordinate i x j = if j = i then x j / 2 else x j := by rfl

@[simp]
theorem hyperbolicHalfCoordinate_symm_apply (i : Fin 2) (x : Fin 2 → ℚ) (j : Fin 2) :
    (hyperbolicHalfCoordinate i).symm x j = if j = i then 2 * x j else x j := by rfl

/-- The lattice obtained by adjoining half of one standard isotropic basis vector. -/
noncomputable def hyperbolicAxisOverlattice (i : Fin 2) : IntegralLattice (Fin 2 → ℚ) :=
  hyperbolicPlane.transport (hyperbolicHalfCoordinate i)

/-- Membership in an axis extension is integrality after doubling that coordinate. -/
theorem mem_hyperbolicAxisOverlattice_carrier_iff (i : Fin 2) (x : Fin 2 → ℚ) :
    x ∈ (hyperbolicAxisOverlattice i).carrier ↔
      ∀ j, ∃ n : ℤ, (n : ℚ) = if j = i then 2 * x j else x j := by
  rw [hyperbolicAxisOverlattice, transport_carrier, Submodule.mem_map_equiv,
    mem_hyperbolicPlane_carrier_iff]
  rfl

/-- The first axis extension admits half-integers in the first coordinate
and requires an integral second coordinate. -/
theorem doubledHyperbolicHalfVector_mem_axis_zero_iff (a b : ℤ) :
    (doubledHyperbolicHalfVector a b : Fin 2 → ℚ) ∈
      (hyperbolicAxisOverlattice 0).carrier ↔ (2 : ℤ) ∣ b := by
  rw [mem_hyperbolicAxisOverlattice_carrier_iff, Fin.forall_fin_two]
  simp only [coe_doubledHyperbolicHalfVector, Matrix.cons_val_zero, Matrix.cons_val_one,
    ite_true, one_ne_zero, ite_false]
  constructor
  · rintro ⟨_, n, hn⟩
    refine ⟨n, ?_⟩
    exact_mod_cast (show (b : ℚ) = 2 * (n : ℚ) by linarith)
  · rintro ⟨n, rfl⟩
    exact ⟨⟨a, by ring⟩, ⟨n, by push_cast; ring⟩⟩

/-- The second axis extension requires an integral first coordinate
and admits half-integers in the second coordinate. -/
theorem doubledHyperbolicHalfVector_mem_axis_one_iff (a b : ℤ) :
    (doubledHyperbolicHalfVector a b : Fin 2 → ℚ) ∈
      (hyperbolicAxisOverlattice 1).carrier ↔ (2 : ℤ) ∣ a := by
  rw [mem_hyperbolicAxisOverlattice_carrier_iff, Fin.forall_fin_two]
  simp only [coe_doubledHyperbolicHalfVector, Matrix.cons_val_zero, Matrix.cons_val_one,
    ite_true, Fin.zero_ne_one, ite_false]
  constructor
  · rintro ⟨⟨n, hn⟩, _⟩
    refine ⟨n, ?_⟩
    exact_mod_cast (show (a : ℚ) = 2 * (n : ℚ) by linarith)
  · rintro ⟨n, rfl⟩
    exact ⟨⟨n, by push_cast; ring⟩, ⟨b, by ring⟩⟩

/-- Each axis extension has exactly the ambient form of `2H`. -/
theorem hyperbolicAxisOverlattice_form (i : Fin 2) :
    (hyperbolicAxisOverlattice i).form = doubledHyperbolicPlane.form := by
  apply LinearMap.ext₂
  intro x y
  rw [hyperbolicAxisOverlattice, transport_form, LinearMap.BilinForm.comp_apply,
    smul_form, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  simp only [hyperbolicPlane_form_apply]
  fin_cases i <;> norm_num <;> ring

/-- Each axis extension is explicitly isometric to the unimodular hyperbolic plane. -/
noncomputable def hyperbolicAxisOverlatticeIsometry (i : Fin 2) :
    Isometry hyperbolicPlane (hyperbolicAxisOverlattice i) :=
  hyperbolicPlane.transportIsometry (hyperbolicHalfCoordinate i)

@[simp]
theorem hyperbolicAxisOverlatticeIsometry_apply (i : Fin 2) (x : Fin 2 → ℚ) :
    hyperbolicAxisOverlatticeIsometry i x = hyperbolicHalfCoordinate i x :=
  transportIsometry_apply _ _ _

/-- An axis extension contains the original lattice `2H`. -/
theorem doubledHyperbolic_carrier_le_axis (i : Fin 2) :
    doubledHyperbolicPlane.carrier ≤ (hyperbolicAxisOverlattice i).carrier := by
  intro x hx
  have hx' := (mem_hyperbolicPlane_carrier_iff x).mp hx
  rw [mem_hyperbolicAxisOverlattice_carrier_iff]
  intro j
  obtain ⟨n, hn⟩ := hx' j
  by_cases h : j = i
  · exact ⟨2 * n, by rw [ite_eq_left h, Int.cast_mul, hn]; norm_num⟩
  · exact ⟨n, by rw [ite_eq_right h]; exact hn⟩

/-- An axis extension lies in the actual dual of `2H`. -/
theorem hyperbolicAxis_carrier_le_doubledHyperbolic_dual (i : Fin 2) :
    (hyperbolicAxisOverlattice i).carrier ≤ doubledHyperbolicPlane.dualCarrier := by
  intro x hx
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  intro y hy
  rw [← hyperbolicAxisOverlattice_form i]
  exact (hyperbolicAxisOverlattice i).le_dual hx y
    (doubledHyperbolic_carrier_le_axis i hy)

/-- The axis extensions as actual intermediate carriers between `2H` and its dual. -/
noncomputable def hyperbolicAxisIntermediateCarrier (i : Fin 2) :
    doubledHyperbolicPlane.IntermediateCarrier :=
  ⟨(hyperbolicAxisOverlattice i).carrier, doubledHyperbolic_carrier_le_axis i,
    hyperbolicAxis_carrier_le_doubledHyperbolic_dual i⟩

/-- The first axis extension corresponds to the first isotropic coordinate line. -/
theorem discriminantSubgroup_hyperbolicAxis_zero :
    doubledHyperbolicPlane.discriminantSubgroup (hyperbolicAxisIntermediateCarrier 0) =
      ((⊤ : AddSubgroup (ZMod 2)).prod (⊥ : AddSubgroup (ZMod 2))).map
        doubledHyperbolicDiscriminantIsometry.toAddEquiv.toAddMonoidHom := by
  ext q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨a, b, rfl⟩ := exists_doubledHyperbolicHalfVector x
  rw [mk_mem_discriminantSubgroup_iff, ← doubledHyperbolicClass_eq_mk]
  erw [doubledHyperbolicClass_mem_map_iff]
  change (doubledHyperbolicHalfVector a b : Fin 2 → ℚ) ∈
    (hyperbolicAxisOverlattice 0).carrier ↔ _
  rw [doubledHyperbolicHalfVector_mem_axis_zero_iff]
  simp only [AddSubgroup.mem_prod, AddSubgroup.mem_top, AddSubgroup.mem_bot,
    true_and, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]

/-- The second axis extension corresponds to the second isotropic coordinate line. -/
theorem discriminantSubgroup_hyperbolicAxis_one :
    doubledHyperbolicPlane.discriminantSubgroup (hyperbolicAxisIntermediateCarrier 1) =
      ((⊥ : AddSubgroup (ZMod 2)).prod (⊤ : AddSubgroup (ZMod 2))).map
        doubledHyperbolicDiscriminantIsometry.toAddEquiv.toAddMonoidHom := by
  ext q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨a, b, rfl⟩ := exists_doubledHyperbolicHalfVector x
  rw [mk_mem_discriminantSubgroup_iff, ← doubledHyperbolicClass_eq_mk]
  erw [doubledHyperbolicClass_mem_map_iff]
  change (doubledHyperbolicHalfVector a b : Fin 2 → ℚ) ∈
    (hyperbolicAxisOverlattice 1).carrier ↔ _
  rw [doubledHyperbolicHalfVector_mem_axis_one_iff]
  simp only [AddSubgroup.mem_prod, AddSubgroup.mem_top, AddSubgroup.mem_bot,
    and_true, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]

/-- The only even unimodular intermediate carriers of `2H` are its two axis extensions. -/
theorem exists_axis_of_even_unimodular_doubledHyperbolic
    (M : doubledHyperbolicPlane.IntermediateCarrier) (hM : IntermediateCarrier.IsEven M)
    (hU : hM.isIntegral.toIntegralLattice.IsUnimodular) :
    ∃ i : Fin 2, M = hyperbolicAxisIntermediateCarrier i := by
  rcases (even_unimodular_doubledHyperbolic_iff M hM).mp hU with h | h
  · refine ⟨0, doubledHyperbolicPlane.intermediateCarrierOrderIsoDiscriminantSubgroup.injective ?_⟩
    simp only [intermediateCarrierOrderIsoDiscriminantSubgroup_apply]
    rw [discriminantSubgroup_hyperbolicAxis_zero]
    exact h
  · refine ⟨1, doubledHyperbolicPlane.intermediateCarrierOrderIsoDiscriminantSubgroup.injective ?_⟩
    simp only [intermediateCarrierOrderIsoDiscriminantSubgroup_apply]
    rw [discriminantSubgroup_hyperbolicAxis_one]
    exact h

/-- Every even unimodular overlattice of `2H` is isometric to `H`. -/
noncomputable def hyperbolicIsometryOfEvenUnimodularIntermediate
    (M : doubledHyperbolicPlane.IntermediateCarrier) (hM : IntermediateCarrier.IsEven M)
    (hU : hM.isIntegral.toIntegralLattice.IsUnimodular) :
    Isometry hyperbolicPlane hM.isIntegral.toIntegralLattice := by
  let i := Classical.choose (exists_axis_of_even_unimodular_doubledHyperbolic M hM hU)
  have hi : M = hyperbolicAxisIntermediateCarrier i :=
    Classical.choose_spec (exists_axis_of_even_unimodular_doubledHyperbolic M hM hU)
  have heq : hM.isIntegral.toIntegralLattice = hyperbolicAxisOverlattice i := by
    apply IntegralLattice.ext
    · rw [IntermediateCarrier.IsIntegral.toIntegralLattice_carrier, hi]
      rfl
    · rw [IntermediateCarrier.IsIntegral.toIntegralLattice_form, hyperbolicAxisOverlattice_form]
  exact (hyperbolicAxisOverlatticeIsometry i).trans (Isometry.ofEq heq.symm)

/-- Every actual even unimodular overlattice of `2H` is literally one of its two axis lattices. -/
theorem exists_axis_of_even_unimodular_overlattice
    (N : IntegralLattice (Fin 2 → ℚ)) (hform : N.form = doubledHyperbolicPlane.form)
    (hle : doubledHyperbolicPlane.carrier ≤ N.carrier)
    (hE : N.IsEven) (hU : N.IsUnimodular) :
    ∃ i : Fin 2, N = hyperbolicAxisOverlattice i := by
  have hdual : N.carrier ≤ doubledHyperbolicPlane.dualCarrier := by
    intro x hx
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    rw [← hform]
    exact N.le_dual hx y (hle hy)
  let M : doubledHyperbolicPlane.IntermediateCarrier := ⟨N.carrier, hle, hdual⟩
  have hM : IntermediateCarrier.IsEven M := by
    rw [IntermediateCarrier.isEven_def]
    intro x hx
    obtain ⟨n, hn⟩ := (N.isEven_iff_forall_norm.mp hE) ⟨x, hx⟩
    exact ⟨n, by simpa only [norm_apply, hform] using hn⟩
  have heq : hM.isIntegral.toIntegralLattice = N := by
    apply IntegralLattice.ext
    · rw [IntermediateCarrier.IsIntegral.toIntegralLattice_carrier]
    · rw [IntermediateCarrier.IsIntegral.toIntegralLattice_form, hform]
  have hMU : hM.isIntegral.toIntegralLattice.IsUnimodular := heq.symm ▸ hU
  obtain ⟨i, hi⟩ := exists_axis_of_even_unimodular_doubledHyperbolic M hM hMU
  refine ⟨i, ?_⟩
  apply IntegralLattice.ext
  · change M.val = _
    rw [hi]
    rfl
  · rw [hform, hyperbolicAxisOverlattice_form]

/-- Every actual even unimodular lattice containing `2H` with its ambient form
is isometric to `H`. The hypotheses concern carriers and pairings, not invariants. -/
noncomputable def hyperbolicIsometryOfEvenUnimodularOverlattice
    (N : IntegralLattice (Fin 2 → ℚ)) (hform : N.form = doubledHyperbolicPlane.form)
    (hle : doubledHyperbolicPlane.carrier ≤ N.carrier)
    (hE : N.IsEven) (hU : N.IsUnimodular) : Isometry hyperbolicPlane N := by
  let i := Classical.choose (exists_axis_of_even_unimodular_overlattice N hform hle hE hU)
  have hi : N = hyperbolicAxisOverlattice i :=
    Classical.choose_spec (exists_axis_of_even_unimodular_overlattice N hform hle hE hU)
  exact (hyperbolicAxisOverlatticeIsometry i).trans (Isometry.ofEq hi.symm)

/-- The two even extensions are distinct as sublattices of the same rational plane. -/
theorem hyperbolicAxisOverlattice_zero_ne_one :
    hyperbolicAxisOverlattice 0 ≠ hyperbolicAxisOverlattice 1 := by
  intro h
  have hx := (doubledHyperbolicHalfVector_mem_axis_zero_iff 1 0).mpr (dvd_zero 2)
  rw [h] at hx
  have := (doubledHyperbolicHalfVector_mem_axis_one_iff 1 0).mp hx
  norm_num at this

/-- Each axis extension is even. -/
theorem isEven_hyperbolicAxisOverlattice (i : Fin 2) :
    (hyperbolicAxisOverlattice i).IsEven :=
  (hyperbolicAxisOverlatticeIsometry i).isEven_iff.mp isEven_hyperbolicPlane

/-- Each axis extension is unimodular. -/
theorem isUnimodular_hyperbolicAxisOverlattice (i : Fin 2) :
    (hyperbolicAxisOverlattice i).IsUnimodular :=
  (hyperbolicAxisOverlatticeIsometry i).isUnimodular_iff.mp isUnimodular_hyperbolicPlane

end TauCeti.IntegralLattice
