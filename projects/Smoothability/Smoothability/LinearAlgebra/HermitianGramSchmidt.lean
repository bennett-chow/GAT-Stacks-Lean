/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic

/-! # Explicit Hermitian Gram–Schmidt in complex dimension two

These constructions use the original complex module and its Hermitian form. No norm or topology
is installed. The displayed formulas allow regularity to be proved for varying bundle fibres.
-/

public section
noncomputable section

namespace Smoothability
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
/-- Normalize a vector by the positive square root of its Hermitian square. -/
@[expose] def hermitianNormalize (h : InnerProductSpace.Core ℂ V) (v : V) : V :=
  ((Real.sqrt (h.inner v v).re)⁻¹ : ℂ) • v

/-- A nonzero vector has strictly positive real Hermitian square. -/
theorem hermitianCore_self_pos (h : InnerProductSpace.Core ℂ V) (v : V) (hv : v ≠ 0) :
    0 < (h.inner v v).re := by
  let := h
  have hn := h.re_inner_nonneg v
  have hz : (h.inner v v).re ≠ 0 := by
    intro he
    apply hv
    apply h.definite
    apply Complex.ext
    · exact he
    · exact InnerProductSpace.Core.inner_self_im (𝕜 := ℂ) v
  exact lt_of_le_of_ne hn (Ne.symm hz)

/-- Normalization gives Hermitian square one for every nonzero vector. -/
theorem hermitianNormalize_self (h : InnerProductSpace.Core ℂ V) (v : V) (hv : v ≠ 0) :
    h.inner (hermitianNormalize h v) (hermitianNormalize h v) = 1 := by
  let := h
  have hp := hermitianCore_self_pos h v hv
  have hs : Real.sqrt (h.inner v v).re ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hp)
  have he : h.inner v v = ((h.inner v v).re : ℂ) :=
    (InnerProductSpace.Core.inner_self_ofReal_re v).symm
  unfold hermitianNormalize
  rw [h.smul_left, InnerProductSpace.Core.inner_smul_right, he]
  simp only [map_inv₀, Complex.conj_ofReal]
  norm_cast
  field_simp
  exact (Real.sq_sqrt hp.le).symm

/-- Normalization preserves nonvanishing. -/
theorem hermitianNormalize_ne_zero (h : InnerProductSpace.Core ℂ V) (v : V) (hv : v ≠ 0) :
    hermitianNormalize h v ≠ 0 := by
  unfold hermitianNormalize
  exact smul_ne_zero (by exact_mod_cast inv_ne_zero (ne_of_gt (Real.sqrt_pos.2
    (hermitianCore_self_pos h v hv)))) hv

/-- Subtract the Hermitian projection onto a vector of square one. -/
@[expose] def hermitianOrthogonalRemainder (h : InnerProductSpace.Core ℂ V) (u v : V) : V :=
  v - h.inner u v • u

/-- The remainder is orthogonal to the given unit vector. -/
theorem hermitianOrthogonalRemainder_orthogonal (h : InnerProductSpace.Core ℂ V)
    (u v : V) (hu : h.inner u u = 1) :
    h.inner u (hermitianOrthogonalRemainder h u v) = 0 := by
  let := h
  unfold hermitianOrthogonalRemainder
  rw [InnerProductSpace.Core.inner_sub_right, InnerProductSpace.Core.inner_smul_right, hu]
  ring

/-- The first normalized vector of an ordered complex two-dimensional basis. -/
@[expose] def hermitianGramSchmidtFirst (h : InnerProductSpace.Core ℂ V)
    (b : Module.Basis (Fin 2) ℂ V) : V := hermitianNormalize h (b 0)

/-- The second vector after subtracting its projection onto the first unit vector. -/
@[expose] def hermitianGramSchmidtRemainder (h : InnerProductSpace.Core ℂ V)
    (b : Module.Basis (Fin 2) ℂ V) : V :=
  hermitianOrthogonalRemainder h (hermitianGramSchmidtFirst h b) (b 1)

/-- The second remainder is nonzero because the original two vectors form a basis. -/
theorem hermitianGramSchmidtRemainder_ne_zero (h : InnerProductSpace.Core ℂ V)
    (b : Module.Basis (Fin 2) ℂ V) : hermitianGramSchmidtRemainder h b ≠ 0 := by
  intro hz
  have hh := congrArg (fun v => b.repr v 1) hz
  simp [hermitianGramSchmidtRemainder, hermitianOrthogonalRemainder,
    hermitianGramSchmidtFirst, hermitianNormalize] at hh

/-- The second normalized vector in Hermitian Gram–Schmidt. -/
@[expose] def hermitianGramSchmidtSecond (h : InnerProductSpace.Core ℂ V)
    (b : Module.Basis (Fin 2) ℂ V) : V :=
  hermitianNormalize h (hermitianGramSchmidtRemainder h b)

/-- The two explicit Gram–Schmidt vectors have square one and are orthogonal. -/
theorem hermitianGramSchmidt_orthonormal (h : InnerProductSpace.Core ℂ V)
    (b : Module.Basis (Fin 2) ℂ V) :
    h.inner (hermitianGramSchmidtFirst h b) (hermitianGramSchmidtFirst h b) = 1 ∧
    h.inner (hermitianGramSchmidtSecond h b) (hermitianGramSchmidtSecond h b) = 1 ∧
    h.inner (hermitianGramSchmidtFirst h b) (hermitianGramSchmidtSecond h b) = 0 := by
  let := h
  have hu := hermitianNormalize_self h (b 0) (b.ne_zero 0)
  refine ⟨hu, hermitianNormalize_self h _ (hermitianGramSchmidtRemainder_ne_zero h b), ?_⟩
  unfold hermitianGramSchmidtSecond hermitianNormalize
  rw [InnerProductSpace.Core.inner_smul_right]
  change _ * h.inner _ (hermitianOrthogonalRemainder h _ _) = 0
  rw [hermitianOrthogonalRemainder_orthogonal h (hermitianGramSchmidtFirst h b) (b 1) hu, mul_zero]


/-- Two Hermitian orthonormal vectors are complex linearly independent. -/
theorem hermitianOrthonormalPair_linearIndependent (h : InnerProductSpace.Core ℂ V)
    (u v : V) (hu : h.inner u u = 1) (hv : h.inner v v = 1)
    (huv : h.inner u v = 0) : LinearIndependent ℂ ![u, v] := by
  let := h
  apply linearIndependent_fin2.mpr
  constructor
  · change v ≠ 0
    intro hz
    rw [hz, InnerProductSpace.Core.inner_zero_left] at hv
    exact zero_ne_one hv
  · intro a ha
    change a • v = u at ha
    have hh := congrArg (h.inner u) ha
    rw [InnerProductSpace.Core.inner_smul_right, huv, hu, mul_zero] at hh
    exact zero_ne_one hh


/-- The orthonormal basis given by the explicit two-dimensional Gram–Schmidt formulas. -/
@[expose] def hermitianGramSchmidtBasis (h : InnerProductSpace.Core ℂ V)
    (b : Module.Basis (Fin 2) ℂ V) : Module.Basis (Fin 2) ℂ V :=
  basisOfLinearIndependentOfCardEqFinrank
    (hermitianOrthonormalPair_linearIndependent h _ _
      (hermitianGramSchmidt_orthonormal h b).1
      (hermitianGramSchmidt_orthonormal h b).2.1
      (hermitianGramSchmidt_orthonormal h b).2.2)
    (Module.finrank_eq_card_basis b).symm

/-- The constructed basis consists of precisely the two displayed normalized vectors. -/
theorem hermitianGramSchmidtBasis_apply (h : InnerProductSpace.Core ℂ V)
    (b : Module.Basis (Fin 2) ℂ V) (i : Fin 2) :
    hermitianGramSchmidtBasis h b i =
      ![hermitianGramSchmidtFirst h b, hermitianGramSchmidtSecond h b] i := by
  rw [hermitianGramSchmidtBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- The Gram matrix of the constructed basis is the identity. -/
theorem hermitianGramSchmidtBasis_inner (h : InnerProductSpace.Core ℂ V)
    (b : Module.Basis (Fin 2) ℂ V) (i j : Fin 2) :
    h.inner (hermitianGramSchmidtBasis h b i) (hermitianGramSchmidtBasis h b j) =
      if i = j then 1 else 0 := by
  let := h
  obtain ⟨h1, h2, h12⟩ := hermitianGramSchmidt_orthonormal h b
  have h21 : h.inner (hermitianGramSchmidtSecond h b) (hermitianGramSchmidtFirst h b) = 0 := by
    rw [← InnerProductSpace.Core.inner_conj_symm, h12, map_zero]
  fin_cases i <;> fin_cases j <;> simp_all [hermitianGramSchmidtBasis_apply]
end Smoothability
