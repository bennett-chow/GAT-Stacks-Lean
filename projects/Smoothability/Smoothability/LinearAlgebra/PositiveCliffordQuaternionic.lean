/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Smoothability.LinearAlgebra.QuaternionicParity
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # A quaternionic representation of the original positive Clifford algebra

The displayed symbol is `i` times the negative-metric four-dimensional matrices,
written directly on the actual coordinate carrier of `realCliffordForm 4 0`.
The universal property constructs its algebra representation. A conjugate-linear
map squares to minus the identity and anticommutes with generating vectors;
even induction proves commutation with the actual even algebra and Spin group.
Chirality is retained in the coordinate order `(0,3)` and `(1,2)`.

These are algebraic statements on original carriers. No positive/negative
quadratic isometry, full-algebra star compatibility, smoothness, or bundle
construction is assumed or asserted.

Matrix convention: `IndexTheory/Index/SpinRepresentation4.lean`, declarations
`clifford` and `symbolComplex_sq`, in the separate IndexTheory checkout.
Only the explicit formulas are reused; every identity here is proved using
this project's pinned dependencies and ordinary resource limits.
-/

public section
noncomputable section

open scoped Matrix ComplexConjugate

namespace Smoothability.PositiveCliffordQuaternionic

local notation "Vector" => Fin 4 → ℝ
local notation "Spinor" => Fin 4 → ℂ
local notation "SpinMatrix" => Matrix (Fin 4) (Fin 4) ℂ

local notation "Q" => TauCeti.realCliffordForm 4 0

/-- The positive Clifford symbol on the original real coordinate space. -/
@[expose] def symbol : Vector →ₗ[ℝ] SpinMatrix where
  toFun v :=
    !![0, -(v 2 : ℂ) + Complex.I * (v 3 : ℂ), -(v 0 : ℂ) + Complex.I * (v 1 : ℂ), 0;
      -(v 2 : ℂ) - Complex.I * (v 3 : ℂ), 0, 0, -(v 0 : ℂ) + Complex.I * (v 1 : ℂ);
      -(v 0 : ℂ) - Complex.I * (v 1 : ℂ), 0, 0, (v 2 : ℂ) - Complex.I * (v 3 : ℂ);
      0, -(v 0 : ℂ) - Complex.I * (v 1 : ℂ), (v 2 : ℂ) + Complex.I * (v 3 : ℂ), 0]
  map_add' v w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' r v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Complex.real_smul, smul_eq_mul] <;> ring

/-- The square is the original positive sum-of-squares form, not a Pi-space norm square. -/
theorem symbol_sq (v : Vector) :
    symbol v * symbol v = algebraMap ℝ SpinMatrix (Q v) := by
  have hQ : Q v = ∑ i : Fin 4, v i * v i := by
    rw [TauCeti.realCliffordForm_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [TauCeti.realCliffordWeight_of_lt i.isLt, one_mul]
  rw [hQ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symbol, Matrix.mul_apply, Fin.sum_univ_succ,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The direct representation of the exact positive Clifford algebra used by tangent Spin data. -/
@[expose] def representation : CliffordAlgebra Q →ₐ[ℝ] SpinMatrix :=
  CliffordAlgebra.lift Q ⟨symbol, symbol_sq⟩

/-- The universal lift retains the actual original generating symbol. -/
@[simp] theorem representation_ι (v : Vector) :
    representation (CliffordAlgebra.ι Q v) = symbol v :=
  CliffordAlgebra.lift_ι_apply _ _ _

/-- The actual conjugate-linear quaternionic map on the two chiral coordinate pairs. -/
@[expose] def quaternionic : Spinor →ₛₗ[starRingEnd ℂ] Spinor where
  toFun ψ := ![-conj (ψ 3), -conj (ψ 2), conj (ψ 1), conj (ψ 0)]
  map_add' ψ φ := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' a ψ := by
    ext i
    fin_cases i <;> simp [mul_neg]

/-- Scalar multiplication is conjugated, so this is not a complex-linear involution. -/
theorem quaternionic_smul (a : ℂ) (ψ : Spinor) :
    quaternionic (a • ψ) = conj a • quaternionic ψ :=
  quaternionic.map_smulₛₗ a ψ

/-- The same map is linear over the original real scalar field. -/
theorem quaternionic_real_smul (r : ℝ) (ψ : Spinor) :
    quaternionic (r • ψ) = r • quaternionic ψ := by
  ext i
  fin_cases i <;> simp [quaternionic, Complex.real_smul]

/-- The quaternionic square is minus the identity on every original spinor. -/
theorem quaternionic_sq (ψ : Spinor) : quaternionic (quaternionic ψ) = -ψ := by
  ext i
  fin_cases i <;> simp [quaternionic]

/-- Positive generating vectors anticommute with the original quaternionic map. -/
theorem quaternionic_symbol (v : Vector) (ψ : Spinor) :
    quaternionic (symbol v *ᵥ ψ) = -(symbol v *ᵥ quaternionic ψ) := by
  ext i
  fin_cases i <;>
    simp [quaternionic, symbol, dotProduct, Fin.sum_univ_succ] <;> ring

/-- Two sign reversals cancel on every pair of original positive Clifford vectors. -/
theorem quaternionic_symbol_pair (v w : Vector) (ψ : Spinor) :
    quaternionic ((symbol v * symbol w) *ᵥ ψ) =
      (symbol v * symbol w) *ᵥ quaternionic ψ := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    quaternionic_symbol, quaternionic_symbol, Matrix.mulVec_neg, neg_neg]

/-- Commutation is derived on the entire actual even algebra, not merely its generators. -/
theorem quaternionic_representation_even (a : CliffordAlgebra Q)
    (ha : a ∈ CliffordAlgebra.even Q) :
    ∀ ψ : Spinor, quaternionic (representation a *ᵥ ψ) =
      representation a *ᵥ quaternionic ψ := by
  change a ∈ CliffordAlgebra.evenOdd Q 0 at ha
  induction a, ha using CliffordAlgebra.even_induction with
  | algebraMap r =>
      intro ψ
      rw [representation.commutes]
      simpa only [Algebra.algebraMap_eq_smul_one,
        Matrix.smul_mulVec, Matrix.one_mulVec] using quaternionic_real_smul r ψ
  | add a b _ _ ha hb =>
      intro ψ
      simp only [map_add, Matrix.add_mulVec, ha, hb]
  | ι_mul_ι_mul v w a _ ih =>
      intro ψ
      simp only [map_mul, representation_ι, ← Matrix.mulVec_mulVec]
      rw [quaternionic_symbol, quaternionic_symbol, ih, Matrix.mulVec_neg, neg_neg]

/-- Restriction to the original positive Spin group is an actual monoid representation. -/
@[expose] def spinRepresentation : spinGroup Q →* SpinMatrix :=
  representation.toMonoidHom.comp (spinGroup Q).subtype

/-- Every original positive Spin element commutes with the quaternionic map. -/
theorem quaternionic_spin (s : spinGroup Q) (ψ : Spinor) :
    quaternionic (spinRepresentation s *ᵥ ψ) = spinRepresentation s *ᵥ quaternionic ψ :=
  quaternionic_representation_even s (spinGroup.mem_even s.property) ψ

/-- The fixed chirality operator has positive coordinates `(0,3)` and negative `(1,2)`. -/
@[expose] def chirality : SpinMatrix :=
  !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]

/-- The quaternionic map preserves the original chirality operator. -/
theorem quaternionic_chirality (ψ : Spinor) :
    quaternionic (chirality *ᵥ ψ) = chirality *ᵥ quaternionic ψ := by
  ext i
  fin_cases i <;>
    simp [quaternionic, chirality, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- Every positive generating vector reverses the displayed chirality. -/
theorem chirality_symbol (v : Vector) (ψ : Spinor) :
    chirality *ᵥ (symbol v *ᵥ ψ) = -(symbol v *ᵥ (chirality *ᵥ ψ)) := by
  ext i
  fin_cases i <;>
    simp [chirality, symbol, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- Even algebra elements preserve chirality by the actual paired-vector induction. -/
theorem chirality_representation_even (a : CliffordAlgebra Q)
    (ha : a ∈ CliffordAlgebra.even Q) :
    ∀ ψ : Spinor, chirality *ᵥ (representation a *ᵥ ψ) =
      representation a *ᵥ (chirality *ᵥ ψ) := by
  change a ∈ CliffordAlgebra.evenOdd Q 0 at ha
  induction a, ha using CliffordAlgebra.even_induction with
  | algebraMap r =>
      intro ψ
      rw [representation.commutes]
      simp only [Algebra.algebraMap_eq_smul_one,
        Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul]
  | add a b _ _ ha hb =>
      intro ψ
      simp only [map_add, Matrix.add_mulVec, Matrix.mulVec_add, ha, hb]
  | ι_mul_ι_mul v w a _ ih =>
      intro ψ
      simp only [map_mul, representation_ι, ← Matrix.mulVec_mulVec]
      rw [chirality_symbol, chirality_symbol, ih, Matrix.mulVec_neg, neg_neg]

/-- The original Spin action retains each actual chirality eigenspace. -/
theorem spin_preserves_chirality (s : spinGroup Q) (ψ : Spinor) (r : ℂ)
    (hψ : chirality *ᵥ ψ = r • ψ) :
    chirality *ᵥ (spinRepresentation s *ᵥ ψ) = r • (spinRepresentation s *ᵥ ψ) := by
  change chirality *ᵥ (representation s *ᵥ ψ) = r • (representation s *ᵥ ψ)
  rw [chirality_representation_even s (spinGroup.mem_even s.property), hψ, Matrix.mulVec_smul]

/-- In particular both real chirality eigenvalues carry the same quaternionic structure. -/
theorem quaternionic_preserves_real_chirality (r : ℝ) (ψ : Spinor)
    (hψ : chirality *ᵥ ψ = r • ψ) :
    chirality *ᵥ quaternionic ψ = r • quaternionic ψ := by
  rw [← quaternionic_chirality, hψ, quaternionic_real_smul]


/-- The displayed chirality is the negative ordered positive Clifford volume. -/
theorem chirality_eq_neg_volume :
    chirality = -(symbol (Pi.single 0 1) * symbol (Pi.single 1 1) *
      symbol (Pi.single 2 1) * symbol (Pi.single 3 1)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [chirality, symbol, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The original chirality matrix is an involution. -/
theorem chirality_sq : chirality * chirality = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [chirality, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Restriction to each actual real eigenspace of chirality retains quaternionic parity. -/
theorem even_finrank_chirality_eigenspace (r : ℝ) :
    Even (Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' chirality) (r : ℂ))) := by
  let E := Module.End.eigenspace (Matrix.toLin' chirality) (r : ℂ)
  have hpres : ∀ v ∈ E, quaternionic v ∈ E := by
    intro v hv
    apply Module.End.mem_eigenspace_iff.mpr
    have hv' : chirality *ᵥ v = r • v := by
      ext i
      simpa only [Matrix.toLin'_apply, Complex.real_smul, Pi.smul_apply, smul_eq_mul] using
        congrFun (Module.End.mem_eigenspace_iff.mp hv) i
    have hh := quaternionic_preserves_real_chirality r v hv'
    ext i
    simpa only [Matrix.toLin'_apply, Complex.real_smul, Pi.smul_apply, smul_eq_mul] using
      congrFun hh i
  let J := quaternionic.restrict hpres
  apply even_finrank_of_conjugateLinear_sq_neg_id J
  intro v
  apply Subtype.ext
  exact quaternionic_sq v

end Smoothability.PositiveCliffordQuaternionic
