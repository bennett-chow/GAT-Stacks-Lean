/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Pointwise algebra of the Seiberg–Witten curvature equation

Source: Differential Geometry Stacks Project,
`/threetheorems/gauge-theory/donaldson/seiberg-witten.html` (anchors `#quadratic`,
`#eigenvalues`, `#clifford`, `#form-norm`, `#harmonic`, `#gauge`, `#index-bound`).

At one point of a spinᶜ four-manifold the positive spinor bundle is `S⁺ ≅ ℂ²`, and a spinor is
a vector `ψ = (ψ₀, ψ₁) : Fin 2 → ℂ` with squared length `|ψ|² = |ψ₀|² + |ψ₁|²`
(`spinorNormSq`). The Seiberg–Witten curvature equation `F⁺ = q(ψ) + η` uses the quadratic map
whose Clifford image is the traceless part of `ψψ*`:

  `ρ(q(ψ)) = ψψ* − ½|ψ|² I`   (`quadMap`).

This file proves, as identities of `2 × 2` complex matrices:

* `quadMap ψ` is Hermitian and traceless, scales by `|c|²` under `ψ ↦ cψ` (so it is phase
  invariant, and the term `½ ρ(q(ψ))ψ` of the Weitzenböck argument is cubic);
* `quadMap ψ ψ = ½|ψ|² ψ` and `quadMap ψ ψ⊥ = −½|ψ|² ψ⊥` with `ψ⊥ = (−ψ̄₁, ψ̄₀)`, for every
  `ψ`. For `ψ ≠ 0` these are eigenvectors spanning the two eigenlines; at `ψ = 0` the matrix
  and both vectors vanish and the zero eigenspace is all of `ℂ²`. Hence
  `quadMap ψ ^ 2 = ¼|ψ|⁴ I`, and `quadMap ψ = 0` only for `ψ = 0`;
* the positive fourth power `⟨ψ, ρ(q(ψ))ψ⟩ = ½|ψ|⁴`, i.e. `½⟨ρ(q(ψ))ψ, ψ⟩ = ¼|ψ|⁴`, which is
  the sign used at a maximum of `|ψ|²` in the a-priori bound;
* the unit-spinor example `ψ = (e^{iα}, e^{iβ})/√2`, where only `δ = β − α` survives;
* the Pauli model of `Λ⁺`: with `E_j = −i σ_j` one has `E_jᴴ = −E_j`, `E_j² = −1`,
  anticommutation, `E₁E₂ = E₃`; for `ρ(β) = 2 Σ r_j σ_j` (`β = i Σ r_j ω_j`, `|ω_j|² = 2`,
  so `|β|² = 2 Σ r_j²`) one has `ρ(β)² = 2|β|² I`, every `quadMap ψ` is some `ρ(β)`, and then
  `|β|² = |ψ|⁴ / 8`;
* in `ℝ⁴`, a self-dual two-form has wedge coefficient equal to `|ω|²` (and an anti-self-dual
  one `−|ω|²`), so a self-dual form with nonpositive wedge coefficient vanishes;
* the gauge bookkeeping `A ↦ A − 2u′/u`: sections of the determinant line change by `u²`,
  spinors by `u`; and the index bound `k = (c² + b₂)/8 ≤ 0 ↔ −c² ≥ b₂`.

Not proved here: the identification of `Λ⁺` with `su(S⁺)` on a manifold, the Weitzenböck
formula, the maximum principle, the Hodge theory used for harmonic forms, and the index formula
itself. Those are supplied in the text; this file checks the pointwise algebra they use.
-/

namespace RicciFlow.Gauge.SeibergWittenQuadratic

open Matrix

/-- The squared Hermitian length `|ψ|² = |ψ₀|² + |ψ₁|²` of a spinor `ψ : Fin 2 → ℂ`. -/
noncomputable def spinorNormSq (ψ : Fin 2 → ℂ) : ℝ :=
  ∑ i, Complex.normSq (ψ i)

/-- The Seiberg–Witten quadratic map, written as its Clifford image on `S⁺ ≅ ℂ²`:
`quadMap ψ = ψψ* − ½|ψ|² I`, the traceless part of `ψψ*`. For `ψ ≠ 0`, `ψψ*` has rank one: it
is `|ψ|²` times the orthogonal projection onto `ℂψ`; at `ψ = 0` it is zero.
The sign is the one for which `⟨ψ, quadMap ψ ψ⟩ = +½|ψ|⁴`. -/
noncomputable def quadMap (ψ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  vecMulVec ψ (star ψ) - ((spinorNormSq ψ / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- The spinor `ψ⊥ = (−ψ̄₁, ψ̄₀)`, orthogonal to `ψ` for the Hermitian product and of the same
length. For `ψ ≠ 0` it is nonzero (`(ψ⊥)⊥ = −ψ`) and spans the `−½|ψ|²` eigenline of
`quadMap ψ`; at `ψ = 0` it is `0`. -/
def perp (ψ : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![-star (ψ 1), star (ψ 0)]

/-- `|ψ|²` as a complex number: `|ψ₀|² + |ψ₁|² = ψ₀ψ̄₀ + ψ₁ψ̄₁`. -/
theorem ofReal_spinorNormSq (ψ : Fin 2 → ℂ) :
    (spinorNormSq ψ : ℂ) = ψ 0 * star (ψ 0) + ψ 1 * star (ψ 1) := by
  simp [spinorNormSq, Fin.sum_univ_two, Complex.mul_conj]

/-- The entries of `quadMap ψ`: diagonal `±½(|ψ₀|² − |ψ₁|²)`, off-diagonal `ψ₀ψ̄₁` and its
conjugate. -/
theorem quadMap_eq (ψ : Fin 2 → ℂ) :
    quadMap ψ = !![(ψ 0 * star (ψ 0) - ψ 1 * star (ψ 1)) / 2, ψ 0 * star (ψ 1);
      ψ 1 * star (ψ 0), (ψ 1 * star (ψ 1) - ψ 0 * star (ψ 0)) / 2] := by
  have h := ofReal_spinorNormSq ψ
  rw [quadMap]
  ext i j
  push_cast
  rw [h]
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec] <;> ring

/-- `quadMap ψ` is Hermitian: it is `ψψ*` minus a real multiple of the identity. -/
theorem quadMap_isHermitian (ψ : Fin 2 → ℂ) : (quadMap ψ).IsHermitian := by
  rw [quadMap_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply] <;> ring

/-- `quadMap ψ` is traceless: `trace (ψψ*) = |ψ|²` and `trace (½|ψ|² I) = |ψ|²` in rank two. -/
theorem trace_quadMap (ψ : Fin 2 → ℂ) : (quadMap ψ).trace = 0 := by
  rw [quadMap_eq]
  simp [Matrix.trace, Fin.sum_univ_two]
  ring

/-- Scaling: `quadMap (c ψ) = |c|² quadMap ψ`. For `|c| = 1` this is the gauge (phase)
invariance of the quadratic term. -/
theorem quadMap_smul (c : ℂ) (ψ : Fin 2 → ℂ) :
    quadMap (c • ψ) = (Complex.normSq c : ℂ) • quadMap ψ := by
  rw [quadMap_eq, quadMap_eq, ← Complex.mul_conj]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The spinor term `ρ(q(ψ))ψ` is cubic: for real `t`, `quadMap (tψ) (tψ) = t³ quadMap ψ ψ`. -/
theorem quadMap_mulVec_cubic (t : ℝ) (ψ : Fin 2 → ℂ) :
    quadMap ((t : ℂ) • ψ) *ᵥ ((t : ℂ) • ψ) = ((t : ℂ) ^ 3) • (quadMap ψ *ᵥ ψ) := by
  rw [quadMap_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, Complex.normSq_ofReal]
  congr 1
  push_cast
  ring

/-- `quadMap ψ ψ = ½|ψ|² ψ`, since `ψψ*ψ = |ψ|² ψ`. The identity holds for every `ψ`; for
`ψ ≠ 0` it says that `ψ` is an eigenvector with eigenvalue `+½|ψ|²`. -/
theorem quadMap_mulVec_self (ψ : Fin 2 → ℂ) :
    quadMap ψ *ᵥ ψ = ((spinorNormSq ψ / 2 : ℝ) : ℂ) • ψ := by
  have h := ofReal_spinorNormSq ψ
  rw [quadMap_eq]
  ext i
  push_cast
  rw [h]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- `quadMap ψ ψ⊥ = −½|ψ|² ψ⊥` with `ψ⊥ = (−ψ̄₁, ψ̄₀)`, since `ψ*ψ⊥ = 0`. The identity holds
for every `ψ`; for `ψ ≠ 0` it says that `ψ⊥` is an eigenvector with eigenvalue `−½|ψ|²`. -/
theorem quadMap_mulVec_perp (ψ : Fin 2 → ℂ) :
    quadMap ψ *ᵥ perp ψ = -(((spinorNormSq ψ / 2 : ℝ) : ℂ) • perp ψ) := by
  have h := ofReal_spinorNormSq ψ
  rw [quadMap_eq]
  ext i
  push_cast
  rw [h]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, perp] <;> ring

/-- The eigenvalues are `±½|ψ|²`, so `quadMap ψ ^ 2 = ¼|ψ|⁴ I`. -/
theorem quadMap_mul_self (ψ : Fin 2 → ℂ) :
    quadMap ψ * quadMap ψ =
      ((spinorNormSq ψ ^ 2 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h := ofReal_spinorNormSq ψ
  rw [quadMap_eq]
  ext i j
  push_cast
  rw [h]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The quadratic map vanishes only at the zero spinor. -/
theorem quadMap_eq_zero_iff (ψ : Fin 2 → ℂ) : quadMap ψ = 0 ↔ ψ = 0 := by
  constructor
  · intro hQ
    have e := quadMap_mul_self ψ
    rw [hQ, zero_mul] at e
    have e00 := congrFun (congrFun e 0) 0
    simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at e00
    have hn : spinorNormSq ψ = 0 := by
      have e' : spinorNormSq ψ ^ 2 / 4 = 0 := by exact_mod_cast e00.symm
      have : spinorNormSq ψ ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have h0 := Complex.normSq_nonneg (ψ 0)
    have h1 := Complex.normSq_nonneg (ψ 1)
    simp only [spinorNormSq, Fin.sum_univ_two] at hn
    have a0 : Complex.normSq (ψ 0) = 0 := by linarith
    have a1 : Complex.normSq (ψ 1) = 0 := by linarith
    ext i
    fin_cases i
    · exact Complex.normSq_eq_zero.1 a0
    · exact Complex.normSq_eq_zero.1 a1
  · rintro rfl
    simp [quadMap, spinorNormSq]

/-- The positive fourth power: `⟨ψ, quadMap ψ ψ⟩ = ψ* quadMap ψ ψ = ½|ψ|⁴`, real and
nonnegative. Equivalently `½⟨ρ(q(ψ))ψ, ψ⟩ = ¼ u²` with `u = |ψ|²`, the term that bounds the
spinor at a maximum of `u`. -/
theorem star_dotProduct_quadMap_mulVec_self (ψ : Fin 2 → ℂ) :
    star ψ ⬝ᵥ (quadMap ψ *ᵥ ψ) = ((spinorNormSq ψ ^ 2 / 2 : ℝ) : ℂ) := by
  have h := ofReal_spinorNormSq ψ
  rw [quadMap_mulVec_self]
  simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, Pi.star_apply, smul_eq_mul]
  push_cast
  rw [h]
  simp only [Complex.star_def]
  ring

/-- The unit-spinor example: for `ψ = (e^{iα}, e^{iβ})/√2` one has `|ψ| = 1`, the diagonal of
`quadMap ψ` vanishes, and `quadMap ψ = ½ !![0, e^{−iδ}; e^{iδ}, 0]` with `δ = β − α`: the common
phase drops out and only the phase difference remains. -/
theorem quadMap_unitSpinor (α β : ℝ) :
    quadMap ![Complex.exp (α * Complex.I) / (Real.sqrt 2 : ℂ),
        Complex.exp (β * Complex.I) / (Real.sqrt 2 : ℂ)] =
      (1 / 2 : ℂ) • !![0, Complex.exp (-(((β - α : ℝ) : ℂ) * Complex.I));
        Complex.exp (((β - α : ℝ) : ℂ) * Complex.I), 0] := by
  set a := Complex.exp (α * Complex.I)
  set b := Complex.exp (β * Complex.I)
  set a' := Complex.exp (-(α * Complex.I))
  set b' := Complex.exp (-(β * Complex.I))
  have conj_exp : ∀ x : ℝ,
      star (Complex.exp (x * Complex.I)) = Complex.exp (-(x * Complex.I)) := by
    intro x
    rw [Complex.star_def, ← Complex.exp_conj]
    simp
  have ha : a * a' = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hb : b * b' = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have e1 : Complex.exp (-(((β - α : ℝ) : ℂ) * Complex.I)) = a * b' := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e2 : Complex.exp (((β - α : ℝ) : ℂ) * Complex.I) = b * a' := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have sa : star (a / (Real.sqrt 2 : ℂ)) = a' / (Real.sqrt 2 : ℂ) := by
    rw [star_div₀, conj_exp, Complex.star_def, Complex.conj_ofReal]
  have sb : star (b / (Real.sqrt 2 : ℂ)) = b' / (Real.sqrt 2 : ℂ) := by
    rw [star_div₀, conj_exp, Complex.star_def, Complex.conj_ofReal]
  have hq : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, hs]
    norm_num
  have h0 : (![a / (Real.sqrt 2 : ℂ), b / (Real.sqrt 2 : ℂ)] : Fin 2 → ℂ) 0 =
      a / (Real.sqrt 2 : ℂ) := rfl
  have h1 : (![a / (Real.sqrt 2 : ℂ), b / (Real.sqrt 2 : ℂ)] : Fin 2 → ℂ) 1 =
      b / (Real.sqrt 2 : ℂ) := rfl
  rw [quadMap_eq, h0, h1, sa, sb, e1, e2]
  ext i j
  fin_cases i <;> fin_cases j
  · change (a / (Real.sqrt 2 : ℂ) * (a' / (Real.sqrt 2 : ℂ)) -
        b / (Real.sqrt 2 : ℂ) * (b' / (Real.sqrt 2 : ℂ))) / 2 = (1 / 2 : ℂ) * 0
    linear_combination ((Real.sqrt 2 : ℂ)⁻¹ ^ 2 / 2) * (ha - hb)
  · change a / (Real.sqrt 2 : ℂ) * (b' / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) * (a * b')
    linear_combination (a * b') * hq
  · change b / (Real.sqrt 2 : ℂ) * (a' / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) * (b * a')
    linear_combination (b * a') * hq
  · change (b / (Real.sqrt 2 : ℂ) * (b' / (Real.sqrt 2 : ℂ)) -
        a / (Real.sqrt 2 : ℂ) * (a' / (Real.sqrt 2 : ℂ))) / 2 = (1 / 2 : ℂ) * 0
    linear_combination ((Real.sqrt 2 : ℂ)⁻¹ ^ 2 / 2) * (hb - ha)

/-- The Pauli matrices `σ₁ = !![0, 1; 1, 0]`, `σ₂ = !![0, −i; i, 0]`, `σ₃ = !![1, 0; 0, −1]`,
indexed by `Fin 3`. They are Hermitian, traceless and square to `1`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The real combination `Σ r_j σ_j = !![r₃, r₁ − i r₂; r₁ + i r₂, −r₃]`. -/
theorem sum_pauli_eq (r : Fin 3 → ℝ) :
    ∑ j, (r j : ℂ) • pauli j =
      !![(r 2 : ℂ), r 0 - r 1 * Complex.I; r 0 + r 1 * Complex.I, -(r 2 : ℂ)] := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_three, pauli]
  all_goals ring

/-- `(Σ r_j σ_j)² = (Σ r_j²) I`. -/
theorem sum_pauli_mul_self (r : Fin 3 → ℝ) :
    (∑ j, (r j : ℂ) • pauli j) * (∑ j, (r j : ℂ) • pauli j) =
      ((∑ j, r j ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [sum_pauli_eq]
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring_nf <;>
    simp [Complex.I_sq]

/-- The skew-Hermitian generators `E_j = −i σ_j` of `su(2)`: the Clifford images of an
orthonormal frame of `Λ⁺` up to the factor fixed in `rho`. -/
noncomputable def pauliUnit (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-Complex.I) • pauli j

/-- `E_j` is skew-Hermitian. -/
theorem conjTranspose_pauliUnit (j : Fin 3) : (pauliUnit j)ᴴ = -pauliUnit j := by
  ext i k
  fin_cases j <;> fin_cases i <;> fin_cases k <;> simp [pauliUnit, pauli]

/-- `E_j² = −1`. -/
theorem pauliUnit_mul_self (j : Fin 3) : pauliUnit j * pauliUnit j = -1 := by
  ext i k
  fin_cases j <;> fin_cases i <;> fin_cases k <;>
    simp [pauliUnit, pauli, Matrix.mul_apply, Fin.sum_univ_two]

/-- Distinct generators anticommute: `E_j E_k = −E_k E_j` for `j ≠ k`. -/
theorem pauliUnit_mul_comm_neg (j k : Fin 3) (hjk : j ≠ k) :
    pauliUnit j * pauliUnit k = -(pauliUnit k * pauliUnit j) := by
  ext i l
  fin_cases j <;> fin_cases k <;> simp at hjk <;> fin_cases i <;> fin_cases l <;>
    simp [pauliUnit, pauli, Matrix.mul_apply, Fin.sum_univ_two]

/-- Each `E_j` is traceless. -/
theorem trace_pauliUnit (j : Fin 3) : (pauliUnit j).trace = 0 := by
  fin_cases j <;> simp [pauliUnit, pauli, Matrix.trace, Fin.sum_univ_two]

/-- The orientation sign: `E₁E₂ = E₃` (from `σ₁σ₂ = iσ₃`). -/
theorem pauliUnit_zero_mul_one : pauliUnit 0 * pauliUnit 1 = pauliUnit 2 := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [pauliUnit, pauli, Matrix.mul_apply, Fin.sum_univ_two]

/-- A real combination of the generators squares to minus its squared length:
`(Σ r_j E_j)² = −(Σ r_j²) I`. -/
theorem sum_pauliUnit_mul_self (r : Fin 3 → ℝ) :
    (∑ j, (r j : ℂ) • pauliUnit j) * (∑ j, (r j : ℂ) • pauliUnit j) =
      -(((∑ j, r j ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have e : ∑ j, (r j : ℂ) • pauliUnit j = (-Complex.I) • ∑ j, (r j : ℂ) • pauli j := by
    simp only [pauliUnit, Finset.smul_sum, smul_comm (r _ : ℂ) (-Complex.I)]
  rw [e, smul_mul_smul_comm, sum_pauli_mul_self, smul_smul]
  simp

/-- The Clifford image of the imaginary self-dual form `β = i Σ r_j ω_j`, in the normalization
`ρ(β) = 2 Σ r_j σ_j` (Hermitian, traceless). -/
noncomputable def rho (r : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ) • ∑ j, (r j : ℂ) • pauli j

/-- The squared form norm `|β|² = 2 Σ r_j²` of `β = i Σ r_j ω_j`, using `|ω_j|² = 2` for the
standard self-dual basis `ω₁ = e¹²+e³⁴`, `ω₂ = e¹³−e²⁴`, `ω₃ = e¹⁴+e²³` of `ℝ⁴`. -/
def formNormSq (r : Fin 3 → ℝ) : ℝ :=
  2 * ∑ j, r j ^ 2

/-- `ρ(β)² = 2|β|² I`. -/
theorem rho_mul_self (r : Fin 3 → ℝ) :
    rho r * rho r = ((2 * formNormSq r : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [rho, smul_mul_smul_comm, sum_pauli_mul_self, smul_smul, formNormSq]
  push_cast
  ring_nf

/-- Every value of the quadratic map is the Clifford image of a self-dual form. -/
theorem exists_rho_eq_quadMap (ψ : Fin 2 → ℂ) : ∃ r : Fin 3 → ℝ, rho r = quadMap ψ := by
  refine ⟨![(ψ 0 * star (ψ 1)).re / 2, -(ψ 0 * star (ψ 1)).im / 2,
    (Complex.normSq (ψ 0) - Complex.normSq (ψ 1)) / 4], ?_⟩
  rw [rho, sum_pauli_eq, quadMap_eq]
  ext i k
  fin_cases i <;> fin_cases k <;> apply Complex.ext <;>
    simp [Complex.normSq_apply] <;> ring

/-- The form norm of the quadratic term: if `ρ(β) = quadMap ψ` then `|β|² = |ψ|⁴ / 8`. -/
theorem formNormSq_of_rho_eq_quadMap (r : Fin 3 → ℝ) (ψ : Fin 2 → ℂ)
    (h : rho r = quadMap ψ) : formNormSq r = spinorNormSq ψ ^ 2 / 8 := by
  have e : ((2 * formNormSq r : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      ((spinorNormSq ψ ^ 2 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← rho_mul_self, h, quadMap_mul_self]
  have e00 := congrFun (congrFun e 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e00
  have e' := Complex.ofReal_injective e00
  linarith

/-- Self-dual two-forms on `ℝ⁴`: if `ω = Σ_{i<j} ω_ij eⁱ ∧ eʲ` has `ω₃₄ = ω₁₂`, `ω₂₄ = −ω₁₃`,
`ω₂₃ = ω₁₄` (i.e. `⋆ω = ω`), then the coefficient of `ω ∧ ω = 2(ω₁₂ω₃₄ − ω₁₃ω₂₄ + ω₁₄ω₂₃)
e¹²³⁴` equals `|ω|² = Σ ω_ij²`. -/
theorem selfDual_wedge_eq (w12 w13 w14 w23 w24 w34 : ℝ)
    (h12 : w34 = w12) (h13 : w24 = -w13) (h14 : w23 = w14) :
    2 * (w12 * w34 - w13 * w24 + w14 * w23) =
      w12 ^ 2 + w13 ^ 2 + w14 ^ 2 + w23 ^ 2 + w24 ^ 2 + w34 ^ 2 := by
  subst h12 h13 h14
  ring

/-- Anti-self-dual two-forms (`⋆ω = −ω`) have wedge coefficient `−|ω|²`. -/
theorem antiSelfDual_wedge_eq (w12 w13 w14 w23 w24 w34 : ℝ)
    (h12 : w34 = -w12) (h13 : w24 = w13) (h14 : w23 = -w14) :
    2 * (w12 * w34 - w13 * w24 + w14 * w23) =
      -(w12 ^ 2 + w13 ^ 2 + w14 ^ 2 + w23 ^ 2 + w24 ^ 2 + w34 ^ 2) := by
  subst h12 h13 h14
  ring

/-- The step ruling out self-dual harmonic forms on a negative definite manifold, pointwise:
a self-dual form whose wedge coefficient is `≤ 0` vanishes. -/
theorem selfDual_eq_zero_of_wedge_nonpos (w12 w13 w14 w23 w24 w34 : ℝ)
    (h12 : w34 = w12) (h13 : w24 = -w13) (h14 : w23 = w14)
    (h : 2 * (w12 * w34 - w13 * w24 + w14 * w23) ≤ 0) :
    w12 = 0 ∧ w13 = 0 ∧ w14 = 0 ∧ w23 = 0 ∧ w24 = 0 ∧ w34 = 0 := by
  subst w34 w24 w23
  have s1 := sq_nonneg w12
  have s2 := sq_nonneg w13
  have s3 := sq_nonneg w14
  have a1 : w12 ^ 2 = 0 := by nlinarith
  have a2 : w13 ^ 2 = 0 := by nlinarith
  have a3 : w14 ^ 2 = 0 := by nlinarith
  have z1 := pow_eq_zero_iff two_ne_zero |>.1 a1
  have z2 := pow_eq_zero_iff two_ne_zero |>.1 a2
  have z3 := pow_eq_zero_iff two_ne_zero |>.1 a3
  subst z1 z2 z3
  norm_num

/-- Gauge change on the determinant line, in one variable: with `A′ = A − 2u′/u`,
`(u² s)′ + A′ (u² s) = u² (s′ + A s)`. Only `u t ≠ 0` is used (on the page `|u| = 1`). -/
theorem gauge_line (u s A : ℝ → ℂ) (t : ℝ) (hu : DifferentiableAt ℝ u t)
    (hs : DifferentiableAt ℝ s t) (hu0 : u t ≠ 0) :
    deriv (fun x => u x ^ 2 * s x) t + (A t - 2 * deriv u t / u t) * (u t ^ 2 * s t) =
      u t ^ 2 * (deriv s t + A t * s t) := by
  have hd : HasDerivAt (fun x => u x ^ 2 * s x)
      ((2 : ℕ) * u t ^ (2 - 1) * deriv u t * s t + u t ^ 2 * deriv s t) t :=
    (hu.hasDerivAt.fun_pow 2).mul hs.hasDerivAt
  rw [hd.deriv]
  field_simp
  ring

/-- Gauge change on spinors: with the same `A′ = A − 2u′/u`, spinors change by `u` and see
half the connection: `(uψ)′ + ½A′(uψ) = u(ψ′ + ½Aψ)`. -/
theorem gauge_spinor (u ψ A : ℝ → ℂ) (t : ℝ) (hu : DifferentiableAt ℝ u t)
    (hψ : DifferentiableAt ℝ ψ t) (hu0 : u t ≠ 0) :
    deriv (fun x => u x * ψ x) t + (1 / 2) * (A t - 2 * deriv u t / u t) * (u t * ψ t) =
      u t * (deriv ψ t + (1 / 2) * A t * ψ t) := by
  have hd : HasDerivAt (fun x => u x * ψ x) (deriv u t * ψ t + u t * deriv ψ t) t :=
    hu.hasDerivAt.mul hψ.hasDerivAt
  rw [hd.deriv]
  field_simp
  ring

/-- Index bookkeeping: if `8k = c² + b₂` (the index formula with signature `σ = −b₂`), then the
virtual dimension count `k ≤ 0` is equivalent to `−c² ≥ b₂`. -/
theorem index_nonpos_iff (c2 b2 k : ℤ) (hk : 8 * k = c2 + b2) : k ≤ 0 ↔ b2 ≤ -c2 := by
  omega

end RicciFlow.Gauge.SeibergWittenQuadratic
