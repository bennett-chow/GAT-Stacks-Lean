/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A Berger sphere whose Ricci tensor is not parallel

Source: ricciflow.org, geometric analysis, harmonic functions, "The matrix Harnack estimate on
Berger spheres" (`berger-heat.html`, sections `#minimize`, `#ricci` and `#compute`).

The page takes the product of the round unit three-sphere (unit quaternions `q`, frame
`E₁ = q i`, `E₂ = q j`, `E₃ = q k`) with a circle of radius `c > 0`, and divides by the
simultaneous rotation. The quotient is a Berger sphere in which `E₁, E₂, E₃` stay orthogonal
with squared lengths `1, 1, λ`, where `λ = c² / (1 + c²)`. This file checks the explicit
finite calculations of that passage. It proves:

* **Lift.** With `λ = liftLambda c`: `λ < 1`, `λ = c² (1 - λ)`, and the energy of the lift
  `(x E₃, x - 1)` of `E₃` satisfies `x² + c² (x - 1)² = λ + (1 + c²) (x - λ)²`. So the
  minimum is `λ`, attained only at `x = λ`. The minimizing lift `(λ E₃, -(1 - λ))` projects to
  `E₃`, is orthogonal to the fibre direction `(E₃, 1)` and has squared length `λ`, for the product
  inner product `⟪(a, b), (a', b')⟫ = a a' + c² b b'` on the plane spanned by `E₃` and the circle.
* **Brackets.** In `Quaternion ℝ`, `i j - j i = 2 k`, `j k - k j = 2 i`, `k i - i k = 2 j`.
* **Frame model.** For `a ≠ 0` (on the page `a = √λ`), take the structure constants
  `c i j k = ⟪[e_i, e_j], e_k⟫` of `e₁ = E₁`, `e₂ = E₂`, `e₃ = E₃ / a`. The file computes the
  Koszul coefficients, the curvature `⟪R(e_i, e_j) e_k, e_l⟫` with
  `R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X,Y]`, the sectional curvatures `K₁₂ = 4 - 3λ`,
  `K₁₃ = K₂₃ = λ` (`λ = a²`), the Ricci tensor `diag(4 - 2λ, 4 - 2λ, 2λ)` and
  `(∇₁ Ric)(e₂, e₃) = 4 a (1 - λ)`, which is nonzero for `0 < λ < 1`. At `λ = 1` (the round
  sphere) the same formulas give `K ≡ 1`, `Ric = 2` and `∇Ric = 0`.

Not proved here: that these finite formulas are the Levi-Civita connection and curvature of the
Berger metric. That identification uses the Koszul formula for a left-invariant orthonormal frame
with constant inner products (all frame derivatives of the coefficients vanish), the fact that
left-invariant fields `q ↦ q u` have bracket `q (u v - v u)`, and the Riemannian submersion
property; the file only encodes the resulting coefficient formulas. Indices `0, 1, 2` of `Fin 3`
stand for the page's `1, 2, 3`.
-/

namespace RicciFlow.Geometry.BergerSubmersionFrame

/-! ## The minimizing horizontal lift -/

/-- The squared length `λ = c² / (1 + c²)` of `E₃` in the Berger quotient of the round
three-sphere times a circle of radius `c`. -/
noncomputable def liftLambda (c : ℝ) : ℝ := c ^ 2 / (1 + c ^ 2)

/-- The product inner product on the plane spanned by `E₃` (unit length on the round sphere) and
the unit angular velocity of the circle of radius `c` (squared length `c²`):
`⟪(a, b), (a', b')⟫ = a a' + c² b b'`. -/
def productInner (c : ℝ) (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + c ^ 2 * (u.2 * v.2)

/-- The horizontal lift `(λ E₃, -(1 - λ))` of `E₃`, written in the coordinates
`(E₃-component, angular speed)`. The projection is `(a, b) ↦ a - b`. -/
noncomputable def horizontalLift (c : ℝ) : ℝ × ℝ := (liftLambda c, -(1 - liftLambda c))

/-- `λ > 0` when the circle has nonzero radius `c`; used to take `a = √λ ≠ 0` below. -/
theorem liftLambda_pos (c : ℝ) (hc : c ≠ 0) : 0 < liftLambda c := by
  have h2 : 0 < c ^ 2 := lt_of_le_of_ne (sq_nonneg c) (Ne.symm (pow_ne_zero 2 hc))
  exact div_pos h2 (by positivity)

/-- `λ < 1` for every radius: the Berger metric shortens the fibre direction `E₃`. -/
theorem liftLambda_lt_one (c : ℝ) : liftLambda c < 1 := by
  unfold liftLambda
  rw [div_lt_one (by positivity)]
  linarith

/-- The identity `λ = c² (1 - λ)`, which makes the minimizing lift orthogonal to the fibre. -/
theorem liftLambda_eq_mul (c : ℝ) : liftLambda c = c ^ 2 * (1 - liftLambda c) := by
  have h : (1 + c ^ 2) ≠ 0 := by positivity
  unfold liftLambda
  field_simp
  ring

/-- Completing the square: the energy `x² + c² (x - 1)²` of the lift `(x E₃, x - 1)` of `E₃`
equals `λ + (1 + c²) (x - λ)²`. -/
theorem energy_eq (c x : ℝ) :
    x ^ 2 + c ^ 2 * (x - 1) ^ 2 = liftLambda c + (1 + c ^ 2) * (x - liftLambda c) ^ 2 := by
  have h : (1 + c ^ 2) ≠ 0 := by positivity
  unfold liftLambda
  field_simp
  ring

/-- Every lift of `E₃` has energy at least `λ` (by `energy_eq`, since `1 + c² > 0`). -/
theorem liftLambda_le_energy (c x : ℝ) : liftLambda c ≤ x ^ 2 + c ^ 2 * (x - 1) ^ 2 := by
  rw [energy_eq]
  exact le_add_of_nonneg_right (by positivity)

/-- The minimum energy `λ` is attained only at `x = λ`, the lift `(λ E₃, -(1 - λ))`. -/
theorem energy_eq_liftLambda_iff (c x : ℝ) :
    x ^ 2 + c ^ 2 * (x - 1) ^ 2 = liftLambda c ↔ x = liftLambda c := by
  rw [energy_eq]
  constructor
  · intro h
    have h0 : (1 + c ^ 2) * (x - liftLambda c) ^ 2 = 0 := by linarith
    have h1 : (1 + c ^ 2) ≠ 0 := by positivity
    have h2 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      ((mul_eq_zero.mp h0).resolve_left h1)
    linarith
  · intro h
    rw [h]
    ring

/-- The lift `(λ E₃, -(1 - λ))` projects to `E₃`: `λ - (-(1 - λ)) = 1`. -/
theorem horizontalLift_fst_sub_snd (c : ℝ) :
    (horizontalLift c).1 - (horizontalLift c).2 = 1 := by
  dsimp only [horizontalLift]
  ring

/-- The lift is orthogonal to the fibre direction `(E₃, 1)`: `λ - c² (1 - λ) = 0`. -/
theorem productInner_horizontalLift_fibre (c : ℝ) :
    productInner c (horizontalLift c) (1, 1) = 0 := by
  dsimp only [productInner, horizontalLift]
  linear_combination liftLambda_eq_mul c

/-- The lift has squared length `λ² + c² (1 - λ)² = λ`, so the quotient gives `E₃` squared
length `λ`. -/
theorem productInner_horizontalLift_self (c : ℝ) :
    productInner c (horizontalLift c) (horizontalLift c) = liftLambda c := by
  dsimp only [productInner, horizontalLift]
  linear_combination (-(1 - liftLambda c)) * liftLambda_eq_mul c

/-! ## Quaternion brackets -/

/-- The imaginary unit `i = ⟨0, 1, 0, 0⟩` of `Quaternion ℝ`. -/
def quatI : Quaternion ℝ := ⟨0, 1, 0, 0⟩

/-- The imaginary unit `j = ⟨0, 0, 1, 0⟩` of `Quaternion ℝ`. -/
def quatJ : Quaternion ℝ := ⟨0, 0, 1, 0⟩

/-- The imaginary unit `k = ⟨0, 0, 0, 1⟩` of `Quaternion ℝ`. -/
def quatK : Quaternion ℝ := ⟨0, 0, 0, 1⟩

/-- Quaternion commutators: `i j - j i = 2 k` and cyclically. The left-invariant fields
`E₁ = q i`, `E₂ = q j`, `E₃ = q k` therefore satisfy `[E₁, E₂] = 2 E₃` and cyclically (that
deduction is not proved here). -/
theorem quat_commutators :
    quatI * quatJ - quatJ * quatI = (2 : ℝ) • quatK ∧
      quatJ * quatK - quatK * quatJ = (2 : ℝ) • quatI ∧
      quatK * quatI - quatI * quatK = (2 : ℝ) • quatJ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [quatI, quatJ, quatK] <;> norm_num

/-! ## The rescaled frame: connection, curvature and Ricci tensor -/

/-- Structure constants `c i j k = ⟪[e_i, e_j], e_k⟫` of the frame `e₁ = E₁`, `e₂ = E₂`,
`e₃ = E₃ / a` (indices `0, 1, 2`): `[e₁, e₂] = 2 a e₃`, `[e₂, e₃] = (2 / a) e₁`,
`[e₃, e₁] = (2 / a) e₂`, antisymmetric in `i, j`, and zero otherwise. -/
noncomputable def structConst (a : ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![0, 0, 0], ![0, 0, 2 * a], ![0, -(2 / a), 0]],
    ![![0, 0, -(2 * a)], ![0, 0, 0], ![2 / a, 0, 0]],
    ![![0, 2 / a, 0], ![-(2 / a), 0, 0], ![0, 0, 0]]]

/-- Koszul coefficients `Γ i j k = (c i j k - c j k i + c k i j) / 2`. For an orthonormal frame
with constant inner products the Koszul formula gives `⟪∇_{e_i} e_j, e_k⟫ = Γ i j k` (that
identification is not proved here). -/
noncomputable def koszul (a : ℝ) (i j k : Fin 3) : ℝ :=
  (structConst a i j k - structConst a j k i + structConst a k i j) / 2

/-- Curvature coefficients
`curv i j k l = ∑ m, (Γ j k m Γ i m l - Γ i k m Γ j m l - c i j m Γ m k l)`, the formula for
`⟪R(e_i, e_j) e_k, e_l⟫` with `R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X,Y]` when the connection
coefficients are constant. With this sign the round sphere has curvature `+1`. -/
noncomputable def curv (a : ℝ) (i j k l : Fin 3) : ℝ :=
  ∑ m, (koszul a j k m * koszul a i m l - koszul a i k m * koszul a j m l
    - structConst a i j m * koszul a m k l)

/-- Sectional curvature `K i j = ⟪R(e_i, e_j) e_j, e_i⟫` of the orthonormal pair `e_i, e_j`. -/
noncomputable def sectional (a : ℝ) (i j : Fin 3) : ℝ := curv a i j j i

/-- Ricci tensor `Ric j k = ∑ i, ⟪R(e_i, e_j) e_k, e_i⟫` in the orthonormal frame. -/
noncomputable def ricci (a : ℝ) (j k : Fin 3) : ℝ := ∑ i, curv a i j k i

/-- Covariant derivative `(∇_{e_i} Ric)(e_j, e_k) = -∑ m, (Γ i j m Ric m k + Γ i k m Ric j m)`;
the derivative of the constant entries `Ric j k` vanishes. -/
noncomputable def covRicci (a : ℝ) (i j k : Fin 3) : ℝ :=
  -∑ m, (koszul a i j m * ricci a m k + koszul a i k m * ricci a j m)

/-- The page's connection: `∇₁ e₂ = a e₃`, `∇₂ e₃ = a e₁`, `∇₃ e₁ = (2 / a - a) e₂`. -/
theorem koszul_values (a : ℝ) :
    koszul a 0 1 2 = a ∧ koszul a 1 2 0 = a ∧ koszul a 2 0 1 = 2 / a - a := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [koszul, structConst, Matrix.cons_val] <;> ring

/-- `∇_{e_i} e_i = 0`: every coefficient `Γ i i k` vanishes. -/
theorem koszul_self (a : ℝ) (i k : Fin 3) : koszul a i i k = 0 := by
  fin_cases i <;> fin_cases k <;> simp [koszul, structConst]

/-- Each connection matrix is skew: `Γ i j k = -Γ i k j`. -/
theorem koszul_skew (a : ℝ) (i j k : Fin 3) : koszul a i j k = -koszul a i k j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [koszul, structConst] <;> ring

/-- Sectional curvatures with `λ = a²`: `K₁₂ = 4 - 3λ` and `K₁₃ = K₂₃ = λ`. The hypothesis
`a ≠ 0` is used to cancel `a · (2 / a) = 2`. -/
theorem sectional_values (a : ℝ) (ha : a ≠ 0) :
    sectional a 0 1 = 4 - 3 * a ^ 2 ∧ sectional a 0 2 = a ^ 2 ∧ sectional a 1 2 = a ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [sectional, curv, koszul, structConst, Fin.sum_univ_three, Matrix.cons_val] <;>
    field_simp <;> ring

/-- For three distinct indices `⟪R(e_i, e_j) e_k, e_l⟫ = 0`: each term of the formula contains a
coefficient `Γ m m l` or a vanishing `Γ`. -/
theorem curv_eq_zero_of_distinct (a : ℝ) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (l : Fin 3) : curv a i j k l = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> (try exact absurd rfl hij) <;>
    (try exact absurd rfl hjk) <;> (try exact absurd rfl hik) <;> fin_cases l <;>
    simp [curv, koszul, structConst, Fin.sum_univ_three]

/-- Sectional curvature is symmetric, `K i j = K j i` (a formal consequence of the skew
symmetry of `c` in its first two and of `Γ` in its last two indices). -/
theorem sectional_symm (a : ℝ) (i j : Fin 3) : sectional a i j = sectional a j i := by
  fin_cases i <;> fin_cases j <;>
    simp [sectional, curv, koszul, structConst, Fin.sum_univ_three] <;> ring

/-- Diagonal Ricci entries with `λ = a²`: `4 - 2λ, 4 - 2λ, 2λ` (sums of the sectional
curvatures). The hypothesis `a ≠ 0` is used to cancel `a · (2 / a) = 2`. -/
theorem ricci_diag (a : ℝ) (ha : a ≠ 0) :
    ricci a 0 0 = 4 - 2 * a ^ 2 ∧ ricci a 1 1 = 4 - 2 * a ^ 2 ∧ ricci a 2 2 = 2 * a ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [ricci, curv, koszul, structConst, Fin.sum_univ_three, Matrix.cons_val] <;>
    field_simp <;> ring

/-- The Ricci tensor is diagonal in the frame: `Ric j k = 0` for `j ≠ k` (any `a`). -/
theorem ricci_offDiag (a : ℝ) {j k : Fin 3} (hjk : j ≠ k) : ricci a j k = 0 := by
  revert hjk
  fin_cases j <;> fin_cases k <;> simp [ricci, curv, koszul, structConst, Fin.sum_univ_three]

/-- Differentiating the zero entry `Ric(e₂, e₃)` along `e₁`:
`(∇₁ Ric)(e₂, e₃) = -(Γ₁₂₃ Ric₃₃ + Γ₁₃₂ Ric₂₂) = -2 a λ + a (4 - 2λ) = 4 a (1 - λ)`,
with `λ = a²`; `a ≠ 0` is used through `ricci_diag`. -/
theorem covRicci_012 (a : ℝ) (ha : a ≠ 0) : covRicci a 0 1 2 = 4 * a * (1 - a ^ 2) := by
  simp only [covRicci, Fin.sum_univ_three, (ricci_diag a ha).2.1, (ricci_diag a ha).2.2,
    ricci_offDiag a (show (0 : Fin 3) ≠ 2 by decide),
    ricci_offDiag a (show (1 : Fin 3) ≠ 2 by decide),
    ricci_offDiag a (show (1 : Fin 3) ≠ 0 by decide), koszul, structConst, Matrix.cons_val]
  ring

/-- The Ricci tensor is not parallel when `0 < a` and `λ = a² < 1`:
`(∇₁ Ric)(e₂, e₃) = 4 a (1 - λ) > 0`. -/
theorem covRicci_012_ne_zero (a : ℝ) (ha : 0 < a) (ha1 : a ^ 2 < 1) :
    covRicci a 0 1 2 ≠ 0 := by
  rw [covRicci_012 a ha.ne']
  exact (mul_pos (mul_pos (by norm_num) ha) (by linarith)).ne'

/-- The round case `λ = a² = 1`: all sectional curvatures equal `1`, `Ric = 2 · id` and
`∇Ric = 0`. So the non-parallel example needs `λ < 1`. -/
theorem round_case (a : ℝ) (ha : a ^ 2 = 1) :
    (∀ i j : Fin 3, i ≠ j → sectional a i j = 1) ∧
      (∀ j k : Fin 3, ricci a j k = if j = k then 2 else 0) ∧
      ∀ i j k : Fin 3, covRicci a i j k = 0 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    norm_num at ha
  have hric : ∀ j k : Fin 3, ricci a j k = if j = k then 2 else 0 := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl]
      obtain ⟨h0, h1, h2⟩ := ricci_diag a ha0
      rw [ha] at h0 h1 h2
      norm_num at h0 h1 h2
      fin_cases j <;> assumption
    · rw [ite_eq_right hjk]
      exact ricci_offDiag a hjk
  refine ⟨?_, hric, ?_⟩
  · intro i j hij
    obtain ⟨s01, s02, s12⟩ := sectional_values a ha0
    rw [ha] at s01 s02 s12
    norm_num at s01
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | assumption
        | rwa [sectional_symm]
  · intro i j k
    simp only [covRicci, hric, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    linarith [koszul_skew a i j k]

/-! ## The Berger metric of radius `c` -/

/-- With `a = √λ`, `λ = c² / (1 + c²)` and `c ≠ 0`: `K₁₂ = 4 - 3λ`, `K₁₃ = K₂₃ = λ`. -/
theorem berger_sectional_values (c : ℝ) (hc : c ≠ 0) :
    sectional √(liftLambda c) 0 1 = 4 - 3 * liftLambda c ∧
      sectional √(liftLambda c) 0 2 = liftLambda c ∧
      sectional √(liftLambda c) 1 2 = liftLambda c := by
  have hl := liftLambda_pos c hc
  have h := sectional_values √(liftLambda c) (Real.sqrt_pos.mpr hl).ne'
  rw [Real.sq_sqrt hl.le] at h
  exact h

/-- For every circle radius `c ≠ 0` the Berger metric has non-parallel Ricci tensor:
`(∇₁ Ric)(e₂, e₃) ≠ 0` at `a = √λ`, since `0 < λ < 1`. -/
theorem berger_covRicci_ne_zero (c : ℝ) (hc : c ≠ 0) :
    covRicci √(liftLambda c) 0 1 2 ≠ 0 := by
  have hl := liftLambda_pos c hc
  refine covRicci_012_ne_zero _ (Real.sqrt_pos.mpr hl) ?_
  rw [Real.sq_sqrt hl.le]
  exact liftLambda_lt_one c

end RicciFlow.Geometry.BergerSubmersionFrame
