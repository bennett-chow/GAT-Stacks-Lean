/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul

/-!
# The reaction for two rotated shape operators

Source page: `mean-curvature-flow/curvature/example.html` ("The reaction for two rotated shape
operators"), the items `#axes` (choice of matrices), `#double` (why twice the angle),
`#arithmetic` (the two terms) and `#result` (the largest reaction in the family).

For a surface in `ℝ⁴` the second fundamental form gives two symmetric `2 × 2` matrices `A₁, A₂`.
With `⟨B, C⟩ = Σᵢⱼ BᵢⱼCᵢⱼ` (`pair`) and `[B, C] = BC - CB`, the reaction term in the evolution of
`|A|²` is twice `R = Σ_{α,β} (⟨A_α, A_β⟩² + |[A_α, A_β]|²)` (`reaction`, both orders counted).
The page takes the orthonormal pair `D = (1/√2) diag(1, -1)`, `E = (1/√2) [[0, 1], [1, 0]]` and,
for `0 ≤ p ≤ 1`, `A₁ = √p D`, `A₂ = √(1 - p) (cos(2φ) D + sin(2φ) E)`.

* `D, E` are orthonormal and `|[D, E]|² = 2` (`orthonormal_DE`, `commutator_DE_sq`).
* For `e = (cos θ, sin θ)`, `⟨De, e⟩ = cos(2θ)/√2` and `⟨Ee, e⟩ = sin(2θ)/√2`
  (`principal_angle`): rotating the axes by `φ` changes the coefficients by `2φ`.
* `|A₁|² + |A₂|² = 1` (`normalized`), `⟨A₁, A₂⟩ = √(p(1 - p)) cos(2φ)` (`pair_A1_A2`) and
  `[A₁, A₂] = √(p(1 - p)) sin(2φ) [D, E]` (`commutator_A1_A2`).
* `R = 1 + 2p(1 - p) sin²(2φ)` (`reaction_formula`), so `R = 3/2` at `p = 1/2`, `φ = π/4`
  (`reaction_max`).
The general matrix inequality showing that `3/2` is the largest reaction, and the realization of
these matrices by a flow, are not proved here.
-/

open Matrix

namespace RicciFlow.MeanCurvatureFlow.RotatedShapeOperators

/-- The entrywise inner product `⟨B, C⟩ = Σᵢⱼ Bᵢⱼ Cᵢⱼ`. -/
def pair (B C : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := ∑ i, ∑ j, B i j * C i j

/-- `D = (1/√2) diag(1, -1)`. -/
noncomputable def D : Matrix (Fin 2) (Fin 2) ℝ := (1 / Real.sqrt 2) • !![1, 0; 0, -1]

/-- `E = (1/√2) [[0, 1], [1, 0]]`. -/
noncomputable def E : Matrix (Fin 2) (Fin 2) ℝ := (1 / Real.sqrt 2) • !![0, 1; 1, 0]

/-- `A₁ = √p D`. -/
noncomputable def A1 (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt p • D

/-- `A₂ = √(1 - p) (cos(2φ) D + sin(2φ) E)`. -/
noncomputable def A2 (p φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.sqrt (1 - p) • (Real.cos (2 * φ) • D + Real.sin (2 * φ) • E)

/-- The reaction `R = Σ_{α,β} (⟨A_α, A_β⟩² + |[A_α, A_β]|²)` of a family of matrices. -/
noncomputable def reaction {k : ℕ} (A : Fin k → Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ α, ∑ β, (pair (A α) (A β) ^ 2 +
    pair (A α * A β - A β * A α) (A α * A β - A β * A α))

private lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma pair_smul_left (k : ℝ) (B C : Matrix (Fin 2) (Fin 2) ℝ) :
    pair (k • B) C = k * pair B C := by
  simp only [pair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma pair_comm (B C : Matrix (Fin 2) (Fin 2) ℝ) : pair B C = pair C B := by
  simp only [pair, mul_comm]

private lemma pair_smul_right (k : ℝ) (B C : Matrix (Fin 2) (Fin 2) ℝ) :
    pair B (k • C) = k * pair B C := by
  rw [pair_comm, pair_smul_left, pair_comm]

private lemma pair_neg_left (B C : Matrix (Fin 2) (Fin 2) ℝ) :
    pair (-B) C = -pair B C := by
  simp [pair, Fin.sum_univ_two]
  ring

private lemma pair_neg_right (B C : Matrix (Fin 2) (Fin 2) ℝ) :
    pair B (-C) = -pair B C := by
  rw [pair_comm, pair_neg_left, pair_comm]

private lemma pair_add_left (B B' C : Matrix (Fin 2) (Fin 2) ℝ) :
    pair (B + B') C = pair B C + pair B' C := by
  simp [pair, Fin.sum_univ_two]
  ring

private lemma pair_add_right (B C C' : Matrix (Fin 2) (Fin 2) ℝ) :
    pair B (C + C') = pair B C + pair B C' := by
  rw [pair_comm, pair_add_left, pair_comm, pair_comm C']

private lemma pair_zero (B : Matrix (Fin 2) (Fin 2) ℝ) : pair 0 B = 0 := by
  simp [pair]

private lemma DD : pair D D = 1 := by
  norm_num [pair, D, Fin.sum_univ_two, ← sq, inv_pow, sqrt2_sq]

private lemma EE : pair E E = 1 := by
  norm_num [pair, E, Fin.sum_univ_two, ← sq, inv_pow, sqrt2_sq]

private lemma DE : pair D E = 0 := by
  simp [pair, D, E, Fin.sum_univ_two]

private lemma pair_A1 (p : ℝ) (hp : 0 ≤ p) : pair (A1 p) (A1 p) = p := by
  rw [A1, pair_smul_left, pair_smul_right, DD, ← mul_assoc, Real.mul_self_sqrt hp, mul_one]

private lemma pair_A2 (p φ : ℝ) (hp : p ≤ 1) : pair (A2 p φ) (A2 p φ) = 1 - p := by
  rw [A2, pair_smul_left, pair_smul_right, ← mul_assoc, Real.mul_self_sqrt (by linarith)]
  simp only [pair_add_left, pair_add_right, pair_smul_left, pair_smul_right, DD, EE, DE]
  rw [pair_comm E D, DE]
  have := Real.sin_sq_add_cos_sq (2 * φ)
  linear_combination (1 - p) * this

/-- `D` and `E` are orthonormal for `⟨B, C⟩ = Σᵢⱼ BᵢⱼCᵢⱼ`. -/
theorem orthonormal_DE : pair D D = 1 ∧ pair E E = 1 ∧ pair D E = 0 := by
  exact ⟨DD, EE, DE⟩

/-- `[D, E] = [[0, 1], [-1, 0]]`, whose squared norm is `2`. -/
theorem commutator_DE_sq : pair (D * E - E * D) (D * E - E * D) = 2 := by
  have h : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, sqrt2_sq]; norm_num
  simp [pair, D, E, Fin.sum_univ_two]
  ring_nf
  rw [show (Real.sqrt 2)⁻¹ ^ 4 = ((Real.sqrt 2)⁻¹ ^ 2) ^ 2 by ring, h]
  norm_num

/-- **Why twice the angle.** For the unit vector `e = (cos θ, sin θ)`,
`⟨De, e⟩ = cos(2θ)/√2` and `⟨Ee, e⟩ = sin(2θ)/√2`. -/
theorem principal_angle : ∀ θ : ℝ,
    ![Real.cos θ, Real.sin θ] ⬝ᵥ (D *ᵥ ![Real.cos θ, Real.sin θ]) =
        Real.cos (2 * θ) / Real.sqrt 2 ∧
      ![Real.cos θ, Real.sin θ] ⬝ᵥ (E *ᵥ ![Real.cos θ, Real.sin θ]) =
        Real.sin (2 * θ) / Real.sqrt 2 := by
  intro θ
  have hc := Real.cos_two_mul θ
  have hs := Real.sin_two_mul θ
  have h1 := Real.sin_sq_add_cos_sq θ
  simp [D, E, dotProduct, mulVec, Fin.sum_univ_two]
  constructor
  · field_simp
    rw [hc]
    linear_combination (-1 : ℝ) * h1
  · field_simp
    rw [hs]
    ring

/-- **Normalization.** For `0 ≤ p ≤ 1`, `|A₁|² = p` and `|A₂|² = (1 - p)(cos² + sin²) = 1 - p`,
so `|A₁|² + |A₂|² = 1`. -/
theorem normalized : ∀ p φ : ℝ, 0 ≤ p → p ≤ 1 →
    pair (A1 p) (A1 p) + pair (A2 p φ) (A2 p φ) = 1 := by
  intro p φ hp hp1
  rw [pair_A1 p hp, pair_A2 p φ hp1]
  ring

/-- **The Gram entry.** For `0 ≤ p ≤ 1`, `⟨A₁, A₂⟩ = √(p(1 - p)) cos(2φ)`, by orthonormality
of `D, E`. -/
theorem pair_A1_A2 : ∀ p φ : ℝ, 0 ≤ p → p ≤ 1 →
    pair (A1 p) (A2 p φ) = Real.sqrt (p * (1 - p)) * Real.cos (2 * φ) := by
  intro p φ hp hp1
  rw [A1, A2, pair_smul_left, pair_smul_right, pair_add_right, pair_smul_right,
    pair_smul_right, DD, DE, Real.sqrt_mul hp]
  ring

/-- **The commutator.** For `0 ≤ p ≤ 1`, only the `E` component of `A₂` contributes, since
`[D, D] = 0`: `[A₁, A₂] = √(p(1 - p)) sin(2φ) [D, E]`. -/
theorem commutator_A1_A2 : ∀ p φ : ℝ, 0 ≤ p → p ≤ 1 →
    A1 p * A2 p φ - A2 p φ * A1 p =
      (Real.sqrt (p * (1 - p)) * Real.sin (2 * φ)) • (D * E - E * D) := by
  intro p φ hp hp1
  rw [Real.sqrt_mul hp]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A1, A2, D, E] <;> ring

/-- **The reaction in this family.** For `0 ≤ p ≤ 1`, the squared Gram entries add to
`p² + (1 - p)² + 2p(1 - p) cos²(2φ)` and the two commutators to `4p(1 - p) sin²(2φ)`, so
`R = 1 + 2p(1 - p) sin²(2φ)`. -/
theorem reaction_formula : ∀ p φ : ℝ, 0 ≤ p → p ≤ 1 →
    reaction ![A1 p, A2 p φ] = 1 + 2 * p * (1 - p) * Real.sin (2 * φ) ^ 2 := by
  intro p φ hp hp1
  have hc := commutator_A1_A2 p φ hp hp1
  have hc' : A2 p φ * A1 p - A1 p * A2 p φ =
      -((Real.sqrt (p * (1 - p)) * Real.sin (2 * φ)) • (D * E - E * D)) := by
    rw [← hc]; abel
  have h12 := pair_A1_A2 p φ hp hp1
  have h21 : pair (A2 p φ) (A1 p) = Real.sqrt (p * (1 - p)) * Real.cos (2 * φ) := by
    rw [pair_comm, h12]
  have hpq : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) :=
    Real.sq_sqrt (mul_nonneg hp (by linarith))
  have h1 := Real.sin_sq_add_cos_sq (2 * φ)
  simp only [reaction, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_self, pair_zero, hc, hc', h12, h21, pair_A1 p hp, pair_A2 p φ hp1,
    pair_neg_left, pair_neg_right, pair_smul_left, pair_smul_right, commutator_DE_sq]
  linear_combination (2 * Real.cos (2 * φ) ^ 2 + 4 * Real.sin (2 * φ) ^ 2) * hpq +
    2 * p * (1 - p) * h1

/-- At `p = 1/2` and `φ = π/4` the reaction is `R = 3/2`. -/
theorem reaction_max : reaction ![A1 (1 / 2), A2 (1 / 2) (Real.pi / 4)] = 3 / 2 := by
  rw [reaction_formula _ _ (by norm_num) (by norm_num)]
  rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num

end RicciFlow.MeanCurvatureFlow.RotatedShapeOperators
