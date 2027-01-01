/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Data.Matrix.Mul

/-!
# The `(1,0)` and `(0,1)` directions in one coordinate plane

Source page: `complex-geometry/foundations/types.html` ("Where do the (1,0) and (0,1) directions
come from?"), the items `#eigenvectors`, `#real-rotation` and `#inversion`.

Use `z = x + iy`. Vectors of the complexified tangent space are written `A ∂_x + B ∂_y`, that is
`![A, B] : Fin 2 → ℂ`, and the complex structure `J ∂_x = ∂_y`, `J ∂_y = -∂_x`, extended
complex-linearly, is the matrix `[[0, -1], [1, 0]]` (`quarterTurnC`).

* `∂_z = (∂_x - i ∂_y)/2` satisfies `J ∂_z = i ∂_z`, and `∂_{\bar z} = (∂_x + i ∂_y)/2` satisfies
  `J ∂_{\bar z} = -i ∂_{\bar z}` (`quarterTurn_dz`).
* Without solving a differentiation problem: `J(A ∂_x + B ∂_y) = i (A ∂_x + B ∂_y)` exactly when
  `B = -iA` (`eigen_I_iff`), and the `-i` eigenvectors are those with `B = iA`
  (`eigen_neg_I_iff`). So each eigenspace is the complex line through `∂_z`, resp. `∂_{\bar z}`.
* Turning `∂_x` through the angle `θ`: `cos θ ∂_x + sin θ ∂_y = e^{iθ} ∂_z + e^{-iθ} ∂_{\bar z}`
  (`real_rotation`): the two conjugate coefficients rotate through equal and opposite angles.
* On the overlap of the two charts of `ℂℙ¹`, `w = 1/z`. For `f` holomorphic at `w = 1/z`,
  `∂_z (f(1/z)) = -z⁻² (∂_w f)(1/z)` (`inversion_dz`), the chain rule behind `∂_z = -z⁻² ∂_w`.
  The conjugate formula `∂_{\bar z} = -\bar z⁻² ∂_{\bar w}` and the vanishing of the mixed terms
  are not stated here.

The abstract splitting of the complexified space into the `±i` eigenspaces, with the projections
`(w ∓ iJw)/2` and the dimension count, is in the related development
(`RicciFlow.Complex.LinearComplexStructure`) and is not repeated here.
Smoothness of the eigenbundles is not proved here.
-/

open Matrix

namespace RicciFlow.Complex.TypeEigenvectors

/-- The quarter turn `J ∂_x = ∂_y`, `J ∂_y = -∂_x`, extended complex-linearly, as a matrix in the
basis `(∂_x, ∂_y)` of the complexified tangent space. -/
def quarterTurnC : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

/-- **`∂_z` has type `(1,0)`.** `J ∂_z = i ∂_z` and `J ∂_{\bar z} = -i ∂_{\bar z}`, with
`∂_z = (1/2, -i/2)` and `∂_{\bar z} = (1/2, i/2)` in the basis `(∂_x, ∂_y)`. -/
theorem quarterTurn_dz :
    quarterTurnC *ᵥ ![1 / 2, -Complex.I / 2] = Complex.I • ![1 / 2, -Complex.I / 2] ∧
      quarterTurnC *ᵥ ![1 / 2, Complex.I / 2] = (-Complex.I) • ![1 / 2, Complex.I / 2] := by
  constructor <;>
  · ext i
    fin_cases i <;>
      simp [quarterTurnC, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
      norm_num

/-- **The `i`-eigenvectors.** `J(A ∂_x + B ∂_y) = -B ∂_x + A ∂_y`, so
`J W = i W` for `W = A ∂_x + B ∂_y` exactly when `B = -iA`. -/
theorem eigen_I_iff : ∀ A B : ℂ,
    quarterTurnC *ᵥ ![A, B] = Complex.I • ![A, B] ↔ B = -Complex.I * A := by
  intro A B
  constructor
  · intro h
    have h0 := congrFun h 0
    simp [quarterTurnC, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    linear_combination -h0
  · intro h
    ext i
    fin_cases i <;>
      simp [quarterTurnC, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h, Complex.ext_iff]

/-- **The `-i`-eigenvectors.** `J W = -i W` for `W = A ∂_x + B ∂_y` exactly when `B = iA`. -/
theorem eigen_neg_I_iff : ∀ A B : ℂ,
    quarterTurnC *ᵥ ![A, B] = (-Complex.I) • ![A, B] ↔ B = Complex.I * A := by
  intro A B
  constructor
  · intro h
    have h0 := congrFun h 0
    simp [quarterTurnC, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    linear_combination h0
  · intro h
    ext i
    fin_cases i <;>
      simp [quarterTurnC, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h, Complex.ext_iff]

/-- **A turned real vector.** `cos θ ∂_x + sin θ ∂_y = e^{iθ} ∂_z + e^{-iθ} ∂_{\bar z}`: the
coefficients are conjugate, and at `θ = π/2` they are `i` and `-i`. -/
theorem real_rotation : ∀ θ : ℝ,
    ![(Real.cos θ : ℂ), (Real.sin θ : ℂ)] =
      Complex.exp (θ * Complex.I) • ![1 / 2, -Complex.I / 2] +
        Complex.exp (-(θ * Complex.I)) • ![1 / 2, Complex.I / 2] := by
  intro θ
  have e1 : Complex.exp (θ * Complex.I) = Real.cos θ + Real.sin θ * Complex.I := by
    rw [Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin]
  have e2 : Complex.exp (-(θ * Complex.I)) = Real.cos θ - Real.sin θ * Complex.I := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
  rw [e1, e2]
  ext i
  fin_cases i <;> simp [Complex.ext_iff] <;> ring_nf
  exact ⟨trivial, trivial⟩

/-- **The coordinate change on `ℂℙ¹`.** For `z ≠ 0` and `f` complex-differentiable at
`w = 1/z`, `d/dz [f(1/z)] = -z⁻² f'(1/z)`: in components, `∂_z = -z⁻² ∂_w`. -/
theorem inversion_dz : ∀ (f : ℂ → ℂ) (z : ℂ), z ≠ 0 → DifferentiableAt ℂ f z⁻¹ →
    deriv (fun u => f u⁻¹) z = -(z ^ 2)⁻¹ * deriv f z⁻¹ := by
  intro f z hz hf
  have hinv : HasDerivAt (fun u : ℂ => u⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz
  have h := (hf.hasDerivAt.comp z hinv).deriv
  simp only [Function.comp_def] at h
  rw [h]
  ring

end RicciFlow.Complex.TypeEigenvectors
