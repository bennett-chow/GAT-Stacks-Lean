/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic

/-!
# A Hermitian metric in a holomorphic chart is `a (dx² + dy²)`

Source page: `complex-geometry/kahler-geometry/riemann-surfaces.html` ("Metrics, curvature and
area on a Riemann surface"), the item `#curve-density` and the pointwise step of the fold-out
`#top-degree-area`.

In a holomorphic chart `z = x + iy` the complex structure is the quarter turn `J ∂_x = ∂_y`,
`J ∂_y = -∂_x` (`quarterTurn`, as a matrix in the basis `(∂_x, ∂_y)`). A metric at a point is a
symmetric positive definite matrix `M = (g(∂_i, ∂_j))`, and Hermitian means `g(Jv, Jw) = g(v, w)`,
that is `Jᵀ M J = M`.

* Invariance alone forces `g(∂_y, ∂_y) = g(∂_x, ∂_x)` and `g(∂_x, ∂_y) = -g(∂_y, ∂_x)`
  (`invariant_entries`): turning both arguments sends the entry `g(∂_x, ∂_y)` to `g(∂_y, -∂_x)`.
  With symmetry and positivity the metric is `a (dx² + dy²)` with `a > 0` (`invariant_posDef`);
  conversely every `a (dx² + dy²)` is invariant (`smul_one_invariant`).
* Extending `g` complex-bilinearly, with `∂_z = (∂_x - i ∂_y)/2` and `∂_{\bar z} = (∂_x + i ∂_y)/2`,
  `g(∂_z, ∂_{\bar z}) = a/2` and `g(∂_z, ∂_z) = 0` (`g_z_zbar`).
* The area density of `a (dx² + dy²)` is `√(det g) = a` (`area_density`), so the area form is
  `a dx ∧ dy`.
* `#top-degree-area`: in an oriented orthonormal coframe, if `df = a e¹ + b e²` and
  `β = -b e¹ + a e²`, then the coefficient of `df ∧ β` on `e¹ ∧ e²` is the determinant
  `det [[a, b], [-b, a]] = a² + b²`, which vanishes only when `a = b = 0` (`rotated_wedge`). The
  integration by parts, the harmonic representation and the conclusion that `f` is constant are not
  proved here, and neither is the statement that `dω = 0` makes every Hermitian metric Kähler.
-/

open Matrix

namespace RicciFlow.Complex.HermitianChartDensity

/-- The quarter turn `J ∂_x = ∂_y`, `J ∂_y = -∂_x` in the basis `(∂_x, ∂_y)`. -/
def quarterTurn : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- **Invariance under the quarter turn.** If `Jᵀ M J = M`, then `M₁₁ = M₀₀` and
`M₀₁ + M₁₀ = 0`: the two coordinate vectors have the same length, and the off-diagonal entry
changes sign when both arguments are turned. Symmetry is not used here. -/
theorem invariant_entries : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
    quarterTurnᵀ * M * quarterTurn = M → M 1 1 = M 0 0 ∧ M 0 1 + M 1 0 = 0 := by
  intro M h
  have h11 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp [quarterTurn, Matrix.mul_apply, Fin.sum_univ_two] at h11 h01
  constructor <;> linarith

/-- **A Hermitian metric is conformally flat in a holomorphic chart.** A positive definite
(hence symmetric) `M` with `Jᵀ M J = M` is `a • 1` with `a = M₀₀ > 0`: symmetry and the sign
change in `invariant_entries` force the off-diagonal entries to vanish. -/
theorem invariant_posDef : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.PosDef →
    quarterTurnᵀ * M * quarterTurn = M →
      ∃ a : ℝ, 0 < a ∧ M = a • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro M hM h
  obtain ⟨h1, h2⟩ := invariant_entries M h
  have hs : M 0 1 = M 1 0 := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hM.isHermitian 1) 0)
  refine ⟨M 0 0, hM.diag_pos, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- Conversely, `a (dx² + dy²)` is invariant under the quarter turn, since `Jᵀ J = 1`. -/
theorem smul_one_invariant : ∀ a : ℝ,
    quarterTurnᵀ * (a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * quarterTurn =
      a • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro a
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quarterTurn, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The normalization `g_{z\bar z} = a/2`.** With `g = a (dx² + dy²)` extended
complex-bilinearly, `∂_z = (∂_x - i∂_y)/2` and `∂_{\bar z} = (∂_x + i∂_y)/2`:
`g(∂_z, ∂_{\bar z}) = a (1/4 + 1/4) = a/2`, while `g(∂_z, ∂_z) = a (1/4 - 1/4) = 0`. -/
theorem g_z_zbar : ∀ a : ℝ,
    (∑ i, ∑ j, ((a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j : ℂ) *
      ![1 / 2, -Complex.I / 2] i * ![1 / 2, Complex.I / 2] j) = (a / 2 : ℂ) ∧
    (∑ i, ∑ j, ((a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j : ℂ) *
      ![1 / 2, -Complex.I / 2] i * ![1 / 2, -Complex.I / 2] j) = 0 := by
  intro a
  constructor
  · simp only [Fin.sum_univ_two]
    simp
    ring_nf
    simp [Complex.ext_iff]
    ring
  · simp only [Fin.sum_univ_two]
    simp
    ring_nf
    simp

/-- **The area density.** For `a > 0`, the metric `a (dx² + dy²)` has `√(det g) = √(a²) = a`,
so its positively oriented area form is `a dx ∧ dy`. -/
theorem area_density : ∀ a : ℝ, 0 < a →
    Real.sqrt (a • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = a := by
  intro a ha
  rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, Real.sqrt_sq ha.le]

/-- **The rotated covector.** If `df = a e¹ + b e²` and `β = -b e¹ + a e²` in an oriented
orthonormal coframe, the coefficient of `df ∧ β` on `e¹ ∧ e²` is `det [[a, b], [-b, a]] =
a² + b²`, and it vanishes only for `a = b = 0`. -/
theorem rotated_wedge : ∀ a b : ℝ,
    (!![a, b; -b, a] : Matrix (Fin 2) (Fin 2) ℝ).det = a ^ 2 + b ^ 2 ∧
      (a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := by
  intro a b
  refine ⟨by simp [Matrix.det_fin_two]; ring, fun h => ?_⟩
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

end RicciFlow.Complex.HermitianChartDensity
