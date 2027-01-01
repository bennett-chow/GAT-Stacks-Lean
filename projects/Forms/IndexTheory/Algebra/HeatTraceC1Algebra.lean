import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# The `c₁` contraction in dimension three, in orthonormal-frame components

Two-forms of an oriented Euclidean three-space are written in the orthonormal basis `⋆eᶜ`
(`α_{ab} = Σ_c ε_{abc} v_c`). In these coordinates
* `α ↦ eᵏ ∧ ⋆α` has matrix `(A_k)_{cb} = ε_{kbc}` (`wedgeStarMatrix`);
* the derivation `(D_T α)(u, v) = -α(Tu, v) - α(u, Tv)` of a frame endomorphism `T`
  (`T eₐ = Σ_d T_{ad} e_d`) has matrix `derivationMatrix T`.

The first-order heat coefficient contributes `c₁ = Σ_k tr(A_k ∘ ∇_k U₁)`; its frame jet is a
scalar part, a self-adjoint part and the derivation by `Σ_j (∇_j R)(e_j, e_k)`, which by the
contracted second Bianchi identity has components `N_{a,kd} - N_{d,ka}` with `N_{a,kd}`
symmetric in `k, d` (`N = ∇ Ric`). The trace pairing kills all three parts.
-/

noncomputable section

namespace IndexTheory.HeatTraceC1

open Matrix

/-- The Levi-Civita symbol on `Fin 3`. -/
def eps3 (i j k : Fin 3) : ℝ :=
  (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * (((k : ℕ) : ℝ) - ((i : ℕ) : ℝ)) *
    (((k : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / 2

/-- The matrix of `α ↦ eᵏ ∧ ⋆α` in the basis `⋆eᶜ`. -/
def wedgeStarMatrix (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun c b => eps3 k b c

/-- The matrix of the derivation `α ↦ -α(T·, ·) - α(·, T·)` in the basis `⋆eᶜ`. -/
def derivationMatrix (T : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun c e => (1 / 2 : ℝ) * ∑ a, ∑ b, eps3 a b c *
    (-∑ d, (T a d * eps3 d b e + T b d * eps3 a d e))

/-- The skew frame endomorphism `N_{a,kd} - N_{d,ka}` (contracted second Bianchi form). -/
def bianchiSkew (N : Fin 3 → Fin 3 → Fin 3 → ℝ) (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a d => N a k d - N d k a

theorem wedgeStarMatrix_transpose (k : Fin 3) :
    (wedgeStarMatrix k)ᵀ = -wedgeStarMatrix k := by
  ext c b
  fin_cases k <;> fin_cases c <;> fin_cases b <;>
    simp [wedgeStarMatrix, eps3] <;> norm_num

/-- `α ↦ eᵏ ∧ ⋆α` is traceless. -/
theorem trace_wedgeStarMatrix (k : Fin 3) : (wedgeStarMatrix k).trace = 0 := by
  fin_cases k <;> simp [Matrix.trace, wedgeStarMatrix, eps3]

/-- The trace of a skew matrix times a symmetric one vanishes. -/
theorem trace_mul_eq_zero_of_skew_of_symm {n : Type*} [Fintype n] {A S : Matrix n n ℝ}
    (hA : Aᵀ = -A) (hS : Sᵀ = S) : (A * S).trace = 0 := by
  have h : (A * S).trace = -(A * S).trace := by
    calc (A * S).trace = ((A * S)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (S * -A).trace := by rw [Matrix.transpose_mul, hA, hS]
      _ = -(A * S).trace := by rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm]
  linarith

private theorem trace_derivation_bianchi_sym (M : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ k, (wedgeStarMatrix k * derivationMatrix
      (bianchiSkew (fun a k d => M a k d + M a d k) k)).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, wedgeStarMatrix, derivationMatrix,
    bianchiSkew, Matrix.of_apply, Fin.sum_univ_three, eps3]
  norm_num
  ring

/-- The Bianchi-type derivation part of the contraction vanishes. -/
theorem sum_trace_wedgeStar_derivation_bianchi (N : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hN : ∀ a k d, N a k d = N a d k) :
    ∑ k, (wedgeStarMatrix k * derivationMatrix (bianchiSkew N k)).trace = 0 := by
  have hNs : N = fun a k d => (fun a k d => N a k d / 2) a k d + (fun a k d => N a k d / 2) a d k := by
    funext a k d
    show N a k d = N a k d / 2 + N a d k / 2
    rw [← hN a k d]
    ring
  rw [hNs]
  exact trace_derivation_bianchi_sym _

/-- **`c₁ = 0` on the coefficient level.** If each `X_k` is a scalar plus a symmetric matrix plus a
multiple of the derivation by the contracted-Bianchi skew endomorphism, then
`Σ_k tr(A_k X_k) = 0`. -/
theorem sum_trace_wedgeStar_eq_zero (c : Fin 3 → ℝ) (S : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hS : ∀ k, (S k)ᵀ = S k) (κ : ℝ) (N : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hN : ∀ a k d, N a k d = N a d k) :
    ∑ k, (wedgeStarMatrix k *
      (c k • (1 : Matrix (Fin 3) (Fin 3) ℝ) + S k +
        κ • derivationMatrix (bianchiSkew N k))).trace = 0 := by
  have hsplit : ∀ k, (wedgeStarMatrix k *
      (c k • (1 : Matrix (Fin 3) (Fin 3) ℝ) + S k + κ • derivationMatrix (bianchiSkew N k))).trace =
      c k * (wedgeStarMatrix k).trace + (wedgeStarMatrix k * S k).trace +
        κ * (wedgeStarMatrix k * derivationMatrix (bianchiSkew N k)).trace := by
    intro k
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul]
  simp_rw [hsplit, trace_wedgeStarMatrix,
    trace_mul_eq_zero_of_skew_of_symm (wedgeStarMatrix_transpose _) (hS _), mul_zero, zero_add]
  rw [← Finset.mul_sum, sum_trace_wedgeStar_derivation_bianchi N hN, mul_zero]

/-- **Frame form of `d⋆`.** If `∇_{e_k} β` has `⋆`-coordinates `w k` (i.e.
`(∇_k β)_{ij} = Σ_e ε_{ije} w_{k,e}`), the frame formula
`(d⋆β)_{ab} = ½ Σ_{ij} (ε_{ijb} (∇_a β)_{ij} - ε_{ija} (∇_b β)_{ij})` has `⋆`-coordinates
`Σ_k A_k (w k)`. This pins the matrices `A_k` to `d⋆` at a point. -/
theorem sum_wedgeStarMatrix_mulVec (w : Fin 3 → Fin 3 → ℝ) (c : Fin 3) :
    (∑ k, (wedgeStarMatrix k).mulVec (w k)) c =
      (1 / 2 : ℝ) * ∑ a, ∑ b, eps3 a b c * ((1 / 2 : ℝ) * ∑ i, ∑ j,
        (eps3 i j b * ∑ e, eps3 i j e * w a e - eps3 i j a * ∑ e, eps3 i j e * w b e)) := by
  fin_cases c <;>
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, wedgeStarMatrix, Matrix.of_apply,
    Fin.sum_univ_three, eps3] <;> norm_num <;> ring

end IndexTheory.HeatTraceC1

end
