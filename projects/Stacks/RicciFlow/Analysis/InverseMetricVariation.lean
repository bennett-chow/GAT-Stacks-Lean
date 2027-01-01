/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Variation of the inverse metric, metric traces and squared norms

Source: Foundations, `evolving-metrics/#inverse-variation`,
`#differentiating-contractions` and `#metric-trace` (ricciflow.org).

Fix a chart and let `G(t) = (g_ij(t))` be the matrix of a time-dependent metric in it.
Write `H = G'(t₀)` for its time derivative, the matrix of `h = ∂_t g`. Every statement below is
entrywise: "`G` has derivative `H` at `t₀`" means that each entry `t ↦ G(t)_ij` has derivative
`H_ij` at `t₀`. This avoids choosing a matrix norm.

* `hasDerivAt_inv_apply`: if `G(t₀)` is invertible, then the inverse metric `G⁻¹ = (g^ij)`
  is differentiable at `t₀` and `(G⁻¹)' = -G⁻¹ H G⁻¹`, that is `∂_t g^ij = -g^ia h_ab g^bj`.
* `hasDerivAt_trace_inv_mul`: for a second family `K(t)` with derivative `K'`,
  `(tr(G⁻¹K))' = tr(G⁻¹K') - tr(G⁻¹HG⁻¹K)`. For symmetric `G`, `H`, `K` this is
  `∂_t (tr_g k) = tr_g (∂_t k) - ⟨h, k⟩_g`.
* `hasDerivAt_trace_inv_mul_inv_mul`: `(tr(G⁻¹KG⁻¹K))' = 2 tr(G⁻¹K'G⁻¹K) - 2 tr(G⁻¹HG⁻¹KG⁻¹K)`.
  For positive definite symmetric `G` (a Riemannian metric) and symmetric `K`,
  `tr(G⁻¹KG⁻¹K) = g^ia g^jb k_ij k_ab = |k|²_g`, so this is
  `∂_t |k|²_g = 2⟨k, ∂_t k⟩_g - 2 g^ic g^jd h_cd g^ab k_ia k_bj`.

The proof of the first formula follows the page. The entries of `G⁻¹` are
`adj(G)_ij / det G`. The determinant and the adjugate are polynomials in the entries of `G`,
so they are differentiable at `t₀`. Since `det G(t₀) ≠ 0`, the entries of `G⁻¹` are
differentiable at `t₀`. Since `det G` is continuous at `t₀` and `det G(t₀) ≠ 0`, the matrix
`G(t)` is invertible for all `t` near `t₀`, so `G(t) G(t)⁻¹ = 1` there. Differentiating this
identity at `t₀` gives `H G⁻¹ + G (G⁻¹)' = 0`. The other two formulas follow by the product
rule and cyclicity of the trace.

The adjugate formula gives differentiability of the inverse at `t₀` only, not on a whole
neighbourhood, because `G` is only assumed differentiable at `t₀`. For example, in dimension
one let `G(0) = 1` and `G(t) = 1 + t² |sin(1/t)|` for `t ≠ 0`. Then `G'(0) = 0`, but `1/G`
has corners at `t = 1/(nπ)` for every positive integer `n`.

The three matrix identities need no symmetry of `G`, `H` or `K`. Symmetry enters only their
reading as metric contractions. In particular, reading `tr(G⁻¹KG⁻¹K)` as the squared norm
`|k|²_g` needs `G` positive definite and `K` symmetric.
-/

namespace RicciFlow.Analysis.InverseMetricVariation

variable {n : ℕ}

/-- Entrywise product rule for matrix families: if `A` and `B` have entrywise derivatives
`A'` and `B'` at `t₀`, then `A B` has entrywise derivative `A' B(t₀) + A(t₀) B'`. -/
theorem hasDerivAt_mul_apply {A B : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A' B' : Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) t₀)
    (hB : ∀ i j, HasDerivAt (fun t => B t i j) (B' i j) t₀) :
    ∀ i j, HasDerivAt (fun t => (A t * B t) i j) ((A' * B t₀ + A t₀ * B') i j) t₀ := by
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hA i k).mul (hB k j)

/-- The trace commutes with differentiation: if `A` has entrywise derivative `A'` at `t₀`,
then `t ↦ tr A(t)` has derivative `tr A'` at `t₀`. -/
theorem hasDerivAt_trace {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A' : Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) t₀) :
    HasDerivAt (fun t => (A t).trace) A'.trace t₀ := by
  simp only [Matrix.trace, Matrix.diag]
  exact HasDerivAt.fun_sum fun i _ => hA i i

/-- The determinant is a polynomial in the entries, so it is differentiable at `t₀` whenever
every entry is. (The value of the derivative is Jacobi's formula, which is not needed here.) -/
theorem differentiableAt_det {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun t => A t i j) t₀) :
    DifferentiableAt ℝ (fun t => (A t).det) t₀ := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact DifferentiableAt.fun_sum fun σ _ =>
    (differentiableAt_const _).mul (DifferentiableAt.fun_finsetProd fun i _ => hA (σ i) i)

/-- If the entries of `A` are differentiable at `t₀` and `A(t₀)` is invertible, then the entries
of `A(t)⁻¹ = adj A(t) / det A(t)` are differentiable at `t₀`. The invertibility hypothesis is
used to divide by `det A(t₀) ≠ 0`. -/
theorem differentiableAt_inv_apply {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun t => A t i j) t₀) (hdet : IsUnit (A t₀).det) :
    ∀ i j, DifferentiableAt ℝ (fun t => (A t)⁻¹ i j) t₀ := by
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine (differentiableAt_det hA).inv hdet.ne_zero |>.mul (differentiableAt_det ?_)
  intro k l
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact hA k l

/-- **Variation of the inverse metric.** Let `G(t)` have entrywise derivative `H` at `t₀`, and
let `G(t₀)` be invertible. Then the inverse `G(t)⁻¹` has entrywise derivative
`-(G(t₀)⁻¹ H G(t₀)⁻¹)_ij` at `t₀`; in index notation `∂_t g^ij = -g^ia h_ab g^bj`.

Invertibility at `t₀` is the only extra hypothesis. Since `det G` is continuous at `t₀` and
`det G(t₀) ≠ 0`, the matrix `G(t)` is invertible for all `t` near `t₀`. The adjugate formula
then gives differentiability of the inverse at `t₀`. It need not give differentiability on
that neighbourhood: for `G(t) = 1 + t² |sin(1/t)|` (and `G(0) = 1`) in dimension one,
`G'(0) = 0`, but `1/G` has corners at `t = 1/(nπ)`. For singular `G(t₀)` the conclusion fails
(for `G(t) = (t)` at `t₀ = 0` the inverse `1/t` is not differentiable). No symmetry is used. -/
theorem hasDerivAt_inv_apply {G : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ}
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (H i j) t₀) (hdet : IsUnit (G t₀).det) :
    ∀ i j, HasDerivAt (fun t => (G t)⁻¹ i j) (-((G t₀)⁻¹ * H * (G t₀)⁻¹) i j) t₀ := by
  have hdiff := differentiableAt_inv_apply (fun i j => (hG i j).differentiableAt) hdet
  -- `D` is the entrywise derivative of `G⁻¹`, which exists by `hdiff`.
  set D : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => deriv (fun t => (G t)⁻¹ i j) t₀
  have hD : ∀ i j, HasDerivAt (fun t => (G t)⁻¹ i j) (D i j) t₀ :=
    fun i j => (hdiff i j).hasDerivAt
  have hprod := hasDerivAt_mul_apply hG hD
  -- `G t * (G t)⁻¹ = 1` for `t` near `t₀`, since `det G` is continuous and nonzero at `t₀`.
  have hev : ∀ᶠ t in nhds t₀, G t * (G t)⁻¹ = 1 := by
    have hc := (differentiableAt_det (fun i j => (hG i j).differentiableAt)).continuousAt
    filter_upwards [hc.eventually_ne hdet.ne_zero] with t ht
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht)
  -- Differentiating `G G⁻¹ = 1` gives `H G⁻¹ + G D = 0`.
  have hzero : H * (G t₀)⁻¹ + G t₀ * D = 0 := by
    ext i j
    have hconst : HasDerivAt (fun t => (G t * (G t)⁻¹) i j) 0 t₀ := by
      refine (hasDerivAt_const t₀ ((1 : Matrix (Fin n) (Fin n) ℝ) i j)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with t ht
      rw [ht]
    exact (hprod i j).unique hconst
  -- Multiply on the left by `G(t₀)⁻¹`.
  have hDeq : D = -((G t₀)⁻¹ * H * (G t₀)⁻¹) := by
    have h1 : (G t₀)⁻¹ * (G t₀) = 1 := Matrix.nonsing_inv_mul _ hdet
    calc D = (G t₀)⁻¹ * (G t₀ * D) := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
      _ = (G t₀)⁻¹ * (-(H * (G t₀)⁻¹)) := by rw [eq_neg_of_add_eq_zero_right hzero]
      _ = -((G t₀)⁻¹ * H * (G t₀)⁻¹) := by rw [Matrix.mul_neg, Matrix.mul_assoc]
  intro i j
  simpa [hDeq] using hD i j

/-- **Derivative of a metric trace.** Let `G(t)` have entrywise derivative `H` at `t₀` with
`G(t₀)` invertible, and let `K(t)` have entrywise derivative `K'` at `t₀`. Then
`(tr(G⁻¹K))' = tr(G⁻¹K') - tr(G⁻¹HG⁻¹K)` at `t₀`.

For a metric `g` and symmetric 2-tensors `h = ∂_t g` and `k`, this reads
`∂_t (tr_g k) = tr_g (∂_t k) - ⟨h, k⟩_g`: the first term differentiates `k`, the second
differentiates `g^ij` by `hasDerivAt_inv_apply`. Invertibility of `G(t₀)` is used only there. -/
theorem hasDerivAt_trace_inv_mul {G K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {H K' : Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ}
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (H i j) t₀) (hdet : IsUnit (G t₀).det)
    (hK : ∀ i j, HasDerivAt (fun t => K t i j) (K' i j) t₀) :
    HasDerivAt (fun t => ((G t)⁻¹ * K t).trace)
      (((G t₀)⁻¹ * K').trace - ((G t₀)⁻¹ * H * (G t₀)⁻¹ * K t₀).trace) t₀ := by
  have hI : ∀ i j, HasDerivAt (fun t => (G t)⁻¹ i j)
      ((-((G t₀)⁻¹ * H * (G t₀)⁻¹)) i j) t₀ :=
    hasDerivAt_inv_apply hG hdet
  convert hasDerivAt_trace (hasDerivAt_mul_apply hI hK) using 1
  rw [Matrix.trace_add, Matrix.neg_mul, Matrix.trace_neg]
  ring

/-- **Derivative of a squared norm.** With `G`, `H`, `K`, `K'` as in `hasDerivAt_trace_inv_mul`,
`(tr(G⁻¹KG⁻¹K))' = 2 tr(G⁻¹K'G⁻¹K) - 2 tr(G⁻¹HG⁻¹KG⁻¹K)` at `t₀`.

For symmetric `G` and `K`, `tr(G⁻¹KG⁻¹K) = g^ia g^jb k_ij k_ab = |k|²_g`, and the formula reads
`∂_t |k|²_g = 2⟨k, ∂_t k⟩_g - 2 g^ic g^jd h_cd g^ab k_ia k_bj`. The two `K'` terms of the product
rule agree by cyclicity of the trace, and so do the two terms from differentiating `G⁻¹`;
this is where the factors `2` come from. No symmetry is needed for the identity itself. -/
theorem hasDerivAt_trace_inv_mul_inv_mul {G K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {H K' : Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ}
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (H i j) t₀) (hdet : IsUnit (G t₀).det)
    (hK : ∀ i j, HasDerivAt (fun t => K t i j) (K' i j) t₀) :
    HasDerivAt (fun t => ((G t)⁻¹ * K t * (G t)⁻¹ * K t).trace)
      (2 * ((G t₀)⁻¹ * K' * (G t₀)⁻¹ * K t₀).trace
        - 2 * ((G t₀)⁻¹ * H * (G t₀)⁻¹ * K t₀ * (G t₀)⁻¹ * K t₀).trace) t₀ := by
  have hI : ∀ i j, HasDerivAt (fun t => (G t)⁻¹ i j)
      ((-((G t₀)⁻¹ * H * (G t₀)⁻¹)) i j) t₀ :=
    hasDerivAt_inv_apply hG hdet
  convert hasDerivAt_trace (hasDerivAt_mul_apply
    (hasDerivAt_mul_apply (hasDerivAt_mul_apply hI hK) hI) hK) using 1
  set P := (G t₀)⁻¹
  set Q := K t₀
  -- Cyclicity: `tr(PQ·PK') = tr(PK'·PQ)` and `tr(PQ·PHPQ) = tr(PHPQ·PQ)`.
  have e1 := Matrix.trace_mul_comm (P * Q) (P * K')
  have e2 := Matrix.trace_mul_comm (P * Q) (P * H * (P * Q))
  simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.trace_add, Matrix.trace_neg, Matrix.mul_assoc] at e1 e2 ⊢
  rw [e1, e2]
  ring

end RicciFlow.Analysis.InverseMetricVariation
