/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Submanifold.VolumeElement
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.Matrix

/-! # The volume form and the inverse metric under Ricci flow, in a chart

Source: Differential Geometry Stacks Project, "Evolving metrics", Ricci flow volume formula,
<https://ricciflow.org/threetheorems/foundations/evolving-metrics/#ricci-flow-volume-formula>.

Fix a coordinate chart and a point. Let `G(t)` be the Gram matrix of the metric `g(t)` in the
coordinate basis, `G_ij(t) = g(t)(∂_i, ∂_j)`, and let `K(t)` be the matrix of the Ricci tensor,
`K_ij = Ric(∂_i, ∂_j)`. Ricci flow `∂_t g = -2 Ric` says `G′ = -2K`. The scalar curvature is
the trace `R = g^{ij} R_ij = tr(G⁻¹ K)`, and the Riemannian volume density is `√(det G)`.
At a time `t₀` where `G(t₀)` is invertible:

* `∂_t det G = -2R · det G` (Jacobi's formula `∂_t det G = det G · tr(G⁻¹ G′)`);
* `∂_t √(det G) = -R √(det G)`, that is `∂_t dμ = -R dμ`, when `det G(t₀) > 0`;
* `∂_t G⁻¹ = 2 G⁻¹ K G⁻¹`, that is `∂_t g^{ij} = 2 R^{ij}`.

**Signs.** Differentiating `G G⁻¹ = I` gives `(G⁻¹)′ = -G⁻¹ G′ G⁻¹ = 2 G⁻¹ K G⁻¹`.
Jacobi's formula gives `(log det G)′ = tr(G⁻¹ G′) = -2R`, and halving it gives
`(log √(det G))′ = -R`. The factor `2` in `∂_t g = -2 Ric` is what makes the density
derivative exactly `-R`; for `∂_t g = -Ric` it would be `-R/2`.

**Hypotheses.** Only the entries of `G` are assumed differentiable, and only at the single
time `t₀`. Neither the symmetry of `G` or `K` nor positivity of `G` beyond `det G(t₀) > 0`
is used, so a positive definite Gram matrix and a symmetric Ricci matrix are special cases.

**The inverse.** For `t` near `t₀` the matrix `G(t)` stays invertible, since the determinant
is continuous. There `G(t)⁻¹ - G(t₀)⁻¹ = -G(t)⁻¹ (G(t) - G(t₀)) G(t₀)⁻¹`. Dividing by
`t - t₀` and using the continuity of `G⁻¹` at `t₀` gives `(G⁻¹)′ = -G⁻¹ G′ G⁻¹`.

**Credit.** Ziyang Qin's `DifferentialGeometry` library proves the manifold version
`DifferentialGeometry.RicciFlow.hasDerivAt_chartDensity_of_isSolutionOn` for its Ricci flow
solutions. The statements here are the matrix-level steps, proved independently on top of
Jacobi's formula `RicciFlow.Geometry.Submanifold.hasDerivAt_det`.
-/

namespace RicciFlow.Geometry.Metric

open Filter Topology

/-- **Derivative of the inverse matrix.** If a matrix path `G` is differentiable entrywise
at `t₀` with derivative `G′`, and `G(t₀)` is invertible, then each entry of `G(t)⁻¹` is
differentiable at `t₀` and `(G⁻¹)′ = -G(t₀)⁻¹ G′ G(t₀)⁻¹`. Invertibility at `t₀` alone
suffices: continuity of the determinant keeps `G(t)` invertible near `t₀`. -/
theorem hasDerivAt_inv_apply {n : Type*} [Fintype n] [DecidableEq n]
    {G : ℝ → Matrix n n ℝ} {G' : Matrix n n ℝ} {t₀ : ℝ}
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) t₀) (hu : IsUnit (G t₀).det)
    (i j : n) :
    HasDerivAt (fun t => (G t)⁻¹ i j) (-((G t₀)⁻¹ * G' * (G t₀)⁻¹) i j) t₀ := by
  set B₀ := (G t₀)⁻¹ with hB₀
  have hGc : ContinuousAt G t₀ :=
    continuousAt_pi.2 fun k => continuousAt_pi.2 fun l => (hG k l).continuousAt
  have hdetc : ContinuousAt (fun t => (G t).det) t₀ :=
    continuous_id.matrix_det.continuousAt.comp hGc
  -- `G(t)` stays invertible near `t₀`.
  have hev : ∀ᶠ t in 𝓝 t₀, IsUnit (G t).det := by
    filter_upwards [hdetc.eventually_ne hu.ne_zero] with t ht using isUnit_iff_ne_zero.2 ht
  -- `G⁻¹` is continuous at `t₀`.
  have hBc : ContinuousAt (fun t => (G t)⁻¹) t₀ := by
    refine (continuousAt_matrix_inv _ ?_).comp hGc
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hu.ne_zero
  have hBt : ∀ k l, Tendsto (fun t => (G t)⁻¹ k l) (𝓝[≠] t₀) (𝓝 (B₀ k l)) := fun k l =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hBc.tendsto.mono_left nhdsWithin_le_nhds) k) l
  -- The slope of `G⁻¹` is `-G(t)⁻¹ (slope of G) G(t₀)⁻¹` wherever `G(t)` is invertible.
  have hslope : (fun t => -∑ l, (∑ k, (G t)⁻¹ i k * slope (fun s => G s k l) t₀ t) * B₀ l j)
      =ᶠ[𝓝[≠] t₀] slope (fun t => (G t)⁻¹ i j) t₀ := by
    filter_upwards [nhdsWithin_le_nhds hev] with t ht
    have hid : (G t)⁻¹ - B₀ = -((G t)⁻¹ * (G t - G t₀) * B₀) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ ht, Matrix.one_mul,
        Matrix.mul_assoc, hB₀, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      abel
    have hij := congrFun (congrFun hid i) j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply] at hij
    rw [slope_def_field, ← hB₀, hij]
    simp only [slope_def_field, div_eq_mul_inv, neg_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hasDerivAt_iff_tendsto_slope]
  refine Tendsto.congr' hslope ?_
  have hlim : Tendsto
      (fun t => -∑ l, (∑ k, (G t)⁻¹ i k * slope (fun s => G s k l) t₀ t) * B₀ l j)
      (𝓝[≠] t₀) (𝓝 (-∑ l, (∑ k, B₀ i k * G' k l) * B₀ l j)) :=
    (tendsto_finsetSum _ fun l _ =>
      (tendsto_finsetSum _ fun k _ =>
        (hBt i k).mul (hG k l).tendsto_slope).mul_const _).neg
  simpa only [Matrix.neg_apply, Matrix.mul_apply] using hlim

/-- **Jacobi's formula under Ricci flow.** In a chart, let `G(t)` be the Gram matrix of the
metric and `K` the Ricci matrix at `t₀`, and suppose `∂_t G_ij = -2 K_ij` at `t₀`
(Ricci flow `∂_t g = -2 Ric`). If `G(t₀)` is invertible, then with the scalar curvature
`R = tr(G(t₀)⁻¹ K)`, the determinant satisfies `∂_t det G = -2R · det G(t₀)` at `t₀`. -/
theorem hasDerivAt_det_of_ricciFlow {n : Type*} [Fintype n] [DecidableEq n]
    {G : ℝ → Matrix n n ℝ} {K : Matrix n n ℝ} {t₀ : ℝ}
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (-2 * K i j) t₀) (hu : IsUnit (G t₀).det) :
    HasDerivAt (fun t => (G t).det) (-2 * ((G t₀)⁻¹ * K).trace * (G t₀).det) t₀ := by
  have hG' : ∀ i j, HasDerivAt (fun t => G t i j) (((-2 : ℝ) • K) i j) t₀ := fun i j => by
    simpa only [Matrix.smul_apply, smul_eq_mul] using hG i j
  convert Submanifold.hasDerivAt_det hG' hu using 1
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- **The volume form under Ricci flow:** `∂_t dμ = -R dμ`. In a chart, let `G(t)` be the
Gram matrix of the metric and `K` the Ricci matrix at `t₀`, with `∂_t G_ij = -2 K_ij` at `t₀`.
If `det G(t₀) > 0` (true when `G(t₀)` is positive definite), then the volume density
`√(det G)` has derivative `-R √(det G(t₀))` at `t₀`, where `R = tr(G(t₀)⁻¹ K)` is the scalar
curvature. The positivity is used for the chain rule through `√` at `det G(t₀)`. -/
theorem hasDerivAt_sqrt_det_of_ricciFlow {n : Type*} [Fintype n] [DecidableEq n]
    {G : ℝ → Matrix n n ℝ} {K : Matrix n n ℝ} {t₀ : ℝ}
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (-2 * K i j) t₀) (hpos : 0 < (G t₀).det) :
    HasDerivAt (fun t => Real.sqrt (G t).det)
      (-((G t₀)⁻¹ * K).trace * Real.sqrt (G t₀).det) t₀ := by
  have hG' : ∀ i j, HasDerivAt (fun t => G t i j) (((-2 : ℝ) • K) i j) t₀ := fun i j => by
    simpa only [Matrix.smul_apply, smul_eq_mul] using hG i j
  convert Submanifold.hasDerivAt_sqrt_det hG' hpos using 1
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- **The inverse metric under Ricci flow:** `∂_t g^{ij} = 2 R^{ij}`. In a chart, let `G(t)` be
the Gram matrix of the metric and `K` the Ricci matrix at `t₀`, with `∂_t G_ij = -2 K_ij` at
`t₀`. If `G(t₀)` is invertible, then each entry of `G(t)⁻¹` has derivative
`2 (G(t₀)⁻¹ K G(t₀)⁻¹)_ij` at `t₀`: the two minus signs from `(G⁻¹)′ = -G⁻¹ G′ G⁻¹` and
from `G′ = -2K` cancel. -/
theorem hasDerivAt_inv_of_ricciFlow {n : Type*} [Fintype n] [DecidableEq n]
    {G : ℝ → Matrix n n ℝ} {K : Matrix n n ℝ} {t₀ : ℝ}
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (-2 * K i j) t₀) (hu : IsUnit (G t₀).det) :
    ∀ i j, HasDerivAt (fun t => (G t)⁻¹ i j) (2 * ((G t₀)⁻¹ * K * (G t₀)⁻¹) i j) t₀ := by
  have hG' : ∀ i j, HasDerivAt (fun t => G t i j) (((-2 : ℝ) • K) i j) t₀ := fun i j => by
    simpa only [Matrix.smul_apply, smul_eq_mul] using hG i j
  intro i j
  convert hasDerivAt_inv_apply hG' hu i j using 1
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  ring

end RicciFlow.Geometry.Metric
