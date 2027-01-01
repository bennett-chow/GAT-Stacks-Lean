/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DifferentialBracket
import RicciFlow.Geometry.Operator.Hessian.GradientNorm

/-!
# Pointwise square bounds for the potential and Perelman bracket

These are the explicit algebraic bounds used in Bamler III
`eq_f_square_bound` and `eq_int_M_ealph_computation`. The potential lower
bound is kept separate from its later heat-kernel producer.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

private theorem five_terms_sq_le (a b c d e : ℝ) :
    (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 5))
    (![a, b, c, d, e]) (fun _ => (1 : ℝ))
  norm_num [Fin.sum_univ_succ] at h
  nlinarith only [h]

/-- A lower potential bound and nonpositive differential bracket control
its square by the intrinsic Hessian, gradient and scalar-curvature squares. -/
theorem potential_sq_le_of_bracket_nonpos
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {τ B : ℝ} (hB : 0 ≤ B) (x : M)
    (hflower : -B ≤ f x) (hw : perelmanDifferentialBracket g τ f x ≤ 0) :
    (f x) ^ 2 ≤ B ^ 2 + 4 * (Module.finrank ℝ E : ℝ) ^ 2 +
      16 * (Module.finrank ℝ E : ℝ) * τ ^ 2 * normSq0S g x 2 (hessTensorAt g f x) +
      4 * τ ^ 2 * (normGradSqFun g f x) ^ 2 + 4 * τ ^ 2 * (metricScalarAt g x) ^ 2 := by
  let n : ℝ := Module.finrank ℝ E
  let L := laplacian (LeviCivita g) g f x
  let q := normGradSqFun g f x
  let R := metricScalarAt g x
  let U := n - 2 * τ * L + τ * q - τ * R
  have hupper : f x ≤ U := by
    dsimp only [perelmanDifferentialBracket] at hw
    dsimp only [U, n, L, q, R]
    linarith only [hw]
  have hbase : (f x) ^ 2 ≤ B ^ 2 + U ^ 2 := by
    rcases le_total (f x) 0 with hn | hp
    · have hb := sq_le_sq' hflower (hn.trans hB)
      nlinarith only [hb, sq_nonneg U]
    · have hb := (sq_le_sq₀ hp (hp.trans hupper)).mpr hupper
      nlinarith only [hb, sq_nonneg B]
  have hsum : U ^ 2 ≤ 4 * n ^ 2 + 16 * τ ^ 2 * L ^ 2 +
      4 * τ ^ 2 * q ^ 2 + 4 * τ ^ 2 * R ^ 2 := by
    dsimp only [U]
    nlinarith only [sq_nonneg (n + 2 * τ * L), sq_nonneg (τ * q + τ * R),
      sq_nonneg ((n - 2 * τ * L) - (τ * q - τ * R))]
  have htrace := mul_le_mul_of_nonneg_left
    (laplacian_sq_le_dim_mul_normSq_hessTensorAt g hf x)
    (show 0 ≤ 16 * τ ^ 2 by positivity)
  change (f x) ^ 2 ≤ B ^ 2 + 4 * n ^ 2 +
    16 * n * τ ^ 2 * normSq0S g x 2 (hessTensorAt g f x) +
    4 * τ ^ 2 * q ^ 2 + 4 * τ ^ 2 * R ^ 2
  nlinarith only [hbase, hsum, htrace]

/-- The squared differential bracket is controlled by the same actual
geometric squares and the potential square, without a sign assumption. -/
theorem bracket_sq_le_hessian_gradient_scalar_potential
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (τ : ℝ) (x : M) :
    (perelmanDifferentialBracket g τ f x) ^ 2 ≤
      20 * (Module.finrank ℝ E : ℝ) * τ ^ 2 * normSq0S g x 2 (hessTensorAt g f x) +
      5 * τ ^ 2 * (normGradSqFun g f x) ^ 2 + 5 * τ ^ 2 * (metricScalarAt g x) ^ 2 +
      5 * (f x) ^ 2 + 5 * (Module.finrank ℝ E : ℝ) ^ 2 := by
  have h := five_terms_sq_le (2 * τ * laplacian (LeviCivita g) g f x)
    (-τ * normGradSqFun g f x) (τ * metricScalarAt g x) (f x) (-(Module.finrank ℝ E : ℝ))
  have htrace := mul_le_mul_of_nonneg_left
    (laplacian_sq_le_dim_mul_normSq_hessTensorAt g hf x)
    (show 0 ≤ 20 * τ ^ 2 by positivity)
  unfold perelmanDifferentialBracket
  nlinarith only [h, htrace]

end DifferentialGeometry.PDE.RicciFlow.Entropy
