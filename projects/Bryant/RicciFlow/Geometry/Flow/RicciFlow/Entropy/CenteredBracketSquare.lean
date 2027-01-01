/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.PotentialSquare
import RicciFlow.Geometry.Curvature.RicciHessianCoercivity

/-! # The centered differential bracket from intrinsic energy densities

This is the pointwise input to the second moment in Bamler III
`eq_intint_bounds_2`. The anchor is arbitrary and no sign assumption on
the bracket, potential, backward time, or anchor is needed.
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

/-- The centered Perelman bracket square is bounded by the intrinsic
Hessian, Ricci and gradient energies and the centered potential square. -/
theorem centered_bracket_sq_le_hessian_gradient_ricci_potential
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (τ W : ℝ) (x : M) :
    (perelmanDifferentialBracket g τ f x - W) ^ 2 ≤
      20 * (Module.finrank ℝ E : ℝ) * τ ^ 2 * normSq0S g x 2 (hessTensorAt g f x) +
      5 * τ ^ 2 * (normGradSqFun g f x) ^ 2 +
      5 * (Module.finrank ℝ E : ℝ) * τ ^ 2 * normSq0S g x 2 (metricRicciAt g x) +
      5 * (f x - (Module.finrank ℝ E : ℝ) / 2 - W) ^ 2 +
      5 * (Module.finrank ℝ E : ℝ) ^ 2 / 4 := by
  have hsum (a b c d e : ℝ) :
      (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 5))
      (![a, b, c, d, e]) (fun _ => (1 : ℝ))
    norm_num [Fin.sum_univ_succ] at hh
    nlinarith only [hh]
  have h := hsum (2 * τ * laplacian (LeviCivita g) g f x) (-τ * normGradSqFun g f x)
    (τ * metricScalarAt g x) (f x - (Module.finrank ℝ E : ℝ) / 2 - W)
    (-(Module.finrank ℝ E : ℝ) / 2)
  have hH := mul_le_mul_of_nonneg_left
    (laplacian_sq_le_dim_mul_normSq_hessTensorAt g hf x)
    (show 0 ≤ 20 * τ ^ 2 by positivity)
  have hR := mul_le_mul_of_nonneg_left (scalar_sq_le_dim_mul_normSq_ricci g x)
    (show 0 ≤ 5 * τ ^ 2 by positivity)
  unfold perelmanDifferentialBracket
  nlinarith only [h, hH, hR]

/-- On a bounded nonnegative backward-time band, the centered bracket
square is controlled by the full improved-energy density and the centered
potential. The zero-time case is included as an algebraic statement. -/
theorem centered_bracket_sq_le_scaled_energy
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {τ L : ℝ} (hτ : 0 ≤ τ) (hL : τ ≤ L)
    (W : ℝ) (x : M) :
    (perelmanDifferentialBracket g τ f x - W) ^ 2 ≤
      5 * (5 * (Module.finrank ℝ E : ℝ) + 1) * L *
        (τ * normSq0S g x 2 (metricRicciAt g x) +
          τ * normSq0S g x 2 (hessTensorAt g f x) + normGradSqFun g f x +
          τ * (normGradSqFun g f x) ^ 2 + 1 / τ + 1 / τ) +
      5 * (f x - (Module.finrank ℝ E : ℝ) / 2 - W) ^ 2 +
      5 * (Module.finrank ℝ E : ℝ) ^ 2 / 4 := by
  let n : ℝ := Module.finrank ℝ E
  let A := normSq0S g x 2 (metricRicciAt g x)
  let H := normSq0S g x 2 (hessTensorAt g f x)
  let q := normGradSqFun g f x
  let G := τ * A + τ * H + q + τ * q ^ 2 + 1 / τ + 1 / τ
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hA : 0 ≤ A := normSq0S_nonneg _ _ _ _
  have hH : 0 ≤ H := normSq0S_nonneg _ _ _ _
  have hq : 0 ≤ q := metric_inner_self_nonneg _ _ _
  have hL0 := hτ.trans hL
  have hD : 4 * n * H + q ^ 2 + n * A ≤ (5 * n + 1) * (A + H + q ^ 2) := by
    nlinarith only [hA, hH, mul_nonneg hn hA, mul_nonneg hn hH,
      mul_nonneg hn (sq_nonneg q)]
  have htau : τ ^ 2 ≤ L * τ := by nlinarith only [mul_le_mul_of_nonneg_right hL hτ]
  have hc := mul_le_mul htau hD (by positivity : 0 ≤ 4 * n * H + q ^ 2 + n * A)
    (mul_nonneg hL0 hτ)
  have hG : τ * (A + H + q ^ 2) ≤ G := by
    dsimp only [G]
    simp only [one_div]
    nlinarith only [hq, inv_nonneg.mpr hτ]
  have hg := mul_le_mul_of_nonneg_left hG
    (by positivity : 0 ≤ (5 * n + 1) * L)
  have hb := centered_bracket_sq_le_hessian_gradient_ricci_potential g hf τ W x
  change (perelmanDifferentialBracket g τ f x - W) ^ 2 ≤
    20 * n * τ ^ 2 * H + 5 * τ ^ 2 * q ^ 2 + 5 * n * τ ^ 2 * A +
      5 * (f x - n / 2 - W) ^ 2 + 5 * n ^ 2 / 4 at hb
  change (perelmanDifferentialBracket g τ f x - W) ^ 2 ≤
    5 * (5 * n + 1) * L * G + 5 * (f x - n / 2 - W) ^ 2 + 5 * n ^ 2 / 4
  nlinarith only [hb, hc, hg]

end DifferentialGeometry.PDE.RicciFlow.Entropy
