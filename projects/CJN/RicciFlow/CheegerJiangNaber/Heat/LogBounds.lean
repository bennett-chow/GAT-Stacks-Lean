/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Heat.GaussianAlgebra

/-! The epsilon=2 pointwise bounds in Theorem 4.14 and their actual entropy
consequence. Existence of these estimates is still a separate theorem. -/

noncomputable section
open Manifold
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Exactly the five pointwise inequalities in Theorem 4.14 at epsilon=2. -/
structure GaussianLogBoundsAt (g : SmoothRiemannianMetric I M) (n : ℕ)
    (ρ : ℝ → M → M → ℝ) (C t : ℝ) (x y : M) : Prop where
  lower : -C + (riemannianEDistOf g x y).toReal ^ 2 / (6 * t) ≤ heatLogDensity n ρ t x y
  upper : heatLogDensity n ρ t x y ≤ C + (riemannianEDistOf g x y).toReal ^ 2 / (2 * t)
  gradient : t * normGradSqFun g (heatLogDensity n ρ t x) y ≤
    C + (riemannianEDistOf g x y).toReal ^ 2 / (2 * t)
  laplacian_lower : -C - (riemannianEDistOf g x y).toReal ^ 2 / (6 * t) ≤
    t * laplacian (LeviCivita g) g (heatLogDensity n ρ t x) y
  laplacian_upper : t * laplacian (LeviCivita g) g (heatLogDensity n ρ t x) y ≤
    C + (riemannianEDistOf g x y).toReal ^ 2 / (2 * t)

/-- The heat estimates bound the actual entropy density, not a surrogate integrand. -/
theorem GaussianLogBoundsAt.entropy_abs_le {g : SmoothRiemannianMetric I M} {n : ℕ}
    {ρ : ℝ → M → M → ℝ} {C t : ℝ} {x y : M}
    (h : GaussianLogBoundsAt g n ρ C t x y) (ht : 0 < t) :
    |pointedEntropyDensity g n ρ t x y| ≤
      4 * C + n + 2 * (riemannianEDistOf g x y).toReal ^ 2 / t := by
  let d := (riemannianEDistOf g x y).toReal
  have hdiv : d ^ 2 / (6 * t) ≤ d ^ 2 / (2 * t) :=
    div_le_div_of_nonneg_left (sq_nonneg d) (by positivity) (by linarith)
  have hdiv0 : 0 ≤ d ^ 2 / (6 * t) := by positivity
  have hf : |heatLogDensity n ρ t x y| ≤ C + d ^ 2 / (2 * t) := by
    apply abs_le.mpr
    constructor
    · have hh := h.lower
      dsimp only [d] at hdiv0 hdiv
      linarith
    · exact h.upper
  have hΔ : |t * laplacian (LeviCivita g) g (heatLogDensity n ρ t x) y| ≤
      C + d ^ 2 / (2 * t) := by
    apply abs_le.mpr
    constructor
    · have hh := h.laplacian_lower
      dsimp only [d] at hdiv
      linarith
    · exact h.laplacian_upper
  have hb := pointedEntropyDensity_abs_le_of_bounds g n ρ ht x y hf hΔ h.gradient
  convert hb using 1
  dsimp only [d]
  ring

end CheegerJiangNaber
