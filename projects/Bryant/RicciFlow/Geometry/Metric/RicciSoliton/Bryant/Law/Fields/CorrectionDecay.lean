/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.ScaledDerivative
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.EndForcing

/-! # Inverse-square-root derivative decay in the correction field -/

noncomputable section
open Bundle Manifold Set
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness BryantLaw

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯

/-- The first derivative of a bounded solution is `O(f^{-1/2})` when its source
is `O(f^{-1})` and the covariant derivative of the source is `O(f^{-3/2})`.
The only curvature input is the zeroth scaled-curvature estimate. -/
theorem NormalEndChart.correcting_field_gradient_decay (C : NormalEndChart g f)
    (hs : PositiveSolitonChart g f) (hc : C.ScaledCurvatureEstimates) (S Q : Vec)
    (heq : ∀ x, weightedVectorLaplacian g (-f) S x = Q x) {t U B D : ℝ}
    (hU : 0 ≤ U) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hv : ∀ y, t ≤ f y → √(g.inner y (S y) (S y)) ≤ U)
    (hq : ∀ y, t ≤ f y → √(g.inner y (Q y) (Q y)) ≤ B / f y)
    (hd : ∀ y, t ≤ f y →
      √(tensorSquare g (metricNabla0S g (metricDualOneForm g Q)) y) ≤ D / (f y * √(f y))) :
    ∃ K ≥ 0, ∃ t' : ℝ, ∀ x, t' ≤ f x →
      tensorSquare g (metricNabla0S g (metricDualOneForm g S)) x ≤ K / f x := by
  obtain ⟨R, hR, u, hu⟩ := hc.inverse_potential_on_end C
  let c := √(Fintype.card (Fin (1+1) → Fin 4) : ℝ) * (8*(1:ℝ))
  let L := c*(2*R)+77
  let K := 2*(L*U^2 + (4*D)^2 + L*(2*(2*B)*U))
  let s := max (max t u) (max C.start 1)
  have hL : 0 ≤ L := by dsimp [L,c]; positivity
  refine ⟨K, by dsimp [K]; positivity, 2*s+2, fun x hx => ?_⟩
  let m := f x
  have hmx : 2*s+2 ≤ m := hx
  have h1 : 1 ≤ s := (le_max_right C.start 1).trans (le_max_right _ _)
  have hst : C.start ≤ s := (le_max_left C.start 1).trans (le_max_right _ _)
  have htu' : max t u ≤ s := le_max_left _ _
  have hm : 1 ≤ m := by linarith only [hmx, h1]
  have hp := zero_lt_one.trans_le hm
  have ht : C.start < m/2 := by linarith only [hmx, hst]
  have htu : max t u ≤ m/2 := by linarith only [hmx, htu']
  have hb (y) (hl : m/2 ≤ f y) (_ : f y ≤ 3*m/2) :
      √(tensorSquare g (metricDualOneForm g S) y) ≤ U ∧
      √(tensorSquare g (metricDualOneForm g Q) y) ≤ 2*B/m ∧
      √(tensorSquare g (metricNabla0S g (metricDualOneForm g Q)) y) ≤ 4*D/(m*√m) ∧
      √(tensorSquare g (metricRm04 g) y) ≤ 2*R/m := by
    have hty := (le_max_left t u).trans (htu.trans hl)
    have huy := (le_max_right t u).trans (htu.trans hl)
    have hy := (half_pos hp).trans_le hl
    have htwo : m ≤ 2*f y := by linarith only [hl]
    have hroot : √m ≤ 2*√(f y) := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt hp.le, Real.sq_sqrt hy.le]
      linarith only [htwo, hy]
    rw [tensorSquare_metricDual, tensorSquare_metricDual]
    refine ⟨hv y hty, (hq y hty).trans ?_, (hd y hty).trans ?_, (hu y huy).trans ?_⟩
    · apply (div_le_div_iff₀ hy hp).mpr
      nlinarith only [mul_le_mul_of_nonneg_left htwo hB]
    · apply (div_le_div_iff₀ (mul_pos hy (Real.sqrt_pos.mpr hy))
        (mul_pos hp (Real.sqrt_pos.mpr hp))).mpr
      have hh := mul_le_mul htwo hroot (Real.sqrt_nonneg m) (by positivity : 0 ≤ 2*f y)
      nlinarith only [mul_le_mul_of_nonneg_left hh hD]
    · apply (div_le_div_iff₀ hy hp).mpr
      nlinarith only [mul_le_mul_of_nonneg_left htwo hR]
  have H := scaled_forced_derivative_at_level C hs (metricDualOneForm g S) (metricDualOneForm g Q)
    (weightedRoughField_metricDual_of_eq (-f) heq) x hm ht hU
    (show 0 ≤ 2*B by positivity) (show 0 ≤ 2*R by positivity) hb
  simpa only [K, L, c, Nat.cast_one] using H

end BryantBlueprint
