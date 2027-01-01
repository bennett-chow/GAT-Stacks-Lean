/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.GradientIdentities
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-!
# Fisher density of a regularized square

For any smooth real function `h`, the positive density `(h^2+ε)/c` has
Fisher density `(4/c)*(h^2/(h^2+ε))*|grad h|^2`. In particular it is bounded
above by `(4/c)*|grad h|^2`, without any sign assumption on `h` or restriction
on its zero set. The metric is fixed; no flow, integration or normalization
condition is used. The potential's dimension parameter is arbitrary.
-/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Exact Fisher density of a regularized normalized square. The function
may be signed and may vanish; only the regularizer and divisor are positive. -/
theorem regularized_square_potential_energy
    (g : SmoothRiemannianMetric I M) (n : ℕ) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ) ∞ h) {ε c τ : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hτ : 0 < τ) (x : M) :
    ((h x) ^ 2 + ε) / c *
        normGradSqFun g (perelmanPotential n τ (fun y => ((h y) ^ 2 + ε) / c)) x =
      (4 / c) * ((h x) ^ 2 / ((h x) ^ 2 + ε)) * normGradSqFun g h x := by
  let u : M → ℝ := fun y => ((h y) ^ 2 + ε) / c
  have hs (y : M) : 0 < (h y) ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg _) hε
  have hu : ContMDiff I 𝓘(ℝ) ∞ u := ((hh.pow 2).add contMDiff_const).div_const c
  have hp (y : M) : 0 < u y := div_pos (hs y) hc
  have hd : MDifferentiableAt I 𝓘(ℝ) h x := hh.mdifferentiable (by simp) x
  have hq : MDifferentiableAt I 𝓘(ℝ) (fun y => h y * h y + ε) x :=
    (hd.mul hd).add mdifferentiableAt_const
  have hgrad : gradientFun g u x = (2 * h x / c) • gradientFun g h x := by
    have heq : u = c⁻¹ • (fun y => h y * h y + ε) := by
      funext y
      simp only [u, Pi.smul_apply, smul_eq_mul, pow_two, div_eq_mul_inv]
      ring
    rw [heq, gradientFun_const_smul g c⁻¹ hq,
      gradientFun_add g (f := fun y => h y * h y) (h := fun _ : M => ε)
        (hd.mul hd) mdifferentiableAt_const,
      gradientFun_mul_self g hd, gradientFun_const]
    simp only [add_zero, smul_smul]
    congr 1
    rw [div_eq_mul_inv]
    ring
  change u x * g.inner x (gradientFun g (perelmanPotential n τ u) x)
      (gradientFun g (perelmanPotential n τ u) x) =
    (4 / c) * ((h x) ^ 2 / ((h x) ^ 2 + ε)) *
      g.inner x (gradientFun g h x) (gradientFun g h x)
  rw [potential_grad_sq g n hu hp hτ x, hgrad]
  simp only [map_smul, smul_apply, smul_eq_mul]
  dsimp only [u]
  field_simp [hc.ne', (hs x).ne']
  ring

/-- The regularized-square Fisher density is controlled by the original
smooth function's gradient energy, including at arbitrary zeros of `h`. -/
theorem regularized_square_potential_energy_le
    (g : SmoothRiemannianMetric I M) (n : ℕ) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ) ∞ h) {ε c τ : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hτ : 0 < τ) (x : M) :
    ((h x) ^ 2 + ε) / c *
        normGradSqFun g (perelmanPotential n τ (fun y => ((h y) ^ 2 + ε) / c)) x ≤
      (4 / c) * normGradSqFun g h x := by
  rw [regularized_square_potential_energy g n hh hε hc hτ x]
  have hden : 0 < (h x) ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg _) hε
  have hratio : (h x) ^ 2 / ((h x) ^ 2 + ε) ≤ 1 :=
    (div_le_one hden).mpr (le_add_of_nonneg_right hε.le)
  calc
    (4 / c) * ((h x) ^ 2 / ((h x) ^ 2 + ε)) * normGradSqFun g h x ≤
        (4 / c) * 1 * normGradSqFun g h x :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hratio (by positivity)) (normGradSqFun_nonneg g h x)
    _ = (4 / c) * normGradSqFun g h x := by rw [mul_one]

end DifferentialGeometry.PDE.RicciFlow.Entropy
