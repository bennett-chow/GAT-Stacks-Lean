/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.PerelmanAbsoluteControl
import RicciFlow.Analysis.Heat.Evolving.TerminalFirstOrderControl

/-! # Actual Perelman density controlled by the same terminal first-order terms -/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A uniform scalar-curvature bound gives an absolute Perelman density bound
by the same nonnegative first-order control and the actual density Laplacian. -/
theorem terminal_perelman_absolute_control
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) (p : M) (b : ℝ)
    {τ T B : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T) (hB : 0 ≤ B)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (terminalDensity K p b τ))
    (hp : ∀ x, 0 < terminalDensity K p b τ x)
    (hR : ∀ x, |metricScalarAt (g (b - τ)) x| ≤ B) (x : M) :
    |RicciFlow.Analysis.Entropy.slicePerelmanV (g (b - τ)) (terminalDensity K p b τ) τ x| ≤
      (T * (1 + B) + 1 + (Module.finrank ℝ E : ℝ)) * terminalFirstOrderControl g K p b τ x +
      2 * T * |laplacian (LeviCivita (g (b - τ))) (g (b - τ))
        (terminalDensity K p b τ) x| := by
  have hb := terminal_first_order_control_bounds g K p b τ x (hp x)
  have hT : 0 ≤ T := hτ.le.trans hτT
  have hn : 0 ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  have huD := (le_abs_self _).trans hb.2.1
  have hED := (le_abs_self _).trans hb.2.2.2.1
  have hE0 := div_nonneg (metric_inner_self_nonneg (g (b - τ)) x
    (gradientFun (g (b - τ)) (terminalDensity K p b τ) x)) (hp x).le
  have h₁ := mul_le_mul hτT hED hE0 hT
  have h₂ := mul_le_mul (mul_le_mul hτT (hR x) (abs_nonneg _) hT) huD
    (hp x).le (mul_nonneg hT hB)
  have h₃ := hb.2.2.1
  have h₄ := mul_le_mul_of_nonneg_left huD hn
  have h₅ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hτT (by norm_num : (0 : ℝ) ≤ 2)) (abs_nonneg
      (laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (terminalDensity K p b τ) x))
  have hv := RicciFlow.Analysis.Entropy.abs_slicePerelmanV_le (g (b - τ)) hu hp hτ x
  change _ ≤ τ * _ + τ * _ * _ +
    |terminalPotential (Module.finrank ℝ E) K p b τ x * terminalDensity K p b τ x| +
    _ + _ at hv
  nlinarith only [hv, h₁, h₂, h₃, h₄, h₅]

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
