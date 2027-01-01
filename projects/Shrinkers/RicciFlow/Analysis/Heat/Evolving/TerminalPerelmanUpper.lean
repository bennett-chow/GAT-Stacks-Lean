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

/-- A lower bound for the density Laplacian gives a one-sided Perelman
bound by the same first-order control. Only an upper bound is needed for
complete maximum-principle comparison. -/
theorem terminal_perelman_upper_control
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) (p : M) (b : ℝ)
    {τ T B C : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (terminalDensity K p b τ))
    (hp : ∀ x, 0 < terminalDensity K p b τ x)
    (hR : ∀ x, |metricScalarAt (g (b - τ)) x| ≤ B)
    (hL : ∀ x, -C * terminalDensity K p b τ x ≤
      laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (terminalDensity K p b τ) x)
    (x : M) :
    RicciFlow.Analysis.Entropy.slicePerelmanV (g (b - τ)) (terminalDensity K p b τ) τ x ≤
      (T * (1 + B + 2 * C) + 1) * terminalFirstOrderControl g K p b τ x := by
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
  have hRabs := mul_le_mul_of_nonneg_right (le_abs_self (metricScalarAt (g (b - τ)) x))
    (mul_nonneg hτ.le (hp x).le)
  have h₃ := (le_abs_self _).trans hb.2.2.1
  have h₄ := mul_nonneg hn (hp x).le
  have h₅ := mul_le_mul_of_nonneg_left (hL x) (by positivity : 0 ≤ 2 * τ)
  have h₆ := mul_le_mul hτT huD (hp x).le hT
  have h₇ := mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ 2 * C)
  rw [RicciFlow.Analysis.Entropy.slicePerelmanV_eq_fisher_sub_laplacian
    (g (b - τ)) hu hp hτ x]
  change _ ≤ _
  change terminalPotential (Module.finrank ℝ E) K p b τ x *
    terminalDensity K p b τ x ≤ _ at h₃
  change perelmanPotential (Module.finrank ℝ E) τ (terminalDensity K p b τ) x *
    terminalDensity K p b τ x ≤ _ at h₃
  nlinarith only [h₁, h₂, hRabs, h₃, h₄, h₅, h₇]

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
