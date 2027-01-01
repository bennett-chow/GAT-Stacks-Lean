/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.CenteredBracketSquare
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # A finite-measure centered bracket bound on a compact metric slice -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integrating the centered bracket inequality under any finite Borel
measure preserves the actual geometric energy and explicit total mass. -/
theorem integral_centered_bracket_sq_le_scaled_energy
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {τ L : ℝ} (hτ : 0 ≤ τ) (hL : τ ≤ L)
    (W : ℝ) (μ : Measure M) [IsFiniteMeasure μ] :
    (∫ x, (perelmanDifferentialBracket g τ f x - W) ^ 2 ∂μ) ≤
      5 * (5 * (Module.finrank ℝ E : ℝ) + 1) * L *
        (∫ x, τ * normSq0S g x 2 (metricRicciAt g x) +
          τ * normSq0S g x 2 (hessTensorAt g f x) + normGradSqFun g f x +
          τ * (normGradSqFun g f x) ^ 2 + 1 / τ + 1 / τ ∂μ) +
      5 * (∫ x, (f x - (Module.finrank ℝ E : ℝ) / 2 - W) ^ 2 ∂μ) +
      5 * (Module.finrank ℝ E : ℝ) ^ 2 / 4 * μ.real Set.univ := by
  let C := 5 * (5 * (Module.finrank ℝ E : ℝ) + 1) * L
  let G := fun x => τ * normSq0S g x 2 (metricRicciAt g x) +
    τ * normSq0S g x 2 (hessTensorAt g f x) + normGradSqFun g f x +
    τ * (normGradSqFun g f x) ^ 2 + 1 / τ + 1 / τ
  let Z := fun x => (f x - (Module.finrank ℝ E : ℝ) / 2 - W) ^ 2
  have hH : Continuous (fun x => normSq0S g x 2 (hessTensorAt g f x)) :=
    (normSq_hessTensorAt_contMDiff g hf).continuous
  have hA : Continuous (fun x => normSq0S g x 2 (metricRicciAt g x)) := by
    simpa only [metricRicci_apply] using
      (Tensor.RSTensor.normSq0S_smooth g (metricRicci g)).continuous
  have hq := (normGradSqFun_contMDiff g hf).continuous
  have hGc : Continuous G :=
    (((((hA.const_mul τ).add (hH.const_mul τ)).add hq).add
      ((hq.pow 2).const_mul τ)).add continuous_const).add continuous_const
  have hZc : Continuous Z := ((hf.continuous.sub continuous_const).sub continuous_const).pow 2
  have hi {v : M → ℝ} (hv : Continuous v) : Integrable v μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGi : Integrable (fun x => C * G x) μ := (hi hGc).const_mul C
  have hZi : Integrable (fun x => 5 * Z x) μ := (hi hZc).const_mul 5
  have hBi : Integrable (fun x => (perelmanDifferentialBracket g τ f x - W) ^ 2) μ :=
    hi (((perelmanDifferentialBracket_contMDiff g τ hf).continuous.sub continuous_const).pow 2)
  have hh := integral_mono hBi ((hGi.add hZi).add (integrable_const
    (5 * (Module.finrank ℝ E : ℝ) ^ 2 / 4)))
    (centered_bracket_sq_le_scaled_energy g hf hτ hL W)
  dsimp only [Pi.add_apply] at hh
  have hsum : Integrable (fun x => C * G x + 5 * Z x) μ := hGi.add hZi
  rw [integral_add hsum (integrable_const _), integral_add hGi hZi,
    integral_const_mul, integral_const_mul, integral_const] at hh
  simpa only [smul_eq_mul, mul_comm (μ.real Set.univ)] using hh

end DifferentialGeometry.PDE.RicciFlow.Entropy
