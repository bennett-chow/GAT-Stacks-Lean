/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.CenteredBracketSquare
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # A weighted centered bracket bound from the full intrinsic energy -/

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

/-- The weighted bracket square is controlled by the full improved-energy
density, centered potential square and exponential mass. The weight
parameter and anchor are arbitrary; no sign condition on the potential
is needed. The measure is any finite Borel measure on the compact slice. -/
theorem integral_centered_bracket_sq_le_weighted_energy
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {τ L : ℝ} (hτ : 0 ≤ τ) (hL : τ ≤ L)
    (α W : ℝ) (μ : Measure M) [IsFiniteMeasure μ] :
    (∫ x, (perelmanDifferentialBracket g τ f x - W) ^ 2 *
      Real.exp (2 * α * f x) ∂μ) ≤
      10 * (5 * (Module.finrank ℝ E : ℝ) + 1) * L *
        (∫ x, (τ * normSq0S g x 2 (metricRicciAt g x) +
          τ * normSq0S g x 2 (hessTensorAt g f x) + normGradSqFun g f x +
          τ * (normGradSqFun g f x) ^ 2 + (1 / τ) * Real.exp (α * f x) + 1 / τ) *
          Real.exp (2 * α * f x) ∂μ) +
      5 * (∫ x, (f x - (Module.finrank ℝ E : ℝ) / 2 - W) ^ 2 *
        Real.exp (2 * α * f x) ∂μ) +
      5 * (Module.finrank ℝ E : ℝ) ^ 2 / 4 * (∫ x, Real.exp (2 * α * f x) ∂μ) := by
  let n : ℝ := Module.finrank ℝ E
  let C := 10 * (5 * n + 1) * L
  let G := fun x => τ * normSq0S g x 2 (metricRicciAt g x) +
    τ * normSq0S g x 2 (hessTensorAt g f x) + normGradSqFun g f x +
    τ * (normGradSqFun g f x) ^ 2 + (1 / τ) * Real.exp (α * f x) + 1 / τ
  let Z := fun x => (f x - n / 2 - W) ^ 2
  let w := fun x => Real.exp (2 * α * f x)
  have hH : Continuous (fun x => normSq0S g x 2 (hessTensorAt g f x)) :=
    (normSq_hessTensorAt_contMDiff g hf).continuous
  have hA : Continuous (fun x => normSq0S g x 2 (metricRicciAt g x)) := by
    simpa only [metricRicci_apply] using
      (Tensor.RSTensor.normSq0S_smooth g (metricRicci g)).continuous
  have hq := (normGradSqFun_contMDiff g hf).continuous
  have he := Real.continuous_exp.comp (hf.continuous.const_mul α)
  have hw : Continuous w := Real.continuous_exp.comp (hf.continuous.const_mul (2 * α))
  have hGc : Continuous G :=
    (((((hA.const_mul τ).add (hH.const_mul τ)).add hq).add
      ((hq.pow 2).const_mul τ)).add (he.const_mul (1 / τ))).add continuous_const
  have hZc : Continuous Z := ((hf.continuous.sub continuous_const).sub continuous_const).pow 2
  have hi {v : M → ℝ} (hv : Continuous v) : Integrable v μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGi : Integrable (fun x => C * (G x * w x)) μ := (hi (hGc.mul hw)).const_mul C
  have hZi : Integrable (fun x => 5 * (Z x * w x)) μ := (hi (hZc.mul hw)).const_mul 5
  have hwi : Integrable (fun x => (5 * n ^ 2 / 4) * w x) μ := (hi hw).const_mul _
  have hBi : Integrable (fun x => (perelmanDifferentialBracket g τ f x - W) ^ 2 * w x) μ :=
    hi ((((perelmanDifferentialBracket_contMDiff g τ hf).continuous.sub
      continuous_const).pow 2).mul hw)
  have hp (x : M) : (perelmanDifferentialBracket g τ f x - W) ^ 2 * w x ≤
      C * (G x * w x) + 5 * (Z x * w x) + (5 * n ^ 2 / 4) * w x := by
    have hRic : 0 ≤ τ * normSq0S g x 2 (metricRicciAt g x) :=
      mul_nonneg hτ (normSq0S_nonneg _ _ _ _)
    have hHess : 0 ≤ τ * normSq0S g x 2 (hessTensorAt g f x) :=
      mul_nonneg hτ (normSq0S_nonneg _ _ _ _)
    have hgrad : 0 ≤ normGradSqFun g f x := metric_inner_self_nonneg _ _ _
    have hgrad4 : 0 ≤ τ * (normGradSqFun g f x) ^ 2 := mul_nonneg hτ (sq_nonneg _)
    have hexp : 0 ≤ (1 / τ) * Real.exp (α * f x) :=
      mul_nonneg (div_nonneg (by norm_num) hτ) (Real.exp_pos _).le
    have hG : τ * normSq0S g x 2 (metricRicciAt g x) +
        τ * normSq0S g x 2 (hessTensorAt g f x) + normGradSqFun g f x +
        τ * (normGradSqFun g f x) ^ 2 + 1 / τ + 1 / τ ≤ 2 * G x := by
      dsimp only [G]
      linarith only [hRic, hHess, hgrad, hgrad4, hexp]
    have hL0 := hτ.trans hL
    have hc : 0 ≤ 5 * (5 * n + 1) * L := by dsimp only [n]; positivity
    have hg := mul_le_mul_of_nonneg_left hG hc
    have hb := centered_bracket_sq_le_scaled_energy g hf hτ hL W x
    have hb' : (perelmanDifferentialBracket g τ f x - W) ^ 2 ≤
        C * G x + 5 * Z x + 5 * n ^ 2 / 4 := by
      dsimp only [C, Z, n] at hg ⊢
      nlinarith only [hb, hg]
    have hh := mul_le_mul_of_nonneg_right hb' (show 0 ≤ w x from (Real.exp_pos _).le)
    nlinarith only [hh]
  have hsum : Integrable (fun x => C * (G x * w x) + 5 * (Z x * w x)) μ := hGi.add hZi
  have hh := integral_mono hBi (hsum.add hwi) hp
  change (∫ x, (perelmanDifferentialBracket g τ f x - W) ^ 2 * w x ∂μ) ≤
    (∫ x, C * (G x * w x) + 5 * (Z x * w x) + (5 * n ^ 2 / 4) * w x ∂μ) at hh
  rw [integral_add hsum hwi, integral_add hGi hZi,
    integral_const_mul, integral_const_mul, integral_const_mul] at hh
  exact hh

end DifferentialGeometry.PDE.RicciFlow.Entropy
