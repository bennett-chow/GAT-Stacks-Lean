/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923RStarDensity
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceExamples

/-!
# Non-vacuity of Lemma U, the density modulus at the base point of a chart flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Lemma 9.23, the `r_*(α)` clause (TeX `synthflow31-arxiv-2.tex` l.5465–5476) and Claim 9.23.2
(l.5540–5592). The `r_*(α)` lane, checkpoint RS-B (`Lemma923RStarDensity`).

- `flatLine_density_hyps`: **the hypotheses of `ChartFlow.DensityModulus` hold with `a > 0`.**
  On the static flat line (`SmoothConvergence.Examples.flatLine`, `flatLine_bounds`) at scale `1`,
  a positive constant `m` is a smooth nonnegative solution of the conjugate heat equation on the
  base ball (the Laplacian of a constant and the scalar curvature in dimension `1` vanish) with
  slice mass at most `1` (the base ball has finite volume).
- An `example`: Lemma U at the named radius `densityRadius 1 1 αv m`, with every hypothesis
  discharged on that constant density, in dimension `1` (the contradiction branch of
  `ChartFlow.exists_densityModulus`).

Labels: P. No C, no K.
-/

open Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.RStarDensityExamples

open SmoothConvergence.Examples

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

/-- The unit base ball of the flat line has finite volume for the restricted flat metric at every
time: it is the volume of the ball in the line, whose closure is compact. -/
private theorem flatLine_volume_lt_top (σ : ℝ) :
    riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (baseBall flatLine.metric flatLine.time flatLine.point 1)
      ((ballSolution flatLine.metric flatLine.time flatLine.point 1 (1 ^ 2)
        (pow_pos one_pos 2)).base.metric σ) univ < ⊤ := by
  obtain ⟨α, -, hb⟩ := flatLine_bounds
  rw [ballSolution_metric]
  have hpre : (Subtype.val : baseBall flatLine.metric flatLine.time flatLine.point 1 →
      flatLine.Carrier) ⁻¹' (baseBall flatLine.metric flatLine.time flatLine.point 1 :
        Set flatLine.Carrier) = univ :=
    eq_univ_of_forall fun z => z.2
  let : MeasurableSpace flatLine.Carrier := borel _
  have : BorelSpace flatLine.Carrier := ⟨rfl⟩
  rw [← hpre, Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset
    (flatLine.metric (σ + flatLine.time)) (baseBall flatLine.metric flatLine.time flatLine.point 1)
    (baseBall flatLine.metric flatLine.time flatLine.point 1).isOpen.measurableSet subset_rfl]
  have := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓡 1)
    (M := EuclideanSpace ℝ (Fin 1)) (flatLine.metric (σ + flatLine.time))
  exact (measure_mono subset_closure).trans_lt hb.isCompact_closure.measure_lt_top

/-- **The hypotheses of Lemma U are satisfiable with `a > 0`.** On the static flat line at scale
`1`, with the volume constant `αv` of `flatLine_bounds`, a positive constant `m` is a smooth
nonnegative solution of the conjugate heat equation `-∂_σ u = Δu - Ru` on the base ball over the
window `(-1/3, 1/3)` with slice mass at most `1`. -/
theorem flatLine_density_hyps : ∃ αv : ℝ, 0 < αv ∧ flatLine.Bounds 1 αv ∧ ∃ m : ℝ, 0 < m ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry
        (fun (_ : ℝ) (_ : baseBall flatLine.metric flatLine.time flatLine.point 1) => m))
      (Ioo ((-(1 ^ 2) + 1 ^ 2 / 3) / 2) (1 ^ 2 / 3) ×ˢ univ) ∧
    (∀ σ ∈ Ioo ((-(1 ^ 2) + 1 ^ 2 / 3 : ℝ) / 2) (1 ^ 2 / 3), ∀ x,
      HasDerivAt (fun _ : ℝ => m)
        (-(laplacian (LeviCivita ((ballSolution flatLine.metric flatLine.time flatLine.point 1
            (1 ^ 2) (pow_pos one_pos 2)).base.metric σ))
          ((ballSolution flatLine.metric flatLine.time flatLine.point 1 (1 ^ 2)
            (pow_pos one_pos 2)).base.metric σ)
          (fun _ => m) x -
          metricScalarAt ((ballSolution flatLine.metric flatLine.time flatLine.point 1 (1 ^ 2)
            (pow_pos one_pos 2)).base.metric σ) x * m)) σ) ∧
    ∀ σ : ℝ, ∫⁻ _x, ENNReal.ofReal m
        ∂riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
          (baseBall flatLine.metric flatLine.time flatLine.point 1)
          ((ballSolution flatLine.metric flatLine.time flatLine.point 1 (1 ^ 2)
            (pow_pos one_pos 2)).base.metric σ) ≤
        ENNReal.ofReal 1 := by
  obtain ⟨αv, hαv, hb⟩ := flatLine_bounds
  -- the volume of the base ball does not depend on the time (the flow is static)
  set V := riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
    (baseBall flatLine.metric flatLine.time flatLine.point 1)
    ((ballSolution flatLine.metric flatLine.time flatLine.point 1 (1 ^ 2)
      (pow_pos one_pos 2)).base.metric 0) univ
  have hVσ : ∀ σ, riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (baseBall flatLine.metric flatLine.time flatLine.point 1)
      ((ballSolution flatLine.metric flatLine.time flatLine.point 1 (1 ^ 2)
        (pow_pos one_pos 2)).base.metric σ) univ = V := fun _ => rfl
  have hVt : V ≠ ⊤ := (flatLine_volume_lt_top 0).ne
  refine ⟨αv, hαv, hb, (V.toReal + 1)⁻¹, by positivity, contMDiffOn_const,
    fun σ _ x => ?_, fun σ => ?_⟩
  · rw [laplacian_const, metricScalarAt_eq_zero_of_finrank_le_one _ (by simp) x]
    simpa using hasDerivAt_const σ (V.toReal + 1)⁻¹
  · rw [lintegral_const, hVσ]
    calc ENNReal.ofReal (V.toReal + 1)⁻¹ * V
        = ENNReal.ofReal ((V.toReal + 1)⁻¹ * V.toReal) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hVt]
      _ ≤ ENNReal.ofReal 1 := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [inv_mul_le_iff₀ (by positivity)]
          linarith

/-- **Lemma U applied on the flat line.** For the volume constant `αv` and the constant density `m`
of `flatLine_density_hyps`, every hypothesis of `ChartFlow.densityModulus_densityRadius` is
discharged in dimension `1` (the contradiction branch of `ChartFlow.exists_densityModulus`), at the
named radius `densityRadius 1 1 αv m`. The conclusion is immediate for a constant density; the
example checks that the hypotheses are jointly satisfiable with `a = m > 0`. -/
example : ∃ αv : ℝ, 0 < αv ∧ ∃ m : ℝ, 0 < m ∧
    ∀ x : baseBall flatLine.metric flatLine.time flatLine.point 1,
      riemannianEDistOf ((ballSolution flatLine.metric flatLine.time flatLine.point 1 (1 ^ 2)
          (pow_pos one_pos 2)).base.metric 0)
          (baseBallCenter flatLine.metric flatLine.time flatLine.point one_pos) x <
        ENNReal.ofReal (ChartFlow.densityRadius.{0} 1 1 αv m) →
      m / 2 ≤ m := by
  obtain ⟨αv, hαv, hb, m, hm, hu, hd, hmass⟩ := flatLine_density_hyps
  refine ⟨αv, hαv, m, hm, fun x hx => ?_⟩
  exact ChartFlow.densityModulus_densityRadius.{0} 1 one_pos hαv hm flatLine hb
    (fun _ _ => m) hu hd (fun _ _ _ => hm.le) (fun σ _ => hmass σ) le_rfl x hx

end Bamler.MetricFlow.SmoothConvergence.RStarDensityExamples

end
