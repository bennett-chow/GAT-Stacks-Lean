/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.StaticCurvatureJetConvergence
import RicciFlow.VolumeDichotomy.CanonicalMovingBallMoment
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricConvergence

/-! # Passing curvature mass on moving comparison sets through smooth metric limits -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The extended curvature integral on the part of a comparison chart that lands in the
source estimate region. No boundary regularity or finiteness is needed in this definition. -/
def comparisonSetCurvatureMass (h : SmoothRiemannianMetric I M) (U : Set M) (ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in U, ENNReal.ofReal (riemannNorm h x ^ (2-ε)) ∂riemannianVolumeMeasure I M h

private theorem curvature_density_tendsto (R h : SmoothRiemannianMetric I M)
    (G : ℕ → SmoothRiemannianMetric I M) (hconv : MetricCInfConvergenceOnCompacts G h R)
    (x : M) (ε : ℝ) (hε : ε < 1) :
    Tendsto (fun j => ENNReal.ofReal (riemannianVolumeDensity h (G j) x) *
      ENNReal.ofReal (riemannNorm (G j) x ^ (2-ε))) atTop
      (𝓝 (ENNReal.ofReal (riemannNorm h x ^ (2-ε)))) := by
  have hzero : Tendsto (fun j => metricDerivNorm 0 (G j) h R x) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro δ hδ
    obtain ⟨N,hN⟩ := hconv {x} isCompact_singleton 0 δ hδ
    refine ⟨N,fun j hj => ?_⟩
    have h0 : 0 ≤ metricDerivNorm 0 (G j) h R x := Real.sqrt_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    exact (derivNorm_le_sup isCompact_singleton (le_refl 0) _ _ R (mem_singleton x)).trans_lt
      (hN j hj)
  have hv := tendsto_riemannianVolumeDensity_of_metricDerivNorm G h R x hzero
  have hc := curvDerivNorm_tendsto_of_metricCInf R h G hconv 0 x
  have heq (m : SmoothRiemannianMetric I M) : curvDerivNorm 0 m x = riemannNorm m x := by
    rw [curvDerivNorm,curvDerivNormSq,curvCovDeriv_normSq_eq]
    rfl
  simp only [heq] at hc
  have hp := hc.rpow_const (Or.inr (by linarith : 0 ≤ 2-ε))
  have hh := (ENNReal.continuous_ofReal.tendsto _).comp (hv.mul hp)
  simpa only [Function.comp_def,one_mul,
    ENNReal.ofReal_mul (riemannianVolumeDensity_pos h _ x).le] using hh

/-- Local smooth metric convergence and eventual coverage of each point inside the
ordinary open ball suffice for a lower-semicontinuity inequality. Both curvature and
volume-density convergence are deduced from the metric jets, with no convergence premise
on the boundary of the ball. -/
theorem openBallCurvatureMoment_le_liminf_of_comparison_sets
    (R h : SmoothRiemannianMetric I M) (G : ℕ → SmoothRiemannianMetric I M)
    (hconv : MetricCInfConvergenceOnCompacts G h R) (U : ℕ → Set M) (hU : ∀ j, MeasurableSet (U j))
    (p : M) (r ε : ℝ) (hε : ε < 1)
    (hcap : ∀ x ∈ riemannianBallOf h p r, ∀ᶠ j in atTop, x ∈ U j) :
    ENNReal.ofReal (openBallCurvatureMoment h p r ε) ≤
      liminf (fun j => comparisonSetCurvatureMass (G j) (U j) ε) atTop := by
  classical
  let μ := riemannianVolumeMeasure I M h
  let B := riemannianBallOf h p r
  let v := fun (m : SmoothRiemannianMetric I M) x => ENNReal.ofReal (riemannNorm m x ^ (2-ε))
  let J := fun j x => ENNReal.ofReal (riemannianVolumeDensity h (G j) x)
  let F := fun j => (U j).indicator (fun x => J j x * v (G j) x)
  have hm (m : SmoothRiemannianMetric I M) : Measurable (v m) := by
    have hc := Real.continuous_sqrt.comp (normSq0S_cont m (metricRm04 m))
    exact ENNReal.measurable_ofReal.comp
      (((Real.continuous_rpow_const (by linarith : 0 ≤ 2-ε)).comp hc).measurable)
  have hJ (j : ℕ) : Measurable (J j) := ENNReal.measurable_ofReal.comp
    (riemannianVolumeDensity_contMDiff h (G j)).continuous.measurable
  have hF (j : ℕ) : Measurable (F j) := ((hJ j).mul (hm (G j))).indicator (hU j)
  have hB : MeasurableSet B := (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist h p)
    continuous_const).measurableSet
  have hl (x : M) : B.indicator (v h) x ≤ liminf (fun j => F j x) atTop := by
    by_cases hx : x ∈ B
    · have he : (fun j => F j x) =ᶠ[atTop] fun j => J j x * v (G j) x := by
        filter_upwards [hcap x hx] with j hj
        exact indicator_of_mem hj _
      have ht := (curvature_density_tendsto R h G hconv x ε hε).congr' he.symm
      rw [indicator_of_mem hx, ht.liminf_eq]
    · rw [indicator_of_notMem hx]
      exact bot_le
  have hmass (j : ℕ) : (∫⁻ x, F j x ∂μ) = comparisonSetCurvatureMass (G j) (U j) ε := by
    unfold F comparisonSetCurvatureMass
    rw [lintegral_indicator (hU j), riemannianVolumeMeasure_eq_withDensity h (G j)]
    exact (setLIntegral_withDensity_eq_lintegral_mul₀ (hJ j).aemeasurable
      (hm (G j)).aemeasurable (hU j)).symm
  have htarget : ENNReal.ofReal (openBallCurvatureMoment h p r ε) ≤
      ∫⁻ x, B.indicator (v h) x ∂μ := by
    rw [lintegral_indicator hB]
    by_cases hi : IntegrableOn (fun x => riemannNorm h x ^ (2-ε)) B μ
    · exact (ofReal_integral_eq_lintegral_ofReal hi
        (.of_forall fun _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)).le
    · unfold openBallCurvatureMoment
      rw [integral_undef hi, ENNReal.ofReal_zero]
      exact bot_le
  apply htarget.trans ((lintegral_mono hl).trans _)
  simpa only [hmass] using (lintegral_liminf_le' (μ := μ) (fun j => (hF j).aemeasurable))

end RicciFlow.VolumeDichotomy
