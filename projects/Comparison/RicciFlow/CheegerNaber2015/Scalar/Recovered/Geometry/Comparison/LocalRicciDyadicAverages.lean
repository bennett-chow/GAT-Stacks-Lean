/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalFiniteAverageDifference
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalFiniteAverageRate
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Measure.RiemannianFiniteMeanLimit
import Mathlib.Analysis.SpecificLimits.Basic
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Convex.FiniteMeanDifference
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Convex.FiniteBallAverageL2
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalRicciUniformOverlap

/-! Actual finite averaging operators with local Ricci L2 and pointwise bounds. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Metric Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local Ricci geometry constructs a sequence of actual finite averaging
operators with quadratic L2 error, pointwise gradient-controlled increments,
and pointwise convergence to the same original smooth scalar function. -/
theorem exists_local_ricci_dyadic_average_sequence
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1 / 30)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    let R := fun j : ℕ => r₀ * (1 / (2 : ℝ)) ^ j
    ∃ s : ℕ → Finset M,
    let a := fun j x => (s j).centerMass
      (fun z => max 0 (2 * R j - (riemannianEDistOf g x z).toReal))
      (fun z => ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g z (2 * R j)])
    (∀ j, (s j : Set M) ⊆ riemannianClosedBallOf g o (1 / 2) ∧
      (∀ x ∈ riemannianClosedBallOf g o (1 / 2), ∃ z ∈ s j,
        riemannianEDistOf g x z ≤ ENNReal.ofReal (R j)) ∧
      ContinuousOn (a j) (riemannianClosedBallOf g o (1 / 2))) ∧
    (∀ j, (∫⁻ x in riemannianClosedBallOf g o (1 / 2), ‖f x - a j x‖ₑ ^ 2
      ∂riemannianVolumeMeasure I M g) ≤
      ENNReal.ofReal (32 * 2 ^ (Module.finrank ℝ E - 1) *
        Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) *
        localRicciEnlargedOverlap (Module.finrank ℝ E) 6 * (R j) ^ 2) *
        ∫⁻ y in riemannianBallOf g o 1,
          ENNReal.ofReal (g.inner y (Geometry.Operator.gradFun g f y)
            (Geometry.Operator.gradFun g f y)) ∂riemannianVolumeMeasure I M g) ∧
    (∀ x ∈ riemannianClosedBallOf g o (1 / 2), Tendsto (fun j => a j x) atTop (𝓝 (f x))) ∧
    ∀ j x, x ∈ riemannianClosedBallOf g o (1 / 2) → |a j x - a (j + 1) x| ≤
      10 * (Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * 8 ^ Module.finrank ℝ E) *
        Analysis.localRicciPoincareBound (Module.finrank ℝ E) * R j *
          Real.sqrt ((Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) /
            (15 * R j) ^ Module.finrank ℝ E) *
            (∫ y in riemannianBallOf g o 1, Geometry.Operator.normGradSqFun g f y
              ∂riemannianVolumeMeasure I M g) /
            (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (1 / 2))) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let R := fun j : ℕ => r₀ * (1 / (2 : ℝ)) ^ j
  have hR (j : ℕ) : 0 < R j := mul_pos hr₀ (pow_pos (by norm_num) j)
  have hRle (j : ℕ) : R j ≤ r₀ :=
    mul_le_of_le_one_right hr₀.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hR1 (j : ℕ) : R j ≤ 1 / 30 := (hRle j).trans hr₀1
  have hR12 (j : ℕ) : R j ≤ 1 / 12 := (hR1 j).trans (by norm_num)
  have hRs (j : ℕ) : R (j + 1) = R j / 2 := by dsimp only [R]; rw [pow_succ]; ring
  have ht : Tendsto R atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)) :
      Tendsto (fun j : ℕ => r₀ * (1 / (2 : ℝ)) ^ j) atTop (𝓝 (r₀ * 0)))
  have hex (j : ℕ) := exists_local_ricci_finite_average_quadratic_rate
    g hg hn o (hR j) (hR12 j) hRic (hf.of_le (by simp))
  choose s hs hc hcont herr using hex
  refine ⟨s, fun j => ⟨hs j, hc j, hcont j⟩, herr, ?_, ?_⟩
  · exact tendsto_riemannian_finite_ball_averages g hg o hf.continuous.continuousOn
      hR hR12 ht s hs hc
  · intro j x hx
    have hct : ∀ y ∈ riemannianClosedBallOf g o (1 / 2), ∃ z ∈ s (j + 1),
        riemannianEDistOf g y z ≤ ENNReal.ofReal (R j / 2) := by
      simpa only [hRs] using hc (j + 1)
    have hh := abs_ricci_finite_average_dyadic_difference_le_gradient_L2
      g hg hn o (hR j) (hR1 j) hRic hf.contMDiffOn (s j) (s (j + 1)) (hs j) (hc j) hct x hx
    have hRs' : 2 * (r₀ * (1 / (2 : ℝ)) ^ (j + 1)) = r₀ * (1 / (2 : ℝ)) ^ j := by
      rw [pow_succ]
      ring
    simpa only [hRs'] using! hh
end DifferentialGeometry
