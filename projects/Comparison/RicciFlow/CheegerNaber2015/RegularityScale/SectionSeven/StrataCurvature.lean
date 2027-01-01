/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.SectionSeven.CurvatureTheorem
import RicciFlow.CheegerNaber2015.Stratification.Curvature

/-! # The two-sided Ricci curvature moment in (1.9) from quantitative stratification -/

noncomputable section
open Bundle Manifold Set MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Curvature Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Tensor0SBundle Integral.Measure HarmonicRadius
  RegularityScale

section Printed
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M]
    [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Under the published entrywise bounds, n<1000 supplies explicit ellipticity
and the only analytic input here is the tube estimate for the unmodified radius. -/
theorem average_curvature_of_printed_harmonic_radius_tubes
    (hn : 2 ≤ n) (hd : n < 1000) (g : SmoothRiemannianMetric (𝓡 n) M)
    (hg : RiemannianMetricComplete g)
    (hRic : ∀ y, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ (n : ℝ) - 1)
    (o : M) {p q A v : ℝ} (hq : 0 < q) (hq2 : q ≤ 2) (hqp : q < p) (hA : 0 ≤ A) (hv : 0 < v)
    (hV : v ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g o 1))
    (hT : ∀ r : ℝ, 0 < r → r ≤ 1 → riemannianVolumeMeasure (𝓡 n) M g
      (riemannianTube g r (riemannianBallOf g o 1 ∩ {x | harmonicRadius g x ≤ ENNReal.ofReal r})) ≤
        ENNReal.ofReal A * ENNReal.ofReal (r ^ (2 * p))) :
    IntegrableOn (fun x => riemannCurvatureNorm g x ^ q) (riemannianBallOf g o 1)
        (riemannianVolumeMeasure (𝓡 n) M g) ∧
      (∫ x in riemannianBallOf g o 1, riemannCurvatureNorm g x ^ q
        ∂riemannianVolumeMeasure (𝓡 n) M g) /
          (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g o 1) ≤
            curvatureBoundFromTubes n (Real.sqrt (1 - (n : ℝ) / 1000))
              (Real.sqrt (1 + (n : ℝ) / 1000)) p q A v := by
  have hm : 0 < Real.sqrt (1 - (n : ℝ) / 1000) := by
    apply Real.sqrt_pos.mpr
    have hdim : (n : ℝ) < 1000 := by exact_mod_cast hd
    linarith
  apply average_curvature_of_elliptic_harmonic_radius_tubes hn g hg hRic o hm hq hq2 hqp hA hv hV
  simpa only [ellipticHarmonicRadius_eq_of_dim_lt g hd] using hT

end Printed

section IntrinsicMetric
variable {n : ℕ} {M : Type*} [MetricSpace M] [ProperSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M]
    [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The (1.9) integral from just the (n−4)-stratum estimate of Theorem 7.4
and the rescaled harmonic-radius conclusion of Theorem 6.1.
The curvature hypothesis is the original two-sided Ricci bound. -/
theorem average_curvature_of_quantitative_strata_and_harmonic_radius
    (h4 : 4 ≤ n) (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g)
    (he : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (hRic : ∀ y, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ (n : ℝ) - 1)
    (o : M) {m L p q v ε C : ℝ} (hm : 0 < m) (hv : 0 < v)
    (hV : v ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g o 1))
    (hq : 0 < q) (hq2 : q < 2) (hqp : q < p) (hC : 0 ≤ C)
    (hQ : HasQuantitativeStratumTubeBound (riemannianVolumeMeasure (𝓡 n) M g)
      (riemannianBallOf g o 1) n (n - 4) ε (4 - 2 * p) C)
    (hreg : ∀ x ∈ riemannianBallOf g o 1, ∀ s : ℝ≥0, 0 < s → s ≤ 1 →
      IsQuantitativelySymmetric ((n - 4) + 1) ε s x →
        (s : ℝ≥0∞) / 2 < ellipticHarmonicRadius g m L x) :
    IntegrableOn (fun x => riemannCurvatureNorm g x ^ q) (riemannianBallOf g o 1)
        (riemannianVolumeMeasure (𝓡 n) M g) ∧
      (∫ x in riemannianBallOf g o 1, riemannCurvatureNorm g x ^ q
        ∂riemannianVolumeMeasure (𝓡 n) M g) /
          (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g o 1) ≤
            curvatureBoundFromTubes n m L p q (max C (radiusTwoVolumeUpper n) * 2 ^ (2 * p)) v := by
  have hdim : Module.finrank ℝ (Coordinates n) = n := finrank_euclideanSpace_fin
  let : NeZero (Module.finrank ℝ (Coordinates n)) := ⟨by omega⟩
  have hRic' : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    exact fun x v => ricciLower_of_hilbertSchmidt_bound g hRic x (mem_univ x) v
  apply average_curvature_of_elliptic_harmonic_radius_tubes (by omega) g hg hRic o hm hq hq2.le hqp
    (mul_nonneg (hC.trans (le_max_left _ _)) (Real.rpow_nonneg (by norm_num) _)) hv hV
  exact fun _ hr hr1 => volume_radius_tube_of_codimension_four_stratification g hg o he n hdim h4
    hRic' (hq.trans hqp) hQ (ellipticHarmonicRadius g m L) hreg hr hr1

end IntrinsicMetric
end DifferentialGeometry
