/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.TubeEstimates
import RicciFlow.CheegerNaber2015.RegularityScale.CurvatureIntegral
import DifferentialGeometry.Geometry.Comparison.Volume.HyperbolicGrowth

/-! Section 7.1 with the original volume, geometric radius and curvature on the original ball. -/

noncomputable section

open Manifold Metric MeasureTheory Set
open scoped ENNReal NNReal ContDiff Manifold

namespace DifferentialGeometry

open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
  Integral.Measure

/-- A dimension-only volume upper bound for the radius-two ball under Ric ≥ −(n−1). -/
def radiusTwoVolumeUpper (n : ℕ) : ℝ :=
  ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ) *
    Real.exp ((1 * ((n - 1 : ℕ) : ℝ) + n) * 2)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ProperSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ E] [I.Boundaryless] [ProperSpace M]
  [SigmaCompactSpace M] in
theorem riemannianTube_eq_thickening_of_edist (g : SmoothRiemannianMetric I M)
    (he : ∀ x y : M, edist x y = riemannianEDistOf g x y) (r : ℝ) (S : Set M) :
    riemannianTube g r S = thickening r S := by
  ext x
  rw [mem_thickening_iff_exists_edist_lt]
  change (∃ y ∈ S, riemannianEDistOf g y x < ENNReal.ofReal r) ↔ _
  simp only [← he, edist_comm x]

/-- Equations (7.9)–(7.11) give a finite tube constant depending only on the
stratification constant, the dimension and the exponent. The argument accepts the
genuine harmonic radius (including infinity) or the capped regularity scale. -/
theorem volume_radius_tube_of_codimension_four_stratification
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    (he : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (n : ℕ) (hn : Module.finrank ℝ E = n) (h4 : 4 ≤ n)
    (hRic : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ))) {ε p C : ℝ} (hp : 0 < p)
    (hQ : HasQuantitativeStratumTubeBound (riemannianVolumeMeasure I M g) (riemannianBallOf g o 1)
      n (n - 4) ε (4 - 2 * p) C) (ρ : M → ℝ≥0∞)
    (hreg : ∀ x ∈ riemannianBallOf g o 1, ∀ s : ℝ≥0, 0 < s → s ≤ 1 →
      IsQuantitativelySymmetric ((n - 4) + 1) ε s x → (s : ℝ≥0∞) / 2 < ρ x)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    riemannianVolumeMeasure I M g (riemannianTube g r
      (riemannianBallOf g o 1 ∩ {x | ρ x ≤ ENNReal.ofReal r})) ≤
      ENNReal.ofReal (max C (radiusTwoVolumeUpper n) * (2 : ℝ) ^ (2 * p)) *
        ENNReal.ofReal (r ^ (2 * p)) := by
  subst n
  let n := Module.finrank ℝ E
  let μ := riemannianVolumeMeasure I M g
  have hb (a : M) (t : ℝ) : riemannianBallOf g a t = ball a t := by
    ext y
    change riemannianEDistOf g a y < ENNReal.ofReal t ↔ dist y a < t
    rw [← he, edist_comm, edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]
  have hV : μ (thickening 1 (riemannianBallOf g o 1)) ≤
      ENNReal.ofReal (radiusTwoVolumeUpper n) := by
    have hB := riemannianVolumeMeasure_ball_le_exponential g hg o (q := 1) (R := 2)
      (by norm_num) (by norm_num) (by simpa using hRic)
    have hc : ENNReal.ofReal (radiusTwoVolumeUpper n) =
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ *
          ENNReal.ofReal (Real.exp ((1 * ((n - 1 : ℕ) : ℝ) + n) * 2)) := by
      rw [radiusTwoVolumeUpper, ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hc, hb]
    apply (measure_mono (thickening_ball o 1 1)).trans
    rw [show (1 : ℝ) + 1 = 2 by norm_num, ← hb]
    exact hB
  have hα : (n : ℝ) - (n - 4 : ℕ) - (4 - 2 * p) = 2 * p := by
    rw [Nat.cast_sub h4]; push_cast; ring
  let t : ℝ≥0 := ⟨r, hr.le⟩
  have h := volume_thickening_radius_sublevel_le μ _ n (n - 4) hQ hV
    (hα.symm ▸ (by linarith : 0 ≤ 2 * p)) ρ hreg t hr hr1
  rw [hα] at h
  rw [riemannianTube_eq_thickening_of_edist g he, ENNReal.ofReal_mul']
  · have ht : (t : ℝ≥0∞) = ENNReal.ofReal r := by
      change (t : ℝ≥0∞) = ENNReal.ofReal (t : ℝ)
      rw [ENNReal.ofReal_coe_nnreal]
    have hcoe : (t : ℝ) = r := rfl
    rw [ht, hcoe] at h
    convert! h using 1
  · exact Real.rpow_nonneg (by norm_num) _

/-- The Einstein curvature conclusion (1.9) from the quantitative stratum estimate
at the strictly stronger exponent 2p and the rescaled curvature regularity theorem. -/
theorem average_curvature_of_codimension_four_stratification
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    (he : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (n : ℕ) (hn : Module.finrank ℝ E = n) (h4 : 4 ≤ n)
    (hRic : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ))) {v ε p q C : ℝ}
    (hv : 0 < v) (hvB : v ≤ (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 1))
    (hq : 0 < q) (hqp : q < p) (hC : 0 ≤ C)
    (hQ : HasQuantitativeStratumTubeBound (riemannianVolumeMeasure I M g) (riemannianBallOf g o 1)
      n (n - 4) ε (4 - 2 * p) C)
    (hreg : ∀ x ∈ riemannianBallOf g o 1, ∀ s : ℝ≥0, 0 < s → s ≤ 1 →
      IsQuantitativelySymmetric ((n - 4) + 1) ε s x →
        (s : ℝ≥0∞) / 2 < ENNReal.ofReal (regularityScale g x)) :
    IntegrableOn (fun x => riemannCurvatureNorm g x ^ q)
      (riemannianBallOf g o 1) (riemannianVolumeMeasure I M g) ∧
      (∫ x in riemannianBallOf g o 1, riemannCurvatureNorm g x ^ q ∂riemannianVolumeMeasure I M g) /
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 1) ≤
        1 + (max C (radiusTwoVolumeUpper n) * (2 : ℝ) ^ (2 * p)) * (q / (p - q)) / v := by
  apply average_curvature_unitBall_of_tube_bound g o hq hqp
    (mul_nonneg (hC.trans (le_max_left _ _)) (Real.rpow_nonneg (by norm_num) _)) hv hvB
  intro r hr hr1
  have h := volume_radius_tube_of_codimension_four_stratification g hg o he n hn h4 hRic
    (hq.trans hqp) hQ (fun x => ENNReal.ofReal (regularityScale g x)) hreg hr hr1
  simpa only [ENNReal.ofReal_le_ofReal_iff hr.le] using h

end DifferentialGeometry
