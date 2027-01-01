/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.EffectiveRegularity.LowDimension.GoodRadius
import RicciFlow.CheegerNaber2015.EffectiveRegularity.LowDimension.BasedCone
import RicciFlow.CheegerNaber2015.CodimensionTwo.LocalRegularity.InteriorCharts

/-! A uniform harmonic coordinate scale at every point of a noncollapsed two- or three-ball. -/
noncomputable section
open Manifold Metric MeasureTheory Set
open scoped ContDiff Manifold ENNReal NNReal
namespace DifferentialGeometry
open HarmonicRadius Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Curvature Tensor0SBundle Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- In dimensions two and three no exceptional points are needed for a positive
dimension- and volume-dependent harmonic radius on the unit observation ball. -/
theorem exists_uniform_harmonic_chart_low_dimension {n : ℕ} (hn : 2 ≤ n) (hn₃ : n ≤ 3)
    {v : ℝ} (hv : 0 < v) : ∃ r > 0, r ≤ 1 ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ ((n - 1 : ℕ) : ℝ)) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 1) →
      ∀ x ∈ riemannianBallOf g p 1, HasEllipticChart g (1 / 2) 2 x r := by
  let A := Real.exp (-2 * (n - 1 : ℕ)) / 4 ^ n
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨a, ha, r, hr, hr₁, H⟩ := exists_uniform_interior_chart_radius_of_euclidean_ball.{0}
    hn ((n - 1 : ℕ) : ℝ)
  obtain ⟨ε, hε, heuc⟩ := exists_euclidean_closedBall_tolerance_of_low_dimensional_based_cone
    hn hn₃ (mul_pos hA hv) ha
  obtain ⟨b, hb, hgood⟩ := exists_uniform_lower_bound_for_conical_scale.{0} (by omega : 0 < n) hv hε
  let R : ℝ := min 1 ((b : ℝ) / 2 * r)
  have hR : 0 < R := lt_min zero_lt_one (mul_pos (half_pos hb) hr)
  refine ⟨R, hR, min_le_left .., ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvB x hx
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let := Manifold.metrizableSpace (𝓡 n) M
  let := g.toPseudoMetricSpace
  let d : MetricSpace M := .ofT0PseudoMetricSpace M
  let hproper : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  have hlow := ricciBoundedBelow_of_metricRicci_norm_le g _ hRic
  obtain ⟨s, hbs, hs1, hsym⟩ := hgood M g hg hlow p hvB x hx
  have hs := hb.trans_le hbs
  have hvol : ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g p 1) :=
    (ENNReal.ofReal_le_ofReal hvB).trans ENNReal.ofReal_toReal_le
  let t := (s : ℝ) / 2
  have ht : 0 < t := half_pos hs
  have hs₁ : (s : ℝ) ≤ 1 := hs1
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  let G := scaleMetric (t⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr ht)) g
  have hG : RiemannianMetricComplete G := hg.scaleMetric _ _
  let d' : MetricSpace M := by
    let := G.toPseudoMetricSpace
    exact .ofT0PseudoMetricSpace M
  have hdist (y z : M) : @dist _ d.toDist y z = t * @dist _ d'.toDist y z := by
    change (riemannianEDistOf g y z).toReal = t * (riemannianEDistOf G y z).toReal
    dsimp only [G]
    rw [edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr ht.le), ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  have hs' : @HasBasedConeChart M d' 0 ε 2 x := by
    exact @HasBasedConeChart.map_similarity M M d d' 0 x ε s 2 hsym _ (inv_pos.mpr ht)
      (Equiv.refl M)
      (fun y z => by change @dist _ d'.toDist y z = t⁻¹ * @dist _ d.toDist y z
                     rw [hdist y z, inv_mul_cancel_left₀ ht.ne']) (by
        change (2 : ℝ) = t⁻¹ * s
        dsimp [t]; field_simp)
  have hV := rescaled_volume_ball_lower_of_moving_center g hg p hvol
    (by simpa only [finrank_euclideanSpace_fin] using hlow) hx ht zero_lt_one
    (by linarith : t * 1 ≤ 2)
  have hVG : ENNReal.ofReal (A * v) ≤
      riemannianVolumeMeasure (𝓡 n) M G (riemannianBallOf G x 1) := by
    simpa only [finrank_euclideanSpace_fin, movingCenterVolumeConstant, ENNReal.ofReal_one,
      one_pow, mul_one, ENNReal.ofReal_mul hA.le, A] using hV
  have hRG (y : M) : Real.sqrt (normSq0S G y 2 (metricRicciAt G y)) ≤ ((n - 1 : ℕ) : ℝ) := by
    dsimp only [G]
    rw [metricRicci_norm_scale]
    simpa only [inv_pow, inv_inv] using (mul_le_mul_of_nonneg_left (hRic y) (sq_nonneg t)).trans
      (mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht.le ht1))
  have hch := H M G hG x hRG (heuc M G hG x hRG hVG hs') x
    (@mem_closedBall_self _ d'.toPseudoMetricSpace x _ (by norm_num))
  have hb' := hch.scaleMetric t ht
  have hcancel : scaleMetric (t ^ 2) (sq_pos_of_pos ht) G = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro y u w
    simp only [G, scaleMetric_inner]
    field_simp
  rw [hcancel] at hb'
  obtain ⟨φ, hφ⟩ := hb'
  exact ⟨φ, hφ.mono hR ((min_le_right ..).trans (by
    apply mul_le_mul_of_nonneg_right _ hr.le
    exact div_le_div_of_nonneg_right (show (b : ℝ) ≤ s from hbs) (by norm_num)))⟩

end DifferentialGeometry
