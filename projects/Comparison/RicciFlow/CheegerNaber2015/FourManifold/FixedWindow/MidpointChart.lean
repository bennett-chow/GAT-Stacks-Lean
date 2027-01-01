import RicciFlow.CheegerNaber2015.FourManifold.FixedWindow.EuclideanOpposite
import RicciFlow.CheegerNaber2015.CodimensionTwo.LocalRegularity.InteriorCharts
import RicciFlow.CheegerNaber2015.HarmonicRadius.Similarity

/-! # Uniform four-dimensional harmonic charts at interior points of almost minimizing segments -/
noncomputable section
open Set Metric Manifold MeasureTheory GromovHausdorff
open scoped ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Integral.Measure Geometry.Curvature Tensor0SBundle
  HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- Almost-interior points of long minimizing segments in a four-manifold with bounded Ricci
and unit-ball noncollapse have original elliptic harmonic charts of a uniform positive radius. -/
theorem exists_uniform_chart_of_small_triangle_excess {v D : ℝ} (hv : 0 < v) (hD : 0 < D) :
    ∃ η > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
      (_hg : RiemannianMetricComplete g) (p a b : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      let d := fun x y => (riemannianEDistOf g x y).toReal
      D ≤ d a p → D ≤ d b p → d a p + d b p - d a b ≤ η → HasEllipticChart g (1 / 2) 2 p r := by
  obtain ⟨δ,hδ,t,ht,_,H⟩ := exists_uniform_interior_chart_radius_of_euclidean_ball.{0}
    (by decide : 2 ≤ 4) 3
  let ε := min δ (1/100)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  obtain ⟨B,hB,hgood⟩ := exists_uniform_round_quotient_scale hv hD hε
  refine ⟨B/4, by positivity, B*t, mul_pos hB ht, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p a b hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  let := Manifold.metrizableSpace (𝓡 4) M
  let := g.toPseudoMetricSpace
  let d : MetricSpace M := .ofT0PseudoMetricSpace M
  intro hvol d₀ ha hb hex
  have hp : p ∈ riemannianBallOf g p 1 := by
    change edist p p < ENNReal.ofReal 1
    simp
  obtain ⟨s,hs,hBs,hsD,hs₁,Q,hQ⟩ := hgood M g hg hRic p hvol p hp
  let G := scaleMetric (s⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hs)) g
  have hG : RiemannianMetricComplete G := hg.scaleMetric _ _
  let d' : MetricSpace M := by
    let := G.toPseudoMetricSpace
    exact .ofT0PseudoMetricSpace M
  have hscale (y z : M) : d₀ y z = s * @dist _ d'.toDist y z := by
    change (riemannianEDistOf g y z).toReal = s * (riemannianEDistOf G y z).toReal
    dsimp only [G]
    rw [edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr hs.le), ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  rw [hscale] at ha hb
  simp only [hscale] at hex
  have ha' : 1 ≤ @dist _ d'.toDist a p := by nlinarith
  have hb' : 1 ≤ @dist _ d'.toDist b p := by nlinarith
  have he' : @dist _ d'.toDist a p + @dist _ d'.toDist b p - @dist _ d'.toDist a b ≤ 1/4 := by
    nlinarith
  have heuc := ghDistClosedBalls_euclidean_of_quotient_and_opposite G hG p a b Q
    (min_le_right ..) hQ ha' hb' he'
  have hRG (y : M) : Real.sqrt (normSq0S G y 2 (metricRicciAt G y)) ≤ 3 := by
    dsimp only [G]
    rw [metricRicci_norm_scale]
    simpa only [inv_pow, inv_inv] using (mul_le_mul_of_nonneg_left (hRic y) (sq_nonneg s)).trans
      (mul_le_of_le_one_left (by norm_num : (0:ℝ) ≤ 3) (pow_le_one₀ hs.le hs₁))
  have hch := H M G hG p hRG (heuc.trans_le (min_le_left ..)) p
    (@mem_closedBall_self _ d'.toPseudoMetricSpace p _ (by norm_num))
  have hch' := hch.scaleMetric s hs
  have hcancel : scaleMetric (s ^ 2) (sq_pos_of_pos hs) G = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro y u w
    simp only [G, scaleMetric_inner]
    field_simp
  rw [hcancel] at hch'
  obtain ⟨φ,hφ⟩ := hch'
  exact ⟨φ,hφ.mono (mul_pos hB ht) (mul_le_mul_of_nonneg_right hBs ht.le)⟩

end DifferentialGeometry.FourManifold
