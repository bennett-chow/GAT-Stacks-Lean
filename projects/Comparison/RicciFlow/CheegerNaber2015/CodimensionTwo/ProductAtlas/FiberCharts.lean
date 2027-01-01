import RicciFlow.CheegerNaber2015.CodimensionTwo.ProductAtlas.RecenteredFiber
import RicciFlow.CheegerNaber2015.CodimensionTwo.LimitCoordinates.Realization
import RicciFlow.CheegerNaber2015.AlmostSplitting.HarmonicChartFiber

/-! The product blowup carries genuine Ricci-flat harmonic limit metrics at every point. -/
noncomputable section
open Manifold Set Metric Filter WithLp
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Curvature Tensor0SBundle Tensor.Coordinates
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

variable {n k : ℕ} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]

/-- The chart at the ambient point is realized by the actual source harmonic charts along
boundedly displaced exact zeros, with elliptic regularity and weak Ricci on one subsequence. -/
def HasExactFiberCoefficientChartAt {r m L s a : ℝ} (hsr : s ≤ r)
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (o : ∀ i, M i) (u : ∀ i, M i → Euc k)
    {Z : Type*} [MetricSpace Z] (z : Z) : Prop :=
  letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ x : ∀ i, M (σ i),
    (∀ i, u (σ i) (x i) = 0) ∧ (∃ B : ℝ, ∀ i, dist (x i) (o (σ i)) < B) ∧
    TendstoPointedGromovHausdorff (fun i => M (σ i)) x z ∧
    ∃ (φ : ∀ i, OpenPartialHomeomorph (Euc n) (M (σ i)))
      (h : ∀ i, IsEllipticChart (g (σ i)) m L (x i) r (φ i))
      (τ : ℕ → ℕ) (G : C(coordinateBall n r, MetricCoefficients n)),
      IsHolderChartLimit h τ G ∧ IsWeaklyRicciFlat G ∧
      Nonempty (MetricCoefficientChart G hsr z (a * m))

/-- Euclidean translation of the metric product and the propagation of genuine source
zeros carry the harmonic-chart limit to every point. Bounded Ricci tending to zero and
uniform elliptic charts are only needed on bounded balls and exact source zeros, respectively. -/
theorem hasExactFiberCoefficientChartAt_everywhere [NeZero (Module.finrank ℝ (Euc n))]
    {r m L s a : ℝ} (hr : r ≤ 1) (ha : 0 < a) (has : a < s) (hsr : s < r)
    (hm : 0 < m) (hL : 0 ≤ L) (hmargin : L * a < s * m / 3)
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (o : ∀ i, M i) (u : ∀ i, M i → Euc k)
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [PreconnectedSpace Y]
    {Z : Type*} [MetricSpace Z] [ProperSpace Z] (p : Z) (v : Z → Euc k)
    (e : Z ≃ᵢ WithLp 2 (Euc k × Y)) (y₀ : Y) (he : e p = toLp 2 (0, y₀))
    (hv : ∀ z, (e z).fst = v z) (hb : ∀ i, u i (o i) = 0)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorffWithCoordinates M o p u v →
    (∀ B : ℝ, ∀ᶠ i in atTop, ContinuousOn (u i) (ball (o i) B)) →
    (∀ B : ℝ, ∀ᶠ i in atTop, ∀ x ∈ ball (o i) B, u i x = 0 → HasEllipticChart (g i) m L x r) →
    (∀ B : ℝ, ∀ᶠ i in atTop, ∀ x ∈ ball (o i) B,
      Real.sqrt (normSq0S (g i) x 2 (metricRicciAt (g i) x)) ≤ η i) →
    ∀ z : Z, HasExactFiberCoefficientChartAt (m := m) (L := L) (a := a) hsr.le g o u z := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim hu hcharts hRic z
  have hr₀ : 0 < r := (ha.trans has).trans hsr
  have hcharts' (B : ℝ) : ∀ᶠ i in atTop, ∀ x ∈ ball (o i) B, u i x = 0 →
      AdmitsEuclideanMetricChart n x (r / 2) r (r / 2 * m) (Real.toNNReal (max L (4 / m))) := by
    filter_upwards [hcharts B] with i hi
    intro x hx hz
    obtain ⟨φ, H⟩ := hi x hx hz
    exact H.chart.admitsEuclideanMetricChart H.ellipticity
  obtain ⟨σ, hσ, x, hx, ⟨B, hB⟩, hpoint⟩ := hlim.exists_recentered_exact_zeros_at_every_point
    e y₀ he hv hb (by linarith : r / 2 < r) hr₀ (by positivity) hu hcharts' z
  let D := B + L * r + 1
  obtain ⟨ψ, hψ, hgood⟩ := extraction_forall_of_eventually fun _ : ℕ =>
    hσ.tendsto_atTop.eventually ((hcharts B).and (hRic D))
  let μ (i : ℕ) := σ (ψ i)
  let b (i : ℕ) := x (ψ i)
  choose φ hφ using fun i => (hgood i).1 (b i) (hB (ψ i)) (hx (ψ i))
  have hR (i : ℕ) (q : coordinateBall n r) :
      Real.sqrt (normSq0S (g (μ i)) (φ i q) 2 (metricRicciAt (g (μ i)) (φ i q))) ≤ η (μ i) := by
    apply (hgood i).2
    have h₀ : (0 : Euc n) ∈ ball 0 r := mem_ball_self hr₀
    have hd := (hφ i).chart.edist_map_le (hφ i).ellipticity q.property h₀
    rw [(hφ i).chart.center] at hd
    change edist (φ i q) (b i) ≤ ENNReal.ofReal L * edist (q : Euc n) 0 at hd
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top _ _)) hd
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL, ← dist_edist, ← dist_edist] at hh
    change dist (φ i q) (o (μ i)) < B + L * r + 1
    have hq : dist (q : Euc n) 0 < r := q.property
    linarith [dist_triangle (φ i q) (b i) (o (μ i)), hB (ψ i),
      mul_le_mul_of_nonneg_left hq.le hL]
  have hpoint' := hpoint.comp hψ.tendsto_atTop
  have hμ : StrictMono μ := hσ.comp hψ
  obtain ⟨τ, G, H, HW, HC⟩ := exists_weaklyRicciFlat_holder_metricCoefficientChart
    hr hφ (hη.comp hμ.tendsto_atTop) hR ha has hsr hmargin z hpoint'
  exact ⟨μ, hμ, b, fun i => hx (ψ i), ⟨B, fun i => hB (ψ i)⟩, hpoint', φ, hφ, τ, G, H, HW, HC⟩

end DifferentialGeometry.HarmonicRadius
