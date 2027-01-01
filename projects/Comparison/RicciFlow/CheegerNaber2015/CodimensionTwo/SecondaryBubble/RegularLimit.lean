import RicciFlow.CheegerNaber2015.CodimensionTwo.SmoothProduct.Realization
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Topology.MetricSpace.PointedRecenter

/-! Smooth, Ricci-flat realization of a limit when all source points have harmonic charts. -/
noncomputable section
open Manifold Set Filter Metric
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open HarmonicRadius Geometry.Curvature Tensor0SBundle
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Uniform positive harmonic coordinate radii on bounded regions and invariant Ricci
tending to zero there turn a proper pointed limit into a genuine complete smooth
Ricci-flat manifold realizing the original limiting distances. The radii and curvature
decay rates can be chosen independently on each bounded region. -/
theorem exists_ricciFlat_structure_of_uniform_chart_radii {n : ℕ}
    [NeZero (Module.finrank ℝ (Euc n))] (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {Z : Type*} [MetricSpace Z] [ProperSpace Z] (b : Z) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M o b →
    (∀ B : ℝ, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ᶠ i in atTop, ∀ x ∈ ball (o i) B,
      HasEllipticChart (g i) (1 / 2) 2 x r) →
    (∀ B : ℝ, ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ i in atTop, ∀ x ∈ ball (o i) B,
      Real.sqrt (normSq0S (g i) x 2 (metricRicciAt (g i) x)) ≤ η i) →
    ∃ (_ : ChartedSpace (Euc n) Z) (_ : IsManifold (𝓡 n) ∞ Z)
      (G : SmoothRiemannianMetric (𝓡 n) Z), RiemannianMetricComplete G ∧
        (∀ z, ricciTensor G z = 0) ∧ ∀ z w, riemannianEDistOf G z w = edist z w := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim hcharts hRic
  have hmodel (z : Z) : ∃ A : RiemannianModelChart n z,
      ∀ q ∈ A.chart.target, ricciTensor A.modelMetric q = 0 := by
    obtain ⟨σ, hσ, x, hx, hpt⟩ := hlim.exists_recentered_subsequence z
    let B := dist z b + 3
    obtain ⟨r, hr, hr1, hc⟩ := hcharts B
    obtain ⟨η, hη, hR⟩ := hRic (B + 2 * r)
    obtain ⟨ρ, hρ, hgood⟩ := extraction_forall_of_eventually fun _ : ℕ =>
      hσ.tendsto_atTop.eventually (hc.and hR)
    let μ := σ ∘ ρ
    let y (i : ℕ) := x (ρ i)
    have hμ : StrictMono μ := hσ.comp hρ
    have hy (i : ℕ) : y i ∈ ball (o (μ i)) B := (hx (ρ i)).trans_lt (by dsimp [B]; linarith)
    choose φ hφ using fun i => (hgood i).1 (y i) (hy i)
    have hroot (i : ℕ) (q : coordinateBall n r) :
        Real.sqrt (normSq0S (g (μ i)) (φ i q) 2 (metricRicciAt (g (μ i)) (φ i q))) ≤ η (μ i) := by
      apply (hgood i).2
      have h₀ : (0 : Euc n) ∈ ball 0 r := mem_ball_self hr
      have hd := (hφ i).chart.edist_map_le (hφ i).ellipticity q.property h₀
      rw [(hφ i).chart.center] at hd
      change edist (φ i q) (y i) ≤ ENNReal.ofReal 2 * edist (q : Euc n) 0 at hd
      have hh := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top _ _)) hd
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
        ← dist_edist, ← dist_edist] at hh
      change dist (φ i q) (o (μ i)) < B + 2 * r
      linarith [dist_triangle (φ i q) (y i) (o (μ i)), mem_ball.mp (hy i),
        show dist (q : Euc n) 0 < r from q.property]
    let s := r / 2
    let a := r / 64
    have hs : 0 < s := half_pos hr
    have hsr : s < r := half_lt_self hr
    have ha : 0 < a := by dsimp [a]; positivity
    obtain ⟨τ, Q, HQ, HW, ⟨C⟩⟩ := exists_weaklyRicciFlat_holder_metricCoefficientChart
      hr1 hφ (hη.comp hμ.tendsto_atTop) hroot ha (by dsimp [a,s]; linarith)
      hsr (by dsimp [a,s]; linarith) z (hpt.comp hρ.tendsto_atTop)
    have hQ := HQ.smooth_covariant (hη.comp (hμ.comp HQ.strictMono).tendsto_atTop)
      (fun i => hroot (τ i))
    obtain ⟨A, _, hA⟩ := C.exists_ricciFlat_modelChart hs hsr (by norm_num : 0 < (1/2 : ℝ))
      HQ.symmetric (fun q v => (HQ.elliptic q v).1) hQ HW
    exact ⟨A, hA⟩
  choose A hA using hmodel
  have hgeo := exists_geodesic_of_complete_riemannian_pointed_limit M g hg o b hlim
  let := riemannianModelChartedSpace A
  let := riemannianModelChartedSpace_isManifold A
  obtain ⟨G, hG, hRicG, hd⟩ := exists_complete_ricciFlat_metric_of_model_charts A hA hgeo
  exact ⟨inferInstance, inferInstance, G, hG, hRicG, hd⟩

end DifferentialGeometry
