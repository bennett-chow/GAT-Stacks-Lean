import RicciFlow.CheegerNaber2015.CodimensionTwo.SecondaryBubble.SmallRadii

/-! A loss of regularity near a primary Euclidean limit forces a uniformly regular
secondary Euclidean limit, still normalized to harmonic radius one. -/
noncomputable section
open Manifold Metric Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Curvature
  Tensor0SBundle HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

theorem riemannianBallOf_eq_toPseudoMetricSpace_ball {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Euc n) X] [IsManifold (𝓡 n) ∞ X] [T2Space X] [SigmaCompactSpace X]
    [ConnectedSpace X] (g : SmoothRiemannianMetric (𝓡 n) X) (p : X) (r : ℝ) :
    letI := Manifold.metrizableSpace (𝓡 n) X
    letI := g.toPseudoMetricSpace
    riemannianBallOf g p r = ball p r := by
  let := Manifold.metrizableSpace (𝓡 n) X
  let := g.toPseudoMetricSpace
  ext x; change edist p x < ENNReal.ofReal r ↔ dist x p < r
  rw [edist_comm, edist_lt_ofReal]

/-- Unrestricted point picking and sharp volume rigidity at a shrinking sequence of
original harmonic radii give a uniformly regular secondary Euclidean blowup. The
scale and the subsequently selected original points and manifolds are retained. -/
theorem IsEuclideanUnitHarmonicRadiusLimit.exists_secondary_of_shrinking_radii
    {n : ℕ} (hn : 2 ≤ n) (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (p q : ∀ i, M i)
    (H : IsEuclideanUnitHarmonicRadiusLimit g p) {B : ℝ}
    (hq : ∀ i, q i ∈ riemannianBallOf (g i) (p i) B) {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hw : ∀ i, ellipticHarmonicRadius (g i) (1 / 2) 2 (q i) = ENNReal.ofReal (h i)) :
    ∃ (ψ : ℕ → ℕ) (x : ∀ i, M (ψ i)) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i),
      StrictMono ψ ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ i, x i ∈ riemannianBallOf (g (ψ i)) (q (ψ i)) (1 / 2)) ∧
      let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g (ψ i))
      IsEuclideanUnitHarmonicRadiusLimit g' x ∧ ∀ R : ℝ,
        ∀ᶠ i in atTop, ∀ y ∈ riemannianBallOf (g' i) (x i) R,
          HasEllipticChart (g' i) (1 / 2) 2 y (1 / 2) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  obtain ⟨κ, hκ, hRic⟩ := H.ricciLower
  obtain ⟨x, t, ht, hx, _, ht0, hone, hcharts⟩ :=
    exists_normalized_centers_with_uniform_chart_radii hn M g H.complete q hRic hh hw
  have hqdist (i : ℕ) : dist (q i) (p i) < B := by
    simpa only [riemannianBallOf_eq_toPseudoMetricSpace_ball, mem_ball] using hq i
  have hxD : ∀ᶠ i in atTop, dist (x i) (p i) ≤ B + 1 := Eventually.of_forall fun i => by
    have hxq : dist (x i) (q i) < 1 / 2 := by
      simpa only [riemannianBallOf_eq_toPseudoMetricSpace_ball, mem_ball] using hx i
    linarith [dist_triangle (x i) (q i) (p i), hqdist i]
  obtain ⟨η, hη, hcurv⟩ := H.localRicci (B + 2)
  have hbound : ∀ᶠ i in atTop, ∀ z ∈ riemannianBallOf (g i) (q i) 2,
      Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ 1 := by
    filter_upwards [hcurv, hη.eventually_lt_const zero_lt_one] with i hi hηi
    intro z hz
    have hzq : dist z (q i) < 2 := by
      simpa only [riemannianBallOf_eq_toPseudoMetricSpace_ball, mem_ball] using hz
    apply (hi z _).trans hηi.le
    rw [riemannianBallOf_eq_toPseudoMetricSpace_ball, mem_ball]
    linarith [dist_triangle z (q i) (p i), hqdist i]
  let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
  have hρ := exists_euclidean_pointed_limit_of_secondary_charts hn M g H.complete p x hκ hRic
    ht ht0 H.pointed hxD
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
  have hK (R : ℝ) : ∀ᶠ i in atTop, ∀ y ∈ ball (x i) R,
      Real.sqrt (normSq0S (g' i) y 2 (metricRicciAt (g' i) y)) ≤ t i ^ 2 := by
    simpa only [mul_one] using eventually_rescaled_ricci_norm_on_moving_balls M g q x
      (fun i => riemannianBallOf_mono _ _ (by norm_num) (hx i)) ht ht0 hbound R
  have ht2 : Tendsto (fun i => (t i) ^ 2) atTop (𝓝 0) := by simpa using ht0.pow 2
  obtain ⟨ψ, hψ, hlim⟩ := hρ (fun R => ⟨1 / 2, by norm_num, by norm_num, by
    simpa only [riemannianBallOf_eq_toPseudoMetricSpace_ball] using hcharts R⟩)
    (fun R => ⟨_, ht2, hK R⟩)
  refine ⟨ψ, fun i => x (ψ i), t ∘ ψ, fun i => ht (ψ i), hψ, ht0.comp hψ.tendsto_atTop,
    fun i => hx (ψ i), ?_, fun R => hψ.tendsto_atTop.eventually (hcharts R)⟩
  refine ⟨fun i => (H.complete (ψ i)).scaleMetric _ _, fun i => hone (ψ i), ?_, ?_, hlim⟩
  · refine ⟨fun i => κ (ψ i) * t (ψ i) ^ 2, ?_,
      fun i => ricciBoundedBelow_rescaled_by_length _ (ht (ψ i)) (hRic (ψ i))⟩
    simpa only [mul_zero, Function.comp_apply] using
      (hκ.comp hψ.tendsto_atTop).mul (ht2.comp hψ.tendsto_atTop)
  · intro R
    refine ⟨fun i => t (ψ i) ^ 2, ht2.comp hψ.tendsto_atTop, ?_⟩
    simpa only [riemannianBallOf_eq_toPseudoMetricSpace_ball, g', Function.comp_apply] using
      hψ.tendsto_atTop.eventually (hK R)

end DifferentialGeometry
