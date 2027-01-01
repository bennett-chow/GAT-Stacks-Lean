import RicciFlow.CheegerNaber2015.CodimensionTwo.CircleRigidity.Noncollapse
import RicciFlow.CheegerNaber2015.CodimensionTwo.SecondaryBubble.CircleCone
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Topology.MetricSpace.PointedRecenter
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Curvature.RicciNorm

/-! The arbitrary basepoint in Theorem 5.2, with its original global Ricci norm decay. -/
noncomputable section
open Manifold Metric Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Curvature
  Tensor0SBundle Integral.Measure HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- Every choice of basepoint on the purported short cone yields a recentered,
normalized, uniformly regular Euclidean blowup of the original sequence. -/
theorem exists_regular_euclidean_blowup_of_short_circle_limit
    {n : ℕ} (hn : 2 ≤ n) {β : ℝ} [Fact (0 < β)] (hβ : β < 2 * Real.pi)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ δ i)
    {v : ℝ} (hv : 0 < v) (b : SplitCone (n - 2) (AddCircle β)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v ≤
      riemannianVolumeMeasure (𝓡 n) (M i) (g i) (riemannianBallOf (g i) (p i) 1)) →
    TendstoPointedGromovHausdorff M p b →
    ∀ R : ℝ, ∃ (σ : ℕ → ℕ) (G : ∀ i, SmoothRiemannianMetric (𝓡 n) (M (σ i)))
      (x : ∀ i, M (σ i)), StrictMono σ ∧
      (∀ i, ∃ (c : ℝ) (hc : 0 < c), G i = scaleMetric c hc (g (σ i))) ∧
      IsEuclideanUnitHarmonicRadiusLimit G x ∧ HasUniformEllipticHarmonicChartsOnBall G x R := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hGH R
  let o : SplitCone (n - 2) (AddCircle β) := SplitCone.vertex
  obtain ⟨φ, hφ, q, hq, hpoint⟩ := hGH.exists_recentered_subsequence o
  have he := hφ.tendsto_atTop.eventually hRic
  obtain ⟨ψ, hψ, hall⟩ := extraction_forall_of_eventually (fun _ : ℕ => he)
  let ι := φ ∘ ψ
  have hi : StrictMono ι := hφ.comp hψ
  let d : ℝ := ((n-1 : ℕ) : ℝ)
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (show 0 < n-1 by omega)
  let κ (j : ℕ) := δ (ι j) / d
  have hκ : Tendsto κ atTop (𝓝 0) := by
    simpa only [κ, Function.comp_def, zero_div] using (hδ.comp hi.tendsto_atTop).div_const d
  have hl (j : ℕ) : RicciBoundedBelow (g (ι j)) (-d * κ j) := by
    rw [show -d * κ j = -δ (ι j) by dsimp [κ]; field_simp]
    exact ricciBoundedBelow_of_metricRicci_norm_le _ _ (hall j)
  obtain ⟨v', hv', href⟩ := exists_lower_unit_volume_at_bounded_distance.{u}
    (show 0 < n by omega) (show 0 ≤ dist o b + 2 by positivity) hv
  have hvc : ∀ᶠ j in atTop, ENNReal.ofReal v' ≤ riemannianVolumeMeasure (𝓡 n) (M (ι j))
      (g (ι j)) (riemannianBallOf (g (ι j)) (q (ψ j)) 1) := by
    filter_upwards [hi.tendsto_atTop.eventually hvol, hκ.eventually_lt_const zero_lt_one]
      with j hj hjκ
    apply href (g (ι j)) (hg _) _ _ (hq (ψ j)) _ hj
    simpa only [mul_one] using RicciBoundedBelow.mono_deficit hjκ.le (hl j)
  have hb : ∀ᶠ j in atTop, ∀ y ∈ riemannianBallOf (g (ι j)) (q (ψ j)) 2,
      Real.sqrt (normSq0S (g (ι j)) y 2 (metricRicciAt (g (ι j)) y)) ≤ 1 := by
    filter_upwards [hi.tendsto_atTop.eventually (hδ.eventually_lt_const zero_lt_one)] with j hj
    exact fun y _ => (hall j y).trans hj.le
  have hp : TendstoPointedGromovHausdorff (fun j => M (ι j)) (fun j => q (ψ j)) o :=
    fun B hB a ha => hψ.tendsto_atTop.eventually (hpoint B hB a ha)
  obtain ⟨θ, G, z, hθ, hscale, HS, HC⟩ := exists_uniformly_regular_euclidean_blowup_of_circle_cone
    hn hβ (fun j => M (ι j)) (fun j => g (ι j)) (fun j => hg (ι j)) (fun j => q (ψ j))
    hκ hl hb hv' hvc hp R
  exact ⟨ι ∘ θ, G, z, hi.comp hθ, hscale, HS, HC⟩

end DifferentialGeometry
