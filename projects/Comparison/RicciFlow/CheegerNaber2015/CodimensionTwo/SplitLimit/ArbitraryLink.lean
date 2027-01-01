import RicciFlow.CheegerNaber2015.CodimensionTwo.SplitLimit.ProductBlowup
import RicciFlow.CheegerNaber2015.CodimensionTwo.SplitLimit.RecenterInput
import RicciFlow.CheegerNaber2015.CodimensionTwo.SecondaryBubble.UniformSequence

/-! The normalized Euclidean contradiction for arbitrary compact transverse cone links. -/
noncomputable section
open Manifold Metric Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Curvature
  Tensor0SBundle Integral.Measure HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u v

/-- A non-Euclidean (n−2)-split cone over *any compact metric link*, at any
pointed limit basepoint, gives a uniformly regular Euclidean normalized source sequence.
The original hypotheses are global Ricci norm decay and noncollapse. -/
theorem exists_regular_euclidean_blowup_of_nonEuclidean_splitCone
    {n : ℕ} (hn : 2 ≤ n) {Z : Type v} [MetricSpace Z] [CompactSpace Z]
    (hne : ¬ Nonempty (SplitCone (n - 2) Z ≃ᵢ Euc n))
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ δ i)
    {v₀ : ℝ} (hv : 0 < v₀) (b : SplitCone (n - 2) Z) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v₀ ≤
      riemannianVolumeMeasure (𝓡 n) (M i) (g i) (riemannianBallOf (g i) (p i) 1)) →
    TendstoPointedGromovHausdorff M p b →
    ∀ B : ℝ, ∃ (σ : ℕ → ℕ) (G : ∀ i, SmoothRiemannianMetric (𝓡 n) (M (σ i)))
      (x : ∀ i, M (σ i)), StrictMono σ ∧
      (∀ i, ∃ (c : ℝ) (hc : 0 < c), G i = scaleMetric c hc (g (σ i))) ∧
      IsEuclideanUnitHarmonicRadiusLimit G x ∧ HasUniformEllipticHarmonicChartsOnBall G x B := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hGH B
  let o : SplitCone (n - 2) Z := SplitCone.vertex
  obtain ⟨σ, q, v', κ, hσ, hv', hκ, _, hl, hall, hvol', hpoint⟩ :=
    exists_recentered_noncollapsed_subsequence_of_ricci_norm_decay
      hn M g hg p hδ hRic hv b o hvol hGH
  have hp := tendsto_ellipticHarmonicRadius_zero_of_nonEuclidean_tangent
    (fun i => M (σ i)) (fun i => g (σ i)) q o o SplitCone.isTangentCone_vertex hne hpoint
  have hb : ∀ᶠ i in atTop, ∀ z ∈ riemannianBallOf (g (σ i)) (q i) 2,
      Real.sqrt (normSq0S (g (σ i)) z 2 (metricRicciAt (g (σ i)) z)) ≤ 1 := by
    filter_upwards [hσ.tendsto_atTop.eventually (hδ.eventually_lt_const zero_lt_one)] with i hi
    exact fun z _ => (hall i z).trans hi.le
  obtain ⟨φ, x, t, ht, hφ, ht0, _, _, hunit, hpt⟩ :=
    exists_euclidean_unit_radius_bubble_of_product_collapse hn
      (EuclideanCone.vertex : EuclideanCone Z)
      (fun i => M (σ i)) (fun i => g (σ i)) (fun i => hg (σ i)) q hκ hl hp hb hv' hvol' hpoint
  let c (i : ℕ) := (t i)⁻¹ ^ 2
  have hc (i : ℕ) : 0 < c i := sq_pos_of_pos (inv_pos.mpr (ht i))
  let G (i : ℕ) := scaleMetric (c i) (hc i) (g (σ (φ i)))
  have h2 : Tendsto (fun i => t i ^ 2) atTop (𝓝 0) := by simpa using ht0.pow 2
  have H : IsEuclideanUnitHarmonicRadiusLimit G x := by
    refine ⟨fun i => (hg (σ (φ i))).scaleMetric _ _, hunit, ?_, ?_, hpt⟩
    · refine ⟨fun i => κ (φ i) * t i ^ 2, ?_, fun i =>
        ricciBoundedBelow_rescaled_by_length _ (ht i) (hl (φ i))⟩
      simpa only [Function.comp_def, zero_mul] using (hκ.comp hφ.tendsto_atTop).mul h2
    · intro R
      refine ⟨fun i => t i ^ 2 * δ (σ (φ i)), ?_, Eventually.of_forall fun i z _ => ?_⟩
      · simpa only [Function.comp_def, mul_zero] using h2.mul (hδ.comp (hσ.comp hφ).tendsto_atTop)
      · dsimp only [G]; rw [metricRicci_norm_scale]
        simpa [c] using mul_le_mul_of_nonneg_left (hall (φ i) z) (sq_nonneg (t i))
  obtain ⟨ρ, G', z, hρ, hscale, HS, Hreg⟩ := H.exists_uniform_rescaled_subsequence
    hn (fun i => M (σ (φ i))) G x B
  refine ⟨(σ ∘ φ) ∘ ρ, G', z, (hσ.comp hφ).comp hρ, ?_, HS, Hreg⟩
  intro i
  obtain ⟨a, ha, he⟩ := hscale i
  refine ⟨a * c (ρ i), mul_pos ha (hc _), he.trans ?_⟩
  exact SmoothRiemannianMetric.ext_inner fun z w v => by simp [G, scaleMetric_inner, mul_assoc]

end DifferentialGeometry
