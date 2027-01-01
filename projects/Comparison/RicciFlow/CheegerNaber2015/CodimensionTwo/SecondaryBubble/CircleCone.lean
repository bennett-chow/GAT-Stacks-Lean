import RicciFlow.CheegerNaber2015.CodimensionTwo.SecondaryBubble.UniformSequence
import RicciFlow.CheegerNaber2015.CodimensionTwo.SmoothProduct.CircleCone

/-! Reduction of the circle-cone contradiction to one uniformly regular Euclidean sequence. -/
noncomputable section
open Manifold Metric Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Curvature
  Tensor0SBundle Integral.Measure HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- An alleged non-Euclidean circle-cone limit leads at every prescribed observation
radius to a sequence of homotheties of the original manifolds converging to Rⁿ, with
center harmonic radius one and uniform positive chart radius throughout the observation ball. -/
theorem exists_uniformly_regular_euclidean_blowup_of_circle_cone
    {n : ℕ} (hn : 2 ≤ n) {β : ℝ} [Fact (0 < β)] (hβ : β < 2 * Real.pi)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i)
    {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ) * κ i))
    {B : ℝ} (habs : ∀ᶠ i in atTop, ∀ y ∈ riemannianBallOf (g i) (p i) 2,
      Real.sqrt (normSq0S (g i) y 2 (metricRicciAt (g i) y)) ≤ B) {v : ℝ} (hv : 0 < v) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v ≤
      riemannianVolumeMeasure (𝓡 n) (M i) (g i) (riemannianBallOf (g i) (p i) 1)) →
    TendstoPointedGromovHausdorff M p (SplitCone.vertex : SplitCone (n - 2) (AddCircle β)) →
    ∀ R : ℝ, ∃ (σ : ℕ → ℕ) (G : ∀ i, SmoothRiemannianMetric (𝓡 n) (M (σ i)))
      (x : ∀ i, M (σ i)), StrictMono σ ∧
      (∀ i, ∃ (c : ℝ) (hc : 0 < c), G i = scaleMetric c hc (g (σ i))) ∧
      IsEuclideanUnitHarmonicRadiusLimit G x ∧ HasUniformEllipticHarmonicChartsOnBall G x R := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hGH R
  obtain ⟨φ, x, t, ht, hφ, ht0, hx, _, hone, hp⟩ :=
    exists_euclidean_unit_radius_bubble_of_circle_cone hn hβ M g hg p hκ hRic habs hv hvol hGH
  let c (i : ℕ) := (t i)⁻¹ ^ 2
  have hc (i : ℕ) : 0 < c i := sq_pos_of_pos (inv_pos.mpr (ht i))
  let g' (i : ℕ) := scaleMetric (c i) (hc i) (g (φ i))
  have ht2 : Tendsto (fun i => t i ^ 2) atTop (𝓝 0) := by simpa using ht0.pow 2
  have H : IsEuclideanUnitHarmonicRadiusLimit g' x := by
    refine ⟨fun i => (hg (φ i)).scaleMetric _ _, hone, ?_, ?_, hp⟩
    · refine ⟨fun i => κ (φ i) * t i ^ 2, ?_,
        fun i => ricciBoundedBelow_rescaled_by_length _ (ht i) (hRic (φ i))⟩
      simpa only [mul_zero, Function.comp_apply] using (hκ.comp hφ.tendsto_atTop).mul ht2
    · intro K
      refine ⟨fun i => t i ^ 2 * B, by simpa only [zero_mul] using ht2.mul_const B, ?_⟩
      have hh := eventually_rescaled_ricci_norm_on_moving_balls (fun i => M (φ i))
        (fun i => g (φ i)) (fun i => p (φ i)) x
        (fun i => riemannianBallOf_mono _ _ (by norm_num) (hx i))
        ht ht0 (hφ.tendsto_atTop.eventually habs) K
      simpa only [riemannianBallOf_eq_toPseudoMetricSpace_ball] using hh
  obtain ⟨ρ, G, y, hρ, hscale, HS, HR⟩ := H.exists_uniform_rescaled_subsequence
    hn (fun i => M (φ i)) g' x R
  refine ⟨φ ∘ ρ, G, y, hφ.comp hρ, ?_, HS, HR⟩
  intro i
  obtain ⟨d, hd, he⟩ := hscale i
  refine ⟨d * c (ρ i), mul_pos hd (hc _), he.trans ?_⟩
  exact SmoothRiemannianMetric.ext_inner fun z w v => by simp [g', scaleMetric_inner, mul_assoc]

end DifferentialGeometry
