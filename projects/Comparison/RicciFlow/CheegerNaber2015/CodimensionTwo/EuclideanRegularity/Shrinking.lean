import RicciFlow.CheegerNaber2015.CodimensionTwo.SecondaryBubble.Unrestricted
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Curvature.RicciNorm

/-! Shrinking harmonic radii at a Euclidean limit give normalized regular blowups. -/
noncomputable section
open Manifold Metric Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Curvature
  Tensor0SBundle HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- A collapsing center harmonic radius at a full Euclidean pointed limit forces
a second Euclidean limit with radius one at the center, with fixed radius-1 / 2
charts throughout every bounded source region. -/
theorem exists_regular_bubble_of_shrinking_radii_at_euclidean_limit
    {n : ℕ} (hn : 2 ≤ n) (M : ℕ → Type u)
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ δ i)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hw : ∀ i, ellipticHarmonicRadius (g i) (1 / 2) 2 (p i) = ENNReal.ofReal (a i)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p (0 : Euc n) →
    ∃ (ψ : ℕ → ℕ) (x : ∀ i, M (ψ i)) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i),
      StrictMono ψ ∧ Tendsto t atTop (𝓝 0) ∧
      let G := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g (ψ i))
      IsEuclideanUnitHarmonicRadiusLimit G x ∧
        ∀ R, HasUniformEllipticHarmonicChartsOnBall G x R := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim
  let d : ℝ := ((n - 1 : ℕ) : ℝ)
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (show 0 < n - 1 by omega)
  let κ (i : ℕ) := δ i / d
  have hκ : Tendsto κ atTop (𝓝 0) := by simpa only [κ, zero_div] using hδ.div_const d
  have hl (i : ℕ) : RicciBoundedBelow (g i) (-d * κ i) := by
    rw [show -d * κ i = -δ i by dsimp [κ]; field_simp]
    exact ricciBoundedBelow_of_metricRicci_norm_le _ _ (hRic i)
  obtain ⟨x, t, ht, hx, _, ht0, hone, hc⟩ := exists_normalized_centers_with_uniform_chart_radii
    hn M g hg p hl ha hw
  let G (i : ℕ) := scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
  have hxD : ∀ᶠ i in atTop, dist (x i) (p i) ≤ 1 / 2 := Eventually.of_forall fun i =>
    le_of_lt (by simpa only [riemannianBallOf_eq_toPseudoMetricSpace_ball, mem_ball] using hx i)
  have hfind := exists_euclidean_pointed_limit_of_secondary_charts hn M g hg p x hκ hl
    ht ht0 hlim hxD
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (G i).toPseudoMetricSpace
  have h2 : Tendsto (fun i => t i ^ 2) atTop (𝓝 0) := by simpa using ht0.pow 2
  have hη : Tendsto (fun i => t i ^ 2 * δ i) atTop (𝓝 0) := by simpa using h2.mul hδ
  have hcurv (i : ℕ) (z : M i) : Real.sqrt (normSq0S (G i) z 2 (metricRicciAt (G i) z))
      ≤ t i ^ 2 * δ i := by
    dsimp only [G]; rw [metricRicci_norm_scale]
    simpa using mul_le_mul_of_nonneg_left (hRic i z) (sq_nonneg (t i))
  obtain ⟨ψ, hψ, hpt⟩ := hfind (fun R => ⟨1 / 2, by norm_num, by norm_num, by
    simpa only [riemannianBallOf_eq_toPseudoMetricSpace_ball] using hc R⟩)
    (fun _ => ⟨_, hη, Eventually.of_forall fun i y _ => hcurv i y⟩)
  refine ⟨ψ, fun i => x (ψ i), t ∘ ψ, fun i => ht (ψ i), hψ, ht0.comp hψ.tendsto_atTop, ?_, ?_⟩
  · refine ⟨fun i => (hg (ψ i)).scaleMetric _ _, fun i => hone _, ?_, ?_, hpt⟩
    · refine ⟨fun i => κ (ψ i) * t (ψ i) ^ 2, ?_, fun i =>
        ricciBoundedBelow_rescaled_by_length _ (ht (ψ i)) (hl (ψ i))⟩
      simpa only [mul_zero, Function.comp_def] using (hκ.mul h2).comp hψ.tendsto_atTop
    · exact fun _ => ⟨_, hη.comp hψ.tendsto_atTop, Eventually.of_forall fun i z _ => hcurv (ψ i) z⟩
  · exact fun R => ⟨1 / 2, by norm_num, by norm_num, hψ.tendsto_atTop.eventually (hc R)⟩

end DifferentialGeometry
