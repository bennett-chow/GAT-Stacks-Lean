import RicciFlow.CheegerNaber2015.CodimensionTwo.SmoothProduct.Euclidean
import RicciFlow.CheegerNaber2015.CodimensionTwo.ProductAtlas.CircleCone

/-! The Euclidean good-fiber bubble arising from an alleged non-Euclidean circle-cone limit. -/
noncomputable section
open Manifold Metric Filter MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Curvature
  Tensor0SBundle Integral.Measure HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- The normalized fiber blowup from (5.5)–(5.8) converges to full Euclidean
space, under the original noncollapse and curvature hypotheses. Its original
elliptic harmonic radius at the moving basepoints is exactly the shrinking scale. -/
theorem exists_euclidean_unit_radius_bubble_of_circle_cone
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
    ∃ (ψ : ℕ → ℕ) (x : ∀ i, M (ψ i)) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i),
      StrictMono ψ ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ i, x i ∈ riemannianBallOf (g (ψ i)) (p (ψ i)) (1 / 2)) ∧
      (∀ i, ellipticHarmonicRadius (g (ψ i)) (1 / 2) 2 (x i) = ENNReal.ofReal (t i)) ∧
      let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g (ψ i))
      (∀ i, ellipticHarmonicRadius (g' i) (1 / 2) 2 (x i) = 1) ∧
      letI : ∀ i, PseudoMetricSpace (M (ψ i)) := fun i => (g' i).toPseudoMetricSpace
      TendstoPointedGromovHausdorff (fun i => M (ψ i)) x (0 : Euc n) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hlim
  let δ (i : ℕ) := 1 / ((i : ℝ) + 1)
  have hδ (i : ℕ) : 0 < δ i := by dsimp [δ]; positivity
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let τ (i : ℕ) := min (1 / 4) (δ i)
  have hτ (i : ℕ) : 0 < τ i := lt_min (by norm_num) (hδ i)
  have hτ0 : Tendsto τ atTop (𝓝 0) := by
    simpa only [min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 4)] using
      (tendsto_const_nhds (x := (1 / 4 : ℝ))).min hδ0
  obtain ⟨φ, N, hφ, D, h, t, x, ht, hx, hxs, _, ht0, _, _, hc, H⟩ :=
    exists_harmonic_product_blowup_of_circle_cone hn hβ M g hg p hκ hRic habs hlim
      τ δ hτ (fun _ => min_le_left ..) hτ0 hδ hδ0
  have hRic1 : ∀ᶠ i in atTop, RicciBoundedBelow (g (φ i)) (-((n - 1 : ℕ) : ℝ)) := by
    filter_upwards [(hκ.comp hφ.tendsto_atTop).eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
      with i hi
    simpa only [mul_one] using RicciBoundedBelow.mono_deficit hi.le (hRic (φ i))
  obtain ⟨ρ, hρ, hEu⟩ := H.exists_euclidean_subsequence (by omega) (fun j => M (φ j))
    (fun j => g (φ j)) (fun j => hg (φ j)) (fun j => p (φ j)) x (fun j => (D j).tuple)
    (fun j => (D j).value) ht ht0 (fun j => riemannianBallOf_mono _ _ (by norm_num) (hx j))
    hxs hRic1 (hφ.tendsto_atTop.eventually habs) hv (hφ.tendsto_atTop.eventually hvol)
  exact ⟨φ ∘ ρ, fun j => x (ρ j), t ∘ ρ, fun j => ht (ρ j), hφ.comp hρ,
    ht0.comp hρ.tendsto_atTop, fun j => hx (ρ j), fun j => (hc (ρ j)).1,
    fun j => (hc (ρ j)).2.1, hEu⟩

end DifferentialGeometry
