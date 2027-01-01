import RicciFlow.CheegerNaber2015.AlmostSplitting.NearCenterBlowup
import RicciFlow.CheegerNaber2015.CodimensionTwo.SmoothProduct.Euclidean
import RicciFlow.CheegerNaber2015.CodimensionTwo.SplitLimit.GoodFibers
import RicciFlow.CheegerNaber2015.CodimensionTwo.ProductAtlas.WeightedBlowup

/-! The Euclidean good-fiber bubble over an arbitrary transverse factor. -/
noncomputable section
open Manifold Metric Filter MeasureTheory WithLp
open scoped ContDiff Manifold ENNReal Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Curvature
  Tensor0SBundle Integral.Measure HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u v

/-- A product with n−2 Euclidean coordinates and a collapsing base harmonic radius
produces an actual Euclidean product blowup at normalized interior good-fiber centers.
No geometric or topological classification of its original transverse factor enters. -/
theorem exists_euclidean_unit_radius_bubble_of_product_collapse
    {n : ℕ} (hn : 2 ≤ n) {Y : Type v} [PseudoMetricSpace Y] (y : Y)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i)
    {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ) * κ i))
    (hp : Tendsto (fun i => ellipticHarmonicRadius (g i) (1 / 2) 2 (p i)) atTop (𝓝 0))
    {B : ℝ} (habs : ∀ᶠ i in atTop, ∀ y ∈ riemannianBallOf (g i) (p i) 2,
      Real.sqrt (normSq0S (g i) y 2 (metricRicciAt (g i) y)) ≤ B) {v : ℝ} (hv : 0 < v) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v ≤
      riemannianVolumeMeasure (𝓡 n) (M i) (g i) (riemannianBallOf (g i) (p i) 1)) →
    TendstoPointedGromovHausdorff M p (toLp 2 ((0 : Euc (n - 2)), y)) →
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
  obtain ⟨φ, ψ, hφ, hψ, D, h, hh, hw⟩ := exists_shrinking_good_fibers_of_product_radius_collapse
    hn M g hg p y hκ hRic hp hlim τ δ hτ (fun j => (min_le_left ..).trans (by norm_num)) hτ0 hδ
  have hRic1 : ∀ᶠ i in atTop, RicciBoundedBelow (g (φ i)) (-((n - 1 : ℕ) : ℝ)) := by
    filter_upwards [(hκ.comp hφ.tendsto_atTop).eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
      with i hi
    simpa only [mul_one] using RicciBoundedBelow.mono_deficit hi.le (hRic (φ i))
  have hpos (i : ℕ) (z : M i) : 0 < ellipticHarmonicRadius (g i) (1 / 2) 2 z := by
    apply ellipticHarmonicRadius_pos_of_ricciBoundedBelow hn (g i) (hg i) z
      (Real.sqrt_nonneg |κ i|)
    rw [Real.sq_sqrt (abs_nonneg _)]
    exact RicciBoundedBelow.mono_deficit (le_abs_self _) (hRic i)
  obtain ⟨x, t, ht, hx, hxs, _, ht0, hc, Hs⟩ :=
    exists_exact_slice_product_blowup_from_nearCenter_witnesses hn (fun j => M (φ j))
      (fun j => g (φ j)) (fun j => hg (φ j)) (fun j => p (φ j))
    hRic1 (fun _ => min_le_left ..) (hδ0.comp hψ.tendsto_atTop) D hh hw
    (fun j z _ _ => hpos (φ j) z)
  have H := Hs.toHarmonicProductBlowup hn _ _ _ x _ _ (fun i => (D i).goodSet) ht ht0 hh _ hxs
    (fun i => (D i).slicing) (fun i => (D i).good) hc (hφ.tendsto_atTop.eventually habs)
  obtain ⟨ρ, hρ, hEu⟩ := H.exists_euclidean_subsequence (by omega) (fun j => M (φ j))
    (fun j => g (φ j)) (fun j => hg (φ j)) (fun j => p (φ j)) x (fun j => (D j).tuple)
    (fun j => (D j).value) ht ht0 (fun j => riemannianBallOf_mono _ _ (by norm_num) (hx j))
    hxs hRic1 (hφ.tendsto_atTop.eventually habs) hv (hφ.tendsto_atTop.eventually hvol)
  exact ⟨φ ∘ ρ, fun j => x (ρ j), t ∘ ρ, fun j => ht (ρ j), hφ.comp hρ,
    ht0.comp hρ.tendsto_atTop, fun j => hx (ρ j), fun j => (hc (ρ j)).1,
    fun j => (hc (ρ j)).2.1, hEu⟩

end DifferentialGeometry
