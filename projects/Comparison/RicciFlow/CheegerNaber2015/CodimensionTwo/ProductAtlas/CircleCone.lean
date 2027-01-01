import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicCoordinates.CircleBlowup
import RicciFlow.CheegerNaber2015.CodimensionTwo.ProductAtlas.WeightedBlowup

/-! The harmonic metric product blowup in the circle-cone contradiction. -/
noncomputable section
open Manifold Set Metric Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Curvature Tensor0SBundle
  HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- Under a bounded original invariant Ricci norm, a short circle-cone limit gives an
actual product and actual slice blowup with weakly Ricci-flat harmonic metric neighborhoods
everywhere. Source chart convergence is locally C¹,α for every α below one. -/
theorem exists_harmonic_product_blowup_of_circle_cone
    {n : ℕ} (hn : 2 ≤ n) {β : ℝ} [Fact (0 < β)] (hβ : β < 2 * Real.pi)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ) * κ i))
    {B : ℝ} (habs : ∀ᶠ i in atTop, ∀ y ∈ riemannianBallOf (g i) (p i) 2,
      Real.sqrt (normSq0S (g i) y 2 (metricRicciAt (g i) y)) ≤ B) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
      fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p (SplitCone.vertex : SplitCone (n - 2) (AddCircle β)) →
    ∀ (τ ε : ℕ → ℝ), (∀ j, 0 < τ j) → (∀ j, τ j ≤ 1 / 4) → Tendsto τ atTop (𝓝 0) →
      (∀ j, 0 < ε j) → Tendsto ε atTop (𝓝 0) → ∃ (φ : ℕ → ℕ) (N : ℕ), StrictMono φ ∧
      ∃ (D : ∀ j, NearCenterGoodFiber (g (φ j)) (p (φ j)) (τ (j + N)) (ε (j + N)))
        (h t : ℕ → ℝ) (x : ∀ j, M (φ j)) (ht : ∀ j, 0 < t j)
        (hx : ∀ j, x j ∈ riemannianBallOf (g (φ j)) (p (φ j)) (1 / 2))
        (hxs : ∀ j, euclideanTuple (D j).tuple (x j) = (D j).value),
        Tendsto h atTop (𝓝 0) ∧ Tendsto t atTop (𝓝 0) ∧ (∀ j, t j ≤ h j) ∧
        (∀ j, ellipticHarmonicRadius (g (φ j)) (1 / 2) 2 (D j).witness =
          ENNReal.ofReal (h j)) ∧
        (∀ j, IsNormalizedFiberCenter (fun G => ellipticHarmonicRadius G (1 / 2) 2)
          (g (φ j)) (euclideanTuple (D j).tuple) (D j).value (x j) (t j) (h j) (ht j)) ∧
        HasHarmonicProductBlowup (fun j => M (φ j)) (fun j => g (φ j)) (fun j => p (φ j)) x
          (fun j => (D j).tuple) (fun j => (D j).value) t ht
          (fun j => riemannianBallOf_mono _ _ (by norm_num) (hx j)) hxs := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim τ ε hτ hτ1 hτ0 hε hε0
  obtain ⟨φ, N, hφ, D, h, t, x, ht, hx, hxs, hh, ht0, hth, hw, hc, H⟩ :=
    exists_normalized_exact_slice_blowup_of_circle_cone hn hβ M g hg p hκ hRic hlim
      τ ε hτ hτ1 hτ0 hε hε0
  refine ⟨φ, N, hφ, D, h, t, x, ht, hx, hxs, hh, ht0, hth, hw, hc, ?_⟩
  exact H.toHarmonicProductBlowup hn _ _ _ x _ _ (fun i => (D i).goodSet) ht ht0 hh _ hxs
    (fun i => (D i).slicing) (fun i => (D i).good) hc (hφ.tendsto_atTop.eventually habs)

end DifferentialGeometry
