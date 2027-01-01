import RicciFlow.CheegerNaber2015.CodimensionTwo.SmoothProduct.Realization
import RicciFlow.CheegerNaber2015.CodimensionTwo.ProductAtlas.WeightedBlowup
import RicciFlow.CheegerNaber2015.CodimensionTwo.ProductCurvature.Blowup
import RicciFlow.Geometry.Metric.PointedLimitIsometry

/-! A noncollapsed, normalized codimension-two product bubble is Euclidean. -/
noncomputable section
open Manifold Metric Filter WithLp MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Curvature
  Tensor0SBundle Integral.Measure HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- The distance realization identifies the full pseudometric structure used by
Riemannian pointed-limit theorems, including its uniformity and bornology. -/
theorem toPseudoMetricSpace_eq_of_riemannianEDistOf_eq_edist {n : ℕ} {Y : Type*}
    [d : MetricSpace Y] [ChartedSpace (Euc n) Y] [IsManifold (𝓡 n) ∞ Y] [PreconnectedSpace Y]
    (G : SmoothRiemannianMetric (𝓡 n) Y) (hd : ∀ z w, riemannianEDistOf G z w = edist z w) :
    G.toPseudoMetricSpace = d.toPseudoMetricSpace := by
  apply PseudoMetricSpace.ext
  apply Dist.ext
  funext x y
  exact (congrArg ENNReal.toReal (hd x y)).trans (dist_edist x y).symm

/-- Starting from the normalized good-fiber metric blowup, the full-dimensional
pointed Euclidean limit follows from bounded original Ricci and unit-ball noncollapse. -/
theorem HasHarmonicProductBlowup.exists_euclidean_subsequence
    {n k : ℕ} (hdim : n = k + 2) (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p x : ∀ i, M i) (u : ∀ i, Fin k → M i → ℝ) (s : ℕ → Euc k) {t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (ht0 : Tendsto t atTop (𝓝 0))
    (hx : ∀ i, x i ∈ riemannianBallOf (g i) (p i) 1)
    (hxs : ∀ i, euclideanTuple (u i) (x i) = s i)
    (H : HasHarmonicProductBlowup M g p x u s t ht hx hxs)
    (hRic : ∀ᶠ i in atTop, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ)))
    {B : ℝ} (habs : ∀ᶠ i in atTop, ∀ y ∈ riemannianBallOf (g i) (p i) 2,
      Real.sqrt (normSq0S (g i) y 2 (metricRicciAt (g i) y)) ≤ B) {v₀ : ℝ} (hv₀ : 0 < v₀) :
    let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v₀ ≤
      riemannianVolumeMeasure (𝓡 n) (M i) (g i) (riemannianBallOf (g i) (p i) 1)) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ TendstoPointedGromovHausdorff (fun i => M (ψ i))
      (fun i => x (ψ i)) (0 : Euc n) := by
  let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hvol
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  obtain ⟨A, _, ψ, hψ, Z, dZ, hP, b, V, _, hb, hGH, hpr, _, ⟨e, _, _⟩, _, HA⟩ := H
  have hlim := hGH.to_pointed
  have hη : Tendsto (fun i => t i ^ 2 * B) atTop (𝓝 0) := by simpa using (ht0.pow 2).mul_const B
  let u' (i : ℕ) := euclideanTuple (normalizedFiberTuple (u i) (s i) (t i) (A i))
  have hg' (i : ℕ) : RiemannianMetricComplete (g' i) := (hg i).scaleMetric _ _
  obtain ⟨atlas, smooth, G, hG, hRicG, hD⟩ := exists_ricciFlat_structure_of_exact_fiber_charts
    (fun i => M (ψ i)) (fun i => g' (ψ i)) (fun i => hg' (ψ i)) (fun i => x (ψ i))
    (fun i => u' (ψ i)) b (hη.comp hψ.tendsto_atTop) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) HA hlim (fun R => hψ.tendsto_atTop.eventually
      (eventually_rescaled_ricci_norm_on_moving_balls M g p x hx ht ht0 habs R))
  have hgeo := exists_geodesic_of_complete_riemannian_pointed_limit (fun i => M (ψ i))
    (fun i => g' (ψ i)) (fun i => hg' (ψ i)) (fun i => x (ψ i)) b hlim
  let : PathConnectedSpace Z := ⟨⟨b⟩, fun z w => ⟨(hgeo z w).choose⟩⟩
  let : TopologicalSpace.MetrizableSpace Z := Manifold.metrizableSpace (𝓡 n) _
  have hmet := toPseudoMetricSpace_eq_of_riemannianEDistOf_eq_edist G hD
  have hflat := exists_euclidean_isometry_of_ricciFlat_moving_center_product_blowup hdim
    (fun i => M (ψ i)) (fun i => g (ψ i)) (fun i => hg (ψ i)) (fun i => p (ψ i))
    (fun i => x (ψ i)) (Eventually.of_forall fun i => hx (ψ i)) (hψ.tendsto_atTop.eventually hRic)
    (fun i => ht (ψ i)) (ht0.comp hψ.tendsto_atTop) G hG (fun z w => by rw [hRicG]; rfl)
    (Z := {z : Z // V z = 0}) b hv₀
  dsimp only at hflat
  rw [hmet] at hflat
  obtain ⟨⟨E, hE⟩, _⟩ := hflat (hψ.tendsto_atTop.eventually hvol) hlim e
  refine ⟨ψ, hψ, ?_⟩
  simpa only [hE] using hlim.map_target_isometryEquiv E

end DifferentialGeometry
