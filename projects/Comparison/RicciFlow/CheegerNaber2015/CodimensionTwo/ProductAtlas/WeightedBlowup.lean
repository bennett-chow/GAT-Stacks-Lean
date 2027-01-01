import RicciFlow.CheegerNaber2015.CodimensionTwo.ProductAtlas.FiberCharts
import RicciFlow.CheegerNaber2015.CodimensionTwo.ProductAtlas.NormalizedSources

/-! Actual local harmonic-coordinate limits everywhere on the original good-fiber product. -/
noncomputable section
open Manifold Set Metric Filter Matrix WithLp
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry
open Geometry.Curvature Tensor0SBundle HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- A common ambient and exact original slice blowup, with genuine harmonic chart limits at
every point, obtained by recentering on exact source fiber points. -/
def HasHarmonicProductBlowup
    {n k : ℕ} (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (p x : ∀ i, M i)
    (u : ∀ i, Fin k → M i → ℝ) (s : ℕ → Euc k) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i)
    (hx : ∀ i, x i ∈ riemannianBallOf (g i) (p i) 1)
    (hxs : ∀ i, euclideanTuple (u i) (x i) = s i) : Prop :=
    let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
      fun i => Manifold.metrizableSpace (𝓡 n) (M i)
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
    ∃ A : ℕ → Matrix (Fin k) (Fin k) ℝ,
      (∀ i, IsUnit (A i) ∧ (A i).IsLowerTriangular ∧ ∀ j, 0 < A i j j) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Z : Type) (_ : MetricSpace Z) (_ : ProperSpace Z)
        (b : Z) (V : Z → Euc k), LipschitzWith 1 V ∧ ∃ hb : V b = 0,
        TendstoPointedGromovHausdorffWithCoordinates (fun i => M (φ i)) (fun i => x (φ i)) b
          (fun i => euclideanTuple (normalizedFiberTuple (u (φ i)) (s (φ i)) (t (φ i)) (A (φ i))))
          V ∧ ProperSpace {z : Z // V z = 0} ∧ PathConnectedSpace {z : Z // V z = 0} ∧
        (∃ e : Z ≃ᵢ WithLp 2 (Euc k × {z : Z // V z = 0}),
          e b = toLp 2 (0, ⟨b, hb⟩) ∧ ∀ z, (e z).fst = V z) ∧
        TendstoPointedGromovHausdorff (fun i => {y : M (φ i) //
          y ∈ riemannianBallOf (g (φ i)) (p (φ i)) 1 ∧ euclideanTuple (u (φ i)) y = s (φ i)})
          (fun i => ⟨x (φ i), hx (φ i), hxs (φ i)⟩)
          (⟨b, hb⟩ : {z : Z // V z = 0}) ∧
        ∀ z : Z, HasExactFiberCoefficientChartAt (m := 1 / 2) (L := 2) (a := 1 / 64)
          (r := 1 / 2) (s := 1 / 4) (by norm_num) (fun i => g' (φ i)) (fun i => x (φ i))
          (fun i => euclideanTuple (normalizedFiberTuple (u (φ i)) (s (φ i)) (t (φ i)) (A (φ i))))
          z

/-- The local invariant Ricci bound on the original two-ball gives harmonic metric
coefficients on the entire product of the normalized fiber blowup. -/
theorem HasExactSliceProductBlowup.toHarmonicProductBlowup
    {n k : ℕ} (hn : 2 ≤ n) (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
    [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (p x : ∀ i, M i)
    (u : ∀ i, Fin k → M i → ℝ) (s : ℕ → Euc k) (G : ℕ → Set (Euc k))
    {ε t h : ℕ → ℝ} (ht : ∀ i, 0 < t i) (ht0 : Tendsto t atTop (𝓝 0))
    (hh : Tendsto h atTop (𝓝 0)) (hx : ∀ i, x i ∈ riemannianBallOf (g i) (p i) 1)
    (hxs : ∀ i, euclideanTuple (u i) (x i) = s i)
    (hG : ∀ i, IsSlicingGoodValueSet (g i) (p i) (u i) (ε i) (G i))
    (hs : ∀ i, s i ∈ G i)
    (hc : ∀ i, IsNormalizedFiberCenter (fun H => ellipticHarmonicRadius H (1 / 2) 2)
      (g i) (euclideanTuple (u i)) (s i) (x i) (t i) (h i) (ht i))
    {B : ℝ} (hRic : ∀ᶠ i in atTop, ∀ y ∈ riemannianBallOf (g i) (p i) 2,
      Real.sqrt (normSq0S (g i) y 2 (metricRicciAt (g i) y)) ≤ B)
    (H : HasExactSliceProductBlowup M g p x u s t ht hx hxs) :
    HasHarmonicProductBlowup M g p x u s t ht hx hxs := by
  let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  obtain ⟨A, hA, φ, hφ, Z, dZ, pZ, b, V, hV, hb, hcoord, hp, hpc, ⟨e, he, hproj⟩, hslice⟩ := H
  let v (i : ℕ) := euclideanTuple (normalizedFiberTuple (u i) (s i) (t i) (A i))
  have hv (i : ℕ) : v i (x i) = 0 := by
    apply PiLp.ext
    exact (normalizedFiberTuple_zero_iff (u i) (s i) (ht i) (hA i).1 (x i)).mpr (hxs i)
  refine ⟨A, hA, φ, hφ, Z, dZ, pZ, b, V, hV, hb, hcoord, hp, hpc, ⟨e, he, hproj⟩, hslice, ?_⟩
  let : ProperSpace {z : Z // V z = 0} := hp
  let : PathConnectedSpace {z : Z // V z = 0} := hpc
  have hη : Tendsto (fun i => t i ^ 2 * B) atTop (𝓝 0) := by simpa using (ht0.pow 2).mul_const B
  apply hasExactFiberCoefficientChartAt_everywhere (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun i => g' (φ i)) (fun i => x (φ i))
    (fun i => v (φ i)) b V e ⟨b, hb⟩ he hproj (fun i => hv (φ i)) (hη.comp hφ.tendsto_atTop) hcoord
  · exact fun R => hφ.tendsto_atTop.eventually
      (eventually_continuousOn_normalized_good_fibers M g p x u s G A ht ht0 hG hx hs hxs R)
  · exact fun R => hφ.tendsto_atTop.eventually
      (eventually_elliptic_charts_at_weighted_fiber_centers M g x u s A (fun i => (hA i).1) ht hh
        hc R)
  · exact fun R => hφ.tendsto_atTop.eventually
      (eventually_rescaled_ricci_norm_on_moving_balls M g p x hx ht ht0 hRic R)

end DifferentialGeometry
