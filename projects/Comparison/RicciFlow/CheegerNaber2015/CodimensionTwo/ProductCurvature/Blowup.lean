import RicciFlow.CheegerNaber2015.CodimensionTwo.ProductCurvature.FlatLimit
import RicciFlow.CheegerNaber2015.CodimensionTwo.Growth.BlowupTransfer

/-! End of (5.7) once the actual metric blowup is identified as a smooth Ricci-flat space. -/
noncomputable section
open Manifold Bundle Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Integral.Measure Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Curvature
  HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u v

/-- Original unit-ball noncollapse and a smooth complete Ricci-flat metric product blowup
imply a based Euclidean isometry and infinite harmonic radius on that very blowup. -/
theorem exists_euclidean_isometry_of_ricciFlat_moving_center_product_blowup
    {n k : ℕ} (hd : n = k + 2)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p x : ∀ i, M i)
    (hx : ∀ᶠ i in atTop, x i ∈ riemannianBallOf (g i) (p i) 1)
    (hRic : ∀ᶠ i in atTop, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ)))
    {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (ht0 : Tendsto t atTop (𝓝 0))
    {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Euc n) Y] [IsManifold (𝓡 n) ∞ Y]
    [T2Space Y] [T2Space (TangentBundle (𝓡 n) Y)] [SigmaCompactSpace Y] [ConnectedSpace Y]
    (G : SmoothRiemannianMetric (𝓡 n) Y) (hG : RiemannianMetricComplete G)
    (hRicY : ∀ z (w : TangentSpace (𝓡 n) z), ricciTensor G z w w = 0)
    {Z : Type*} [MetricSpace Z] (b : Y) {v₀ : ℝ} (hv₀ : 0 < v₀) :
    let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
    letI : TopologicalSpace.MetrizableSpace Y := Manifold.metrizableSpace (𝓡 n) Y
    letI : PseudoMetricSpace Y := G.toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v₀ ≤
      riemannianVolumeMeasure (𝓡 n) (M i) (g i) (riemannianBallOf (g i) (p i) 1)) →
    TendstoPointedGromovHausdorff M x b →
    (Y ≃ᵢ WithLp 2 (Euc k × Z)) →
      (∃ e : Y ≃ᵢ Euc n, e b = 0) ∧ ∀ z : Y, ellipticHarmonicRadius G (1 / 2) 2 z = ⊤ := by
  have hn : 0 < n := by omega
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
  let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
  let : TopologicalSpace.MetrizableSpace Y := Manifold.metrizableSpace (𝓡 n) Y
  let : PseudoMetricSpace Y := G.toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  dsimp only
  intro hv hlim e
  have hRic₀ : RicciBoundedBelow G 0 := by
    intro z w
    simp only [zero_mul, hRicY, le_refl]
  obtain ⟨c, hc, hvol⟩ := exists_volume_growth_of_moving_center_pointed_blowup
    (by omega) M g hg p x hx hRic ht ht0 G hG hRic₀ b hv₀ hv hlim
  exact exists_pointed_euclidean_isometry_of_complete_ricciFlat_product_volume_growth
    hd G hG hRicY b hc hvol e

end DifferentialGeometry
