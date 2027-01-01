import RicciFlow.CheegerNaber2015.CodimensionTwo.SecondaryBubble.PointPicking
import RicciFlow.CheegerNaber2015.CodimensionTwo.SecondaryBubble.Euclidean

/-! Intrinsic curvature and harmonic chart bounds on original or rescaled pointed sequences. -/
noncomputable section
open Manifold Metric Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Curvature
  Tensor0SBundle HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]

/-- The geometric data common to the primary and secondary Euclidean blowups
in the contradiction for the harmonic radius. -/
structure IsEuclideanUnitHarmonicRadiusLimit (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (p : ∀ i, M i) : Prop where
  complete : ∀ i, RiemannianMetricComplete (g i)
  radius : ∀ i, ellipticHarmonicRadius (g i) (1 / 2) 2 (p i) = 1
  ricciLower : ∃ κ : ℕ → ℝ, Tendsto κ atTop (𝓝 0) ∧
    ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ) * κ i)
  localRicci : ∀ B : ℝ, ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, ∀ y ∈ riemannianBallOf (g i) (p i) B,
      Real.sqrt (normSq0S (g i) y 2 (metricRicciAt (g i) y)) ≤ η i
  pointed :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p (0 : Euc n)

/-- One positive chart radius works eventually at all points of the specified bounded ball. -/
def HasUniformEllipticHarmonicChartsOnBall (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (p : ∀ i, M i) (B : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ᶠ i in atTop, ∀ y ∈ riemannianBallOf (g i) (p i) B,
    HasEllipticChart (g i) (1 / 2) 2 y r

theorem IsEuclideanUnitHarmonicRadiusLimit.subsequence
    {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {p : ∀ i, M i}
    (H : IsEuclideanUnitHarmonicRadiusLimit g p) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    IsEuclideanUnitHarmonicRadiusLimit (fun i => g (σ i)) (fun i => p (σ i)) where
  complete i := H.complete (σ i)
  radius i := H.radius (σ i)
  ricciLower := by
    obtain ⟨κ, hκ, hR⟩ := H.ricciLower
    exact ⟨κ ∘ σ, hκ.comp hσ.tendsto_atTop, fun i => hR (σ i)⟩
  localRicci B := by
    obtain ⟨η, hη, hR⟩ := H.localRicci B
    exact ⟨η ∘ σ, hη.comp hσ.tendsto_atTop, hσ.tendsto_atTop.eventually hR⟩
  pointed := by
    let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    exact H.pointed.comp hσ.tendsto_atTop

/-- The global lower Ricci deficits in an actual metric blowup scale exactly by t². -/
theorem ricciBoundedBelow_rescaled_by_length {k : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Euc n) X] [IsManifold (𝓡 n) ∞ X] [T2Space X]
    (g : SmoothRiemannianMetric (𝓡 n) X) {κ t : ℝ} (ht : 0 < t)
    (hR : RicciBoundedBelow g (-(k : ℝ) * κ)) :
    RicciBoundedBelow (scaleMetric (t⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr ht)) g)
      (-(k : ℝ) * (κ * t ^ 2)) := by
  have h := hR.scaleMetric (t⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr ht))
  have he : -(k : ℝ) * κ / (t⁻¹ ^ 2) = -(k : ℝ) * (κ * t ^ 2) := by
    rw [inv_pow, div_inv_eq_mul]; ring
  rwa [he] at h

end DifferentialGeometry
