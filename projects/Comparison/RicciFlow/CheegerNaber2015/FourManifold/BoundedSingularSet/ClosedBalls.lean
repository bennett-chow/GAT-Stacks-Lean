import RicciFlow.CheegerNaber2015.FourManifold.BoundedSingularSet.MovingUnit
import RicciFlow.CheegerNaber2015.FourManifold.BoundedSingularSet.BallNets
import Mathlib.Data.Set.Card.Arithmetic

/-! # Uniform count on closed bounded balls in original four-dimensional Ricci limits -/
noncomputable section
open Manifold Set Filter Metric MeasureTheory
open scoped Topology ContDiff Manifold ENNReal NNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)
universe u

/-- The singular-point count in a closed ball of radius R depends only on R and the original
unit-ball volume lower bound. Compact limits of bounded diameter obey the same global bound. -/
theorem exists_uniform_bounded_ball_singular_count {v R : ℝ} (hv : 0 < v) (hR : 0 ≤ R) :
    ∃ N : ℕ, ∀ (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
      [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
      [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
      [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i))
      (_hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i),
      (∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ 3) →
      ∀ (X : Type u) [MetricSpace X] [ProperSpace X] (o : X),
      letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
        fun _ => Manifold.metrizableSpace (𝓡 4) _
      letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
      letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
      (∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) (M i) (g i)
        (riemannianBallOf (g i) (p i) 1)) →
      TendstoPointedGromovHausdorff M p o →
        (singularLocus 4 X ∩ closedBall o R).encard ≤ N := by
  classical
  obtain ⟨L, HL⟩ := exists_uniform_moving_unit_singular_bound.{u} hv hR
  let K := ricciBallCoverNumber 4 1 (R+1) (1/8)
  refine ⟨K * L, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic X _ _ o
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MetricSpace (M i) := fun _ => .ofT0PseudoMetricSpace _
  let : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hlim
  have hlow (i : ℕ) : RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(1^2))) := by
    have h := ricciBoundedBelow_of_metricRicci_norm_le (g i) 3 (by simpa using hRic i)
    simpa using h
  obtain ⟨F, hF, hnet⟩ := hasBallNet_of_ricci_limit g hg p zero_le_one hR hlow o hlim
  let A (y : closedBall o R) := singularLocus 4 X ∩ ball (y : X) 1
  have hsub : singularLocus 4 X ∩ closedBall o R ⊆ ⋃ y ∈ F, A y := by
    rintro x ⟨hxs, hxb⟩
    obtain ⟨y, hy, hxy⟩ := hnet ⟨x, hxb⟩
    have hd : dist x (y : X) < 1/2 := hxy
    exact mem_iUnion₂.mpr ⟨y, hy, hxs, mem_ball.mpr (by linarith)⟩
  have hA (y : closedBall o R) : (A y).encard ≤ L :=
    HL M g hg p hRic X o hvol hlim y y.property
  have hK : F.card ≤ K := by simpa [K] using hF
  calc
    _ ≤ (⋃ y ∈ F, A y).encard := Set.encard_mono hsub
    _ ≤ ∑ y ∈ F, (A y).encard := F.set_encard_biUnion_le A
    _ ≤ ∑ _y ∈ F, (L : ℕ∞) := Finset.sum_le_sum fun y _ => hA y
    _ = ((F.card * L : ℕ) : ℕ∞) := by simp [nsmul_eq_mul]
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_right L hK

end DifferentialGeometry.FourManifold
