import RicciFlow.CheegerNaber2015.FourManifold.BoundedSingularSet.ClosedBalls
import Mathlib.Topology.DiscreteSubset

/-! # The singular set of a noncollapsed four-dimensional two-sided Ricci limit is discrete -/
noncomputable section
open Manifold Set Filter Metric MeasureTheory
open scoped Topology ContDiff Manifold ENNReal NNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)
universe u

/-- Finiteness on all bounded balls excludes every accumulation point in the ambient space. -/
theorem isClosed_and_isDiscrete_of_finite_bounded_inter {X : Type*} [MetricSpace X]
    (S : Set X) (o : X) (hS : ∀ R : ℝ, 0 ≤ R → (S ∩ closedBall o R).Finite) :
    IsClosed S ∧ IsDiscrete S := by
  apply compl_mem_codiscrete_iff.mp
  apply mem_codiscrete_iff_forall_mem_nhdsNE.mpr
  intro x
  have hT := hS (dist x o + 1) (by positivity)
  have h := mem_codiscrete_iff_forall_mem_nhdsNE.mp hT.compl_mem_codiscrete x
  have hball : ball x 1 ∈ 𝓝[≠] x := nhdsWithin_le_nhds (ball_mem_nhds _ zero_lt_one)
  filter_upwards [h, hball] with y hy hyb
  intro hys
  exact hy ⟨hys, (dist_triangle y x o).trans (by linarith [mem_ball.mp hyb])⟩

/-- All singular points are isolated, the singular set is closed, and it is finite on every
compact subset. These conclusions refer to the pointed metric limit itself. -/
theorem singularLocus_isClosed_isDiscrete_finite_on_compacts {v : ℝ} (hv : 0 < v) :
    ∀ (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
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
        IsClosed (singularLocus 4 X) ∧ IsDiscrete (singularLocus 4 X) ∧
          ∀ K : Set X, IsCompact K → (singularLocus 4 X ∩ K).Finite := by
  intro M _ _ _ _ _ _ _ g hg p hRic X _ _ o
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MetricSpace (M i) := fun _ => .ofT0PseudoMetricSpace _
  let : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hlim
  have hfin (R : ℝ) (hR : 0 ≤ R) : (singularLocus 4 X ∩ closedBall o R).Finite := by
    obtain ⟨_, H⟩ := exists_uniform_bounded_ball_singular_count.{u} hv hR
    exact finite_of_encard_le_coe (H M g hg p hRic X o hvol hlim)
  obtain ⟨hc, hd⟩ := isClosed_and_isDiscrete_of_finite_bounded_inter _ _ hfin
  refine ⟨hc, hd, ?_⟩
  intro K hK
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 o
  exact (hfin R hR.le).subset (inter_subset_inter_right _ hKR)

end DifferentialGeometry.FourManifold
