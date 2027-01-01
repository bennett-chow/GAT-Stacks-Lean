import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldTangents.Centered
import RicciFlow.CheegerNaber2015.CodimensionTwo.CircleRigidity.Noncollapse

/-! Finite orthogonal quotient models for all metric tangents in a bounded original limit region. -/
noncomputable section
open Set Filter Metric Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Curvature Tensor0SBundle
  Integral.Measure Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
local notation "V" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩

/-- All proper metric tangents at every point of a prescribed bounded region are
globally isometric, with basepoint, to one of finitely many genuine spherical quotients
of Euclidean four-space. The list depends only on the original noncollapse and region size. -/
theorem exists_finite_quotients_for_bounded_region_tangents {v D : ℝ} (hv : 0 < v) (hD : 0 ≤ D) :
    ∃ models : Finset (RoundSphereQuotient.{0,0} V 3),
    ∀ (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
      [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
      [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
      [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i))
      (_hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
      (_hRic : ∀ i x, Real.sqrt (normSq0S (g i) x 2 (metricRicciAt (g i) x)) ≤ 3),
      letI : ∀ i, MeasurableSpace (M i) := fun _ => borel _
      letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
      (∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) _ (g i)
        (riemannianBallOf (g i) (o i) 1)) →
      ∀ (X : Type*) [MetricSpace X] (p : X),
      letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
        fun _ => Manifold.metrizableSpace (𝓡 4) _
      letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      TendstoPointedGromovHausdorff M o p → ∀ x ∈ closedBall p D,
      ∀ (Y : Type*) [MetricSpace Y] [ProperSpace Y] (b : Y),
      IsTangentCone x b → ∃ Q ∈ models, letI := deckFintype Q
        ∃ F : Y ≃ᵢ euclideanOrbitSpace Q.ρ.range, F b = orbitProjection Q.ρ.range 0 := by
  obtain ⟨w,hw,hmove⟩ := exists_lower_unit_volume_at_bounded_distance (n := 4) (by decide)
    (D := D+2) (by linarith) hv
  obtain ⟨models,H⟩ := exists_finite_quotients_for_centered_tangents hw
  refine ⟨models,?_⟩
  intro M _ _ _ _ _ _ _ g hg o hRic
  let : ∀ i, MeasurableSpace (M i) := fun _ => borel _
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol X _ p
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim x hx Y _ _ b ht
  obtain ⟨σ,_,q,hq,hrec⟩ := hlim.exists_recentered_subsequence x
  have hmass i := hmove (g (σ i)) (hg _) (o (σ i)) (q i)
    ((hq i).trans (by linarith [mem_closedBall.mp hx]))
    (by simpa using ricciBoundedBelow_of_metricRicci_norm_le (g (σ i)) 3 (hRic _)) (hvol (σ i))
  exact H (fun i => M (σ i)) (fun i => g (σ i)) (fun i => hg _) q (fun i => hRic _)
    hmass X x hrec Y b ht

end DifferentialGeometry.FourManifold
