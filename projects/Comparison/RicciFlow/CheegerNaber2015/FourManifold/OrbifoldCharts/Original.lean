import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldNecks.BoundedRegion
import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldCharts.MetricData
import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldCharts.Quotient

/-! Topological orbifold charts at all points of the original four-dimensional Ricci limit. -/
noncomputable section
open Set Filter Metric Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Curvature Tensor0SBundle
  Integral.Measure Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers VolumeScales
local notation "V" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩

/-- Every point of a bounded original limit region has a based neighborhood homeomorphic
to an open neighborhood of the vertex of a genuine finite orthogonal quotient of Euclidean
four-space. The finite catalogue is chosen before the original manifolds and the limit. -/
theorem exists_topological_quotient_neighborhoods_in_bounded_limit {v D : ℝ}
    (hv : 0 < v) (hD : 0 ≤ D) :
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
      ∀ (X : Type*) [MetricSpace X] [ProperSpace X] (p : X),
      letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
        fun _ => Manifold.metrizableSpace (𝓡 4) _
      letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      TendstoPointedGromovHausdorff M o p → ∀ x ∈ closedBall p D,
      ∃ Q ∈ models, letI := deckFintype Q
        HasTopologicalQuotientNeighborhood Q x := by
  obtain ⟨models,H⟩ := exists_inward_charts_at_bounded_limit_points hv hD
  refine ⟨models,?_⟩
  intro M _ _ _ _ _ _ _ g hg o hRic
  let : ∀ i, MeasurableSpace (M i) := fun _ => borel _
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol X _ _ p
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim x hx
  obtain ⟨α,_,Q,hQ,σ,N,_,hN,q,⟨C⟩,hP⟩ := H M g hg o hRic hvol X p hlim x hx
    (1/4) (by norm_num) 0
  choose P hchart using hP
  let := deckFintype Q
  let a i := dyadicRadius (α+N i)
  have ha : Tendsto a atTop (𝓝 0) := by
    have hh : Tendsto dyadicRadius atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    apply hh.comp
    exact tendsto_atTop_mono (fun i => Nat.le_add_left _ _) hN.tendsto_atTop
  have Hf := isInwardMetricCover_cartesianPoints hchart ha (fun i => (dyadicRadius_pos _).le)
    (by norm_num)
  exact ⟨Q,hQ,Hf.hasTopologicalQuotientNeighborhood C ha (dyadicRadius_pos α) (by norm_num)⟩

end DifferentialGeometry.FourManifold
