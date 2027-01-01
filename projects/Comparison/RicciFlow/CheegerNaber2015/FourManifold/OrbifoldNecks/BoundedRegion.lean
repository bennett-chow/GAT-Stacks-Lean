import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldNecks.Original
import RicciFlow.CheegerNaber2015.RegularConvergence.FiniteCover.Comparisons
import RicciFlow.CheegerNaber2015.CodimensionTwo.CircleRigidity.Noncollapse

/-! Original single-quotient charts centered at any prescribed point of the metric limit. -/
noncomputable section
open Set Filter Metric Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Curvature Tensor0SBundle
  Integral.Measure Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
local notation "V" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩

/-- Every point of the limit in the original bounded region admits one fixed quotient
model for the original inward annuli, in the very same sequence of marked comparisons.
The outer radius is fixed while the inner radii approach zero. -/
theorem exists_inward_charts_at_bounded_limit_points {v D : ℝ} (hv : 0 < v) (hD : 0 ≤ D) :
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
      ∀ ε > (0:ℝ), ∀ A : ℕ, ∃ α ≥ A, ∃ Q ∈ models,
        ∃ σ N : ℕ → ℕ, StrictMono σ ∧ StrictMono N ∧ ∃ q : ∀ i, M (σ i),
          Nonempty (ExpandingPointedComparisons q x) ∧ ∀ i, ∃ P,
            IsInwardQuotientChart (g (σ i)) (q i) Q
              (VolumeScales.dyadicRadius (α + N i)) (VolumeScales.dyadicRadius α) ε P := by
  obtain ⟨w,hw,hmove⟩ := exists_lower_unit_volume_at_bounded_distance (n := 4) (by decide)
    (D := D+2) (by linarith) hv
  obtain ⟨models,H⟩ := exists_inward_quotient_charts_on_original_subsequence hw
  refine ⟨models,?_⟩
  intro M _ _ _ _ _ _ _ g hg o hRic
  let : ∀ i, MeasurableSpace (M i) := fun _ => borel _
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol X _ p
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim x hx ε hε A
  obtain ⟨σ,hσ,q,hq,hrec⟩ := hlim.exists_recentered_subsequence x
  have hmass i := hmove (g (σ i)) (hg _) (o (σ i)) (q i)
    ((hq i).trans (by linarith [mem_closedBall.mp hx]))
    (by simpa using ricciBoundedBelow_of_metricRicci_norm_le (g (σ i)) 3 (hRic _)) (hvol (σ i))
  obtain ⟨α,hα,Q,hQ,ψ,N,hψ,hN,hP⟩ := H (fun i => M (σ i))
    (fun i => g (σ i)) (fun i => hg _) q (fun i => hRic _) hmass ε hε A
  obtain ⟨τ,hτ,C⟩ := (hrec.comp hψ.tendsto_atTop).exists_expandingPointedComparisons
  exact ⟨α,hα,Q,hQ,σ ∘ ψ ∘ τ,N ∘ τ,hσ.comp (hψ.comp hτ),hN.comp hτ,
    fun i => q (ψ (τ i)),C,fun i => hP (τ i)⟩

end DifferentialGeometry.FourManifold
