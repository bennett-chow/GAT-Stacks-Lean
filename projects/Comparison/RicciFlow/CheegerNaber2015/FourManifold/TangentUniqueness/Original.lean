import RicciFlow.CheegerNaber2015.FourManifold.TangentUniqueness.Stable
import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldTangents.BoundedRegion
import RicciFlow.CheegerNaber2015.RicciLimits.Dimension.PrescribedTangents

/-! The unique marked spherical quotient tangent of a noncollapsed four-dimensional limit. -/
noncomputable section
open Set Filter Metric Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Curvature Tensor0SBundle
  Integral.Measure Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
local notation "V" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩

/-- Each point has one spherical quotient as its metric tangent, approached along
every sequence of shrinking radii. One finite list suffices on a bounded region of
any original pointed limit, with dependence only on noncollapse and the region size. -/
theorem exists_unique_marked_quotient_tangent_in_bounded_region
    {v D : ℝ} (hv : 0 < v) (hD : 0 ≤ D) :
    ∃ models : Finset (RoundSphereQuotient.{0, 0} V 3),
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
      ∃ Q ∈ models, letI := deckFintype Q
        (∀ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i), Tendsto r atTop (𝓝 0) →
          TendstoPointedGromovHausdorff
            (fun i => RescaledSpace ⟨(r i)⁻¹,inv_pos.mpr (hr i)⟩ X)
            (fun _ => x) (orbitProjection Q.ρ.range 0)) ∧
        ∀ (Y : Type*) [MetricSpace Y] [ProperSpace Y] (b : Y), IsTangentCone x b →
          ∃ F : Y ≃ᵢ euclideanOrbitSpace Q.ρ.range, F b = orbitProjection Q.ρ.range 0 := by
  obtain ⟨models,H⟩ := exists_finite_quotients_for_bounded_region_tangents hv hD
  refine ⟨models,?_⟩
  intro M _ _ _ _ _ _ _ g hg o hRic
  let : ∀ i, MeasurableSpace (M i) := fun _ => borel _
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol X _ p
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim x hx
  have hsmall : HasQuotientRescalingSubsequences x models := by
    intro r hr hr₁ hr₀
    obtain ⟨φ,hφ,Y,mY,pY,b,ht⟩ := exists_prescribed_rescaling_limit (by decide : 0 < 4)
      M g hg (fun i => by simpa using ricciBoundedBelow_of_metricRicci_norm_le (g i) 3 (hRic i))
      o p x hlim r hr hr₁
    have htan : IsTangentCone x b := ⟨r ∘ φ,fun i => hr _,hr₀.comp hφ.tendsto_atTop,ht⟩
    obtain ⟨Q,hQ,F,hF⟩ := H M g hg o hRic hvol X p hlim x hx Y b htan
    let := deckFintype Q
    exact ⟨φ,hφ,Q,hQ,hF ▸ ht.map_target_isometryEquiv F⟩
  obtain ⟨Q,hQ,hall⟩ := hsmall.exists_uniform_model
  let := deckFintype Q
  let := properSpace_euclideanOrbitSpace Q.ρ.range
  have hfull (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hr₀ : Tendsto r atTop (𝓝 0)) :
      TendstoPointedGromovHausdorff (fun i => RescaledSpace ⟨(r i)⁻¹,inv_pos.mpr (hr i)⟩ X)
        (fun _ => x) (orbitProjection Q.ρ.range 0) := by
    intro R hR ε hε
    obtain ⟨d,hd,Hd⟩ := hall R ε hR.le hε
    filter_upwards [hr₀.eventually_lt_const hd] with i hi
    exact (Hd ⟨r i,hr i⟩ hi).some.exists_pointed_openBall_map hR
  refine ⟨Q,hQ,hfull,?_⟩
  intro Y _ _ b ht
  obtain ⟨r,hr,hr₀,hTan⟩ := ht
  have hT : TendstoPointedGromovHausdorff (fun i => RescaledSpace ⟨(r i)⁻¹,inv_pos.mpr (hr i)⟩ X)
      (fun _ => x) b := hTan
  exact hT.exists_isometryEquiv (hfull r hr hr₀)

end DifferentialGeometry.FourManifold
