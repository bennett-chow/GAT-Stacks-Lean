import RicciFlow.CheegerNaber2015.FourManifold.OrbitVolume.RoundGroup
import RicciFlow.CheegerNaber2015.FourManifold.QuotientCone.OriginalLimit

/-! Original four-dimensional cone limits have spherical groups of uniformly bounded order. -/
noncomputable section
open Set Metric Filter MeasureTheory Manifold
open scoped ENNReal Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open Integral.Measure DifferentialGeometry.Geometry Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle
local notation "V" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Section 8 group order at an actual noncollapsed four-dimensional cone tip.
The same smooth link, round group and radial isometry realize the sharp comparison. -/
theorem exists_bounded_round_group_of_cone_limit
    (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
    [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ δ i)
    {v : ℝ} (hv : 0 < v) {Z : Type} [MetricSpace Z] [CompactSpace Z] :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) (M i) (g i)
      (riemannianBallOf (g i) (p i) 1)) →
    TendstoPointedGromovHausdorff M p (SplitCone.vertex : SplitCone 0 Z) →
    ∃ S : SplitCone.SmoothAngularLink 4 0 3 Z,
      letI := S.linkAtlas
      letI := S.linkManifold
      ∃ (Q : RoundSphereQuotient.{0,0} V 3) (e : Z ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q),
        Diffeomorph.pullbackMetricCross Q.gQuot e = S.linkMetric ∧
        (Nat.card Q.Γ : ℝ) * v ≤ euclideanUnitBallVolume 4 ∧
        Nat.card Q.Γ ≤ ⌊euclideanUnitBallVolume 4 / v⌋₊ ∧
        letI := deckFintype Q
        ∃ F : EuclideanCone Z ≃ᵢ euclideanOrbitSpace Q.ρ.range,
          F .vertex = orbitProjection Q.ρ.range 0 ∧ ∀ (r : Ioi (0 : ℝ)) z,
            F (.ray r z) = quotientRay Q ⟨r.val,r.property⟩ (e z) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hGH
  obtain ⟨S,Q,e,he,F,hvtx,hF⟩ := exists_orbit_isometry_of_codimensionFour_cone_limit
    (n := 4) (by decide) M g hg p hδ hRic hv SplitCone.vertex hvol hGH
  let := S.linkAtlas
  let := S.linkManifold
  let := deckFintype Q
  have hlim : TendstoPointedGromovHausdorff M p (orbitProjection Q.ρ.range 0) := by
    rw [← hvtx]
    exact hGH.map_target_isometryEquiv ((SplitCone.zeroIsometry Z).trans F)
  have hc := round_group_order_mul_noncollapse_le Q M g hg p hδ hRic hv.le hvol hlim
  exact ⟨S,Q,e,he,hc,Nat.le_floor ((le_div_iff₀ hv).mpr hc),F,hvtx,hF⟩

end DifferentialGeometry.FourManifold
