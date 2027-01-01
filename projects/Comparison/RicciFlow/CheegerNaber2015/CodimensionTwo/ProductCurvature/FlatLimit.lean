import RicciFlow.CheegerNaber2015.CodimensionTwo.ProductCurvature.Rigidity
import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicCoordinates.FlatRigidity
import RicciFlow.CheegerNaber2015.CodimensionTwo.Growth.SmoothTransfer

/-! The Euclidean identification of a complete smooth Ricci-flat codimension-two blowup. -/
noncomputable section
open Bundle Manifold MeasureTheory Metric WithLp
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Connection Geometry.Curvature Geometry.Riemannian Integral.Measure HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  {Y : Type*} [MetricSpace Y]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Once the actual smooth complete Ricci-flat limit metric and its metric splitting have
been identified, Euclidean volume growth gives a pointed global Euclidean isometry and
infinite uniformly elliptic harmonic radius at every point. -/
theorem exists_pointed_euclidean_isometry_of_complete_ricciFlat_product_volume_growth
    {k : ℕ} (hd : n = k + 2) (g : SmoothRiemannianMetric (𝓡 n) M)
    (hg : RiemannianMetricComplete g) (hRic : ∀ x (v : TangentSpace (𝓡 n) x),
      ricciTensor g x v v = 0) (p : M) {v : ℝ} (hv : 0 < v)
    (hvol : ∀ R : ℝ, 0 < R → ENNReal.ofReal (v * R ^ n) ≤
      riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g p R)) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    (M ≃ᵢ WithLp 2 (Euc k × Y)) →
      (∃ e : M ≃ᵢ Euc n, e p = 0) ∧ ∀ x : M, ellipticHarmonicRadius g (1 / 2) 2 x = ⊤ := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  intro e
  have hn : 0 < n := by omega
  have he : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by omega⟩
  have hflat (x : M) (a b c : TangentSpace (𝓡 n) x) : riemannOp (LeviCivita g) x a b c = 0 := by
    let : RiemannianBundle (fun z : M => TangentSpace (𝓡 n) z) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (Euc n) (fun z : M => TangentSpace (𝓡 n) z) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro z v w; rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
    let : CompleteSpace M := hg.complete
    let : MetricSpace M := EMetricSpace.toMetricSpace (fun z w => riemannianEDistOf_ne_top g z w)
    let : IsRiemannianManifold (𝓡 n) M := ⟨fun _ _ => rfl⟩
    have hEnorm : IsMetricNorm g := fun z v =>
      tensor0SBundle_enorm_eq_riemannianBundle_enorm g z v
    let e' : M ≃ᵢ WithLp 2 (Euc k × Y) :=
      { toEquiv := e.toEquiv, isometry_toFun := fun z w => e.isometry z w }
    rw [riemannOp_eq_zero_of_ricciFlat_metric_euclidean_product (he.trans hd) g hEnorm hRic e' x]
    rfl
  refine ⟨?_, ellipticHarmonicRadius_eq_top_of_complete_flat_volume_growth hn g hg hflat p hv hvol⟩
  let P (m : ℕ) : Prop := ∃ J : Diffeomorph (𝓡 m) (𝓡 n) (Euc m) M ∞,
    Diffeomorph.pullbackMetricCross g J = Geometry.standardEuclideanMetric _
  obtain ⟨J, hJ⟩ : P n := (congrArg P he).mp
    (exists_euclidean_diffeomorph_of_complete_flat_volume_growth g hg hflat p hv
      (by simpa only [he] using hvol))
  let E : Euc n ≃ᵢ M :=
    { toEquiv := J.toEquiv
      isometry_toFun := fun a b => by
        change riemannianEDistOf g (J a) (J b) = edist a b
        rw [← riemannianEDistOf_pullbackMetricCross, hJ,
          Geometry.riemannianEDistOf_standardEuclideanMetric] }
  exact ⟨E.symm.trans (IsometryEquiv.addRight (-(E.symm p))), by simp⟩

end DifferentialGeometry
