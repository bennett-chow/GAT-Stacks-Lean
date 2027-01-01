import RicciFlow.CheegerNaber2015.CodimensionTwo.MaximalVolume.Lines
import RicciFlow.CheegerNaber2015.CodimensionTwo.MaximalVolume.Recenter
import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicCoordinates.FlatRigidity

/-! A complete nonnegatively Ricci curved manifold with maximal Euclidean growth
is smoothly and metrically Euclidean, with infinite elliptic harmonic radius. -/
noncomputable section
open Set Bundle Manifold Filter MeasureTheory Metric
open scoped Topology Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Integral.Measure Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Connection Geometry.Curvature HarmonicRadius

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Maximal Euclidean volume growth at one basepoint forces the full Riemann curvature
operator to vanish on the original smooth complete manifold. -/
theorem riemannOp_eq_zero_of_maximal_euclidean_volume_growth (hn : 2 ≤ n)
    (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g)
    (hRic : RicciBoundedBelow g 0) (p : M)
    (hV : ∀ᶠ R : ℝ in atTop, ENNReal.ofReal (euclideanUnitBallVolume n * R ^ n) ≤
      riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g p R))
    (x : M) (a b v : TangentSpace (𝓡 n) x) : riemannOp (LeviCivita g) x a b v = 0 := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : RiemannianBundle (fun z : M => TangentSpace (𝓡 n) z) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Euc n) (fun z : M => TangentSpace (𝓡 n) z) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro z u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : CompleteSpace M := hg.complete
  let : MetricSpace M := EMetricSpace.toMetricSpace (fun z w => riemannianEDistOf_ne_top g z w)
  let : IsRiemannianManifold (𝓡 n) M := ⟨fun _ _ => rfl⟩
  have hN : IsMetricNorm g := fun z w => tensor0SBundle_enorm_eq_riemannianBundle_enorm g z w
  have hd : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by omega⟩
  apply riemannOp_eq_zero_of_full_segmentDom g hN hRic _ x a b v
  intro z
  apply segmentDom_eq_univ_of_maximal_ball_volumes g hN z (by omega) hRic
  intro R hR
  have hlow := volume_lower_at_all_centers_of_eventually_volume_growth g hg hRic p
    (by simpa only [hd] using hV) z hR
  let : MeasurableSpace (Euc n) := borel _
  let : BorelSpace (Euc n) := ⟨rfl⟩
  rw [Measure.addHaar_ball_of_pos volume 0 hR, volume_unitBall_eq_ofReal_euclideanUnitBallVolume,
    ← ENNReal.ofReal_mul (pow_nonneg hR.le _), hd, mul_comm]
  simpa only [hd, riemannianBallOf, riemannianEDistOf_eq_riemannianEDist g hN] using hlow

/-- Smooth Euclidean rigidity, including the harmonic radius of the normalized
secondary bubble. A sharp asymptotic lower bound at one center suffices. -/
theorem exists_euclidean_diffeomorph_of_maximal_volume_growth (hn : 2 ≤ n)
    (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g)
    (hRic : RicciBoundedBelow g 0) (p : M)
    (hV : ∀ᶠ R : ℝ in atTop, ENNReal.ofReal (euclideanUnitBallVolume n * R ^ n) ≤
      riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g p R)) :
    (∃ J : Diffeomorph (𝓡 n) (𝓡 n) (Euc n) M ∞,
      Diffeomorph.pullbackMetricCross g J = Geometry.standardEuclideanMetric _) ∧
      ∀ x : M, ellipticHarmonicRadius g (1 / 2) 2 x = ⊤ := by
  have he : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by omega⟩
  have hflat := riemannOp_eq_zero_of_maximal_euclidean_volume_growth hn g hg hRic p hV
  have hlow (R : ℝ) (hR : 0 < R) := volume_lower_at_all_centers_of_eventually_volume_growth
    g hg hRic p (by simpa only [he] using hV) p hR
  let P (d : ℕ) : Prop := ∃ J : Diffeomorph (𝓡 d) (𝓡 n) (Euc d) M ∞,
    Diffeomorph.pullbackMetricCross g J = Geometry.standardEuclideanMetric _
  obtain ⟨J, hJ⟩ : P n := (congrArg P he).mp
    (exists_euclidean_diffeomorph_of_complete_flat_volume_growth g hg hflat p
      (euclideanUnitBallVolume_pos n) hlow)
  exact ⟨⟨J, hJ⟩, ellipticHarmonicRadius_eq_top_of_euclidean_diffeomorph g J hJ⟩

end DifferentialGeometry
