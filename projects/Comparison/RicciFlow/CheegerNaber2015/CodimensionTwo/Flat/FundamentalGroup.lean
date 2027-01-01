import RicciFlow.CheegerNaber2015.CodimensionTwo.Flat.DeckGrowth
import RicciFlow.Geometry.Comparison.BishopGromov
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CoverBallVolume
import DifferentialGeometry.Geometry.Metric.UniversalCover.DeckIsometryGlobal
import DifferentialGeometry.Geometry.Metric.UniversalCover.Curvature
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-! Nonnegative Ricci curvature and Euclidean volume growth force finite fundamental group. -/

noncomputable section
open Bundle Manifold MeasureTheory Metric Set
open scoped Topology ENNReal Manifold ContDiff

namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.Topology Geometry.Riemannian.Topology.UniversalCover
  Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers Geometry.Curvature
  Geometry.Connection
  Integral.Measure PDE.RicciFlow.Perelman.KappaSolutions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A complete manifold with nonnegative Ricci curvature and Euclidean-order
volume growth at a basepoint has finite fundamental group. -/
theorem finite_fundamentalGroup_of_ricciBoundedBelow_zero_volume_growth
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hRic : RicciBoundedBelow g 0) (p : M) {v : ℝ} (hv : 0 < v)
    (hvol : ∀ R : ℝ, 0 < R → ENNReal.ofReal (v * R ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p R)) : Finite (FundamentalGroup M p) := by
  let : Inhabited M := ⟨p⟩
  let : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := I)
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let X := UniversalCover M
  let ĝ := liftedMetric (I := I) g
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : RegularSpace X := uc_regularSpace (M := M) I
  let : PseudoMetricSpace X := ĝ.toPseudoMetricSpace
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact H X
  let μ := riemannianVolumeMeasure I X ĝ
  let ν := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure ĝ
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace H X
  let : TopologicalSpace.MetrizableSpace X := Manifold.metrizableSpace I X
  let x : X := ⟨p, Path.Homotopic.Quotient.refl p⟩
  let projection :=  (proj : X → M)
  have hπ : IsLocalHomeomorph projection := isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    (proj_isCoveringMap (X := M)).isCoveringMapOn.isLocalHomeomorphOn
  let T (a : FundamentalGroup M (default : M)) : X ≃ᵢ X :=
    ⟨(deckDiffeo (I := I) a).toEquiv, by
      intro z w
      rw [ĝ.toPseudoMetricSpace_edist, ĝ.toPseudoMetricSpace_edist]
      exact universalCover_deck_isometry_of_liftedMetric g a z w⟩
  have hfree (z : X) : Function.Injective (fun a => T a z) := by
    intro a b h
    change (a • (z : UniversalCover M) : UniversalCover M) = b • z at h
    have he := congrArg (fun w : UniversalCover M => b⁻¹ • w) h
    change b⁻¹ • (a • (z : UniversalCover M)) = b⁻¹ • (b • z) at he
    rw [← mul_smul, inv_smul_smul] at he
    exact (inv_mul_eq_one.mp ((deckAct_eq_self_iff z).mp he)).symm
  have hball (R : ℝ) : ball x R = riemannianBallOf ĝ x R := by
    ext y
    change dist y x < R ↔ riemannianEDistOf ĝ x y < ENNReal.ofReal R
    rw [← edist_lt_ofReal, edist_comm, ĝ.toPseudoMetricSpace_edist]
  have hRicLift : RicciBoundedBelow ĝ 0 := by
    intro z w
    rw [ricciTensor_lifted_natural g z w w (chartRiemannBasisIdentity_holds ĝ z)
      (chartRiemannBasisIdentity_holds g (proj z)), zero_mul]
    simpa only [zero_mul] using hRic (proj z) w
  have hcomplete : RiemannianMetricComplete ĝ := liftedMetric_complete g hg
  apply CheegerNaber2015.finite_of_deck_isometries_of_volume_growth μ ν hπ
    (universalCover_volume_image_le g) T (fun a z => proj_deckAct a z) hfree x
    (Module.finrank ℝ E) hv (euclideanUnitBallVolume_pos _).le
  · intro R hR
    rw [hball R, universalCover_image_ball_liftedMetric g x R hR]
    exact hvol R hR
  · intro R hR
    have hb := (riemannianBallOf_volume_model_comparison ĝ hcomplete 0
      (by simpa only [mul_zero] using hRicLift) x hR le_rfl (by simp)).2
    rw [hball R, ← modelVolume_zero _ R
      (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))]
    exact hb

end DifferentialGeometry
