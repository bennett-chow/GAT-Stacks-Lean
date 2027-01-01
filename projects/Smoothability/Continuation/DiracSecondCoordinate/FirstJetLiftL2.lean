import Continuation.DiracSecondCoordinate.Donor.FirstJetLift
import Continuation.SpinCCompatibility.Donor.DiracCutoffBound

/-! Actual first-jet L2 reconstruction from the original compact-chart volume comparison. -/
noncomputable section
namespace IndexTheory.Index.FirstJetLift
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH2
open ChartTestReconstruction
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [SecondCountableTopology F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  Spin4.volumeFinite g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  Spin4.volumeOpenPositive g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [SecondCountableTopology F] [∀ (x : M), IsScalarTower ℝ ℂ (V x)] [UnitaryAtlas F V] in
/-- The actual first-jet lift has support in the original cutoff support. -/
theorem firstJetLift_tsupport_norm (g : SmoothRiemannianMetric I M) (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt F V b).baseSet)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) (v : EuStd) :
    tsupport (fun x => ‖toSection I _ (firstJetLift I g a b hχ ha hb s v) x‖) ⊆
      tsupport χ := by
  exact (Spin4.WeakChartTranspose4.bundleTest_tsupport a b
    (firstJetModel I a b χ (toSection I _ s) v)
    (firstJetModel_contDiff I a b hχ ha hb (toSection I _ s) v)
    (firstJetModel_hasCompactSupport I a b ha (toSection I _ s) v)
    (firstJetModel_target I a b ha (toSection I _ s) v)
    ((firstJetModel_inverse_support I a b ha (toSection I _ s) v).trans hb)).trans
      (firstJetModel_inverse_support I a b ha (toSection I _ s) v)

omit [∀ (x : M), IsScalarTower ℝ ℂ (V x)] in
/-- Direct reverse-volume reconstruction controls the actual L2 lift by its
original directional coordinate. No outer multiplier or completed chart map. -/
theorem exists_firstJetLift_norm_le_derivative_direct (g : SmoothRiemannianMetric I M)
    (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt F V b).baseSet) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g),
      ∀ v : EuStd, ‖firstJetLift I g a b hχ ha hb s v‖ ≤
        K * ‖HermitianSectionH1.derivativeL2Linear I a b hχ ha hb v (toSection I _ s)‖ := by
  obtain ⟨K,hK,hrec⟩ := Spin4.DiracChartEstimate4.exists_smooth_norm_le_pushed_sectionCoordinates
    (F := F) (V := V) g a b (isClosed_tsupport χ).isCompact ha hb
  refine ⟨K,hK,?_⟩
  intro s v
  have h := hrec (firstJetLift I g a b hχ ha hb s v)
    (firstJetLift_tsupport_norm I g a b hχ ha hb s v)
  have hc := firstJetLift_coordinates I g a b hχ ha hb s v (fun _ => 1) (fun _ _ => rfl)
  have he : pushed I a (Spin4.DiracChartEstimate4.sectionCoordinates b
      (toSection I _ (firstJetLift I g a b hχ ha hb s v))) =
        fun y => fderiv ℝ (chartCoordinatesLinear I a b χ (toSection I _ s)) y v := by
    have hunit : cutoffCoordinates I b (fun _ => 1)
        (toSection I _ (firstJetLift I g a b hχ ha hb s v)) =
        Spin4.DiracChartEstimate4.sectionCoordinates b
          (toSection I _ (firstJetLift I g a b hχ ha hb s v)) := by
      funext x
      exact one_smul ℝ _
    exact (congrArg (pushed I a) hunit).symm.trans hc
  rw [he] at h
  simpa only [HermitianSectionH1.derivativeL2Linear, LinearMap.coe_mk,
    AddHom.coe_mk, Lp.norm_toLp] using h

end IndexTheory.Index.FirstJetLift
