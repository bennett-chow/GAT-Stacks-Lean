import Continuation.SpinCCompatibility.Donor.SpinorL2Space4
import Continuation.DiracSecondCoordinate.Donor.CompactChartImage
import Continuation.DiracSecondCoordinate.Donor.ChartTestLift
import Continuation.DiracSecondCoordinate.Donor.SecondCoordinate

/-! Selected literal chart-derivative producers; no higher Sobolev carrier assumed. -/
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

/-- The actual first Euclidean coordinate derivative, returned to the original
base model using the fixed PC/GC coordinate equivalence. -/
def firstJetModel (a b : M) (χ : M → ℝ) (s : ContMDiffSection I F ∞ V) (v : EuStd) : E → F :=
  fun z => fderiv ℝ (chartCoordinatesLinear I a b χ s) (toEuclidean z) v

omit [T2Space M] [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] [UnitaryAtlas F V] in
theorem firstJetModel_contDiff (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt F V b).baseSet)
    (s : ContMDiffSection I F ∞ V) (v : EuStd) :
    ContDiff ℝ ∞ (firstJetModel I a b χ s v) :=
  (derivativeCoordinates_contDiff I a b hχ ha hb s v).comp toEuclidean.contDiff

omit [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [ContMDiffVectorBundle ∞ F V I]
  [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] [UnitaryAtlas F V] in
theorem firstJetModel_tsupport (a b : M) {χ : M → ℝ}
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (s : ContMDiffSection I F ∞ V) (v : EuStd) :
    tsupport (firstJetModel I a b χ s v) ⊆ (extChartAt I a) '' tsupport χ := by
  have hpre : tsupport (firstJetModel I a b χ s v) ⊆
      toEuclidean ⁻¹' tsupport (fun y => fderiv ℝ (chartCoordinatesLinear I a b χ s) y v) := by
    apply closure_minimal
    · intro z hz
      exact subset_tsupport _ hz
    · exact (isClosed_tsupport _).preimage toEuclidean.continuous
  intro z hz
  have hder := tsupport_fderiv_apply_subset ℝ v (hpre hz)
  obtain ⟨x,hx,hxz⟩ := pushed_tsupport_subset I a (isClosed_tsupport χ).isCompact ha
    (cutoffCoordinates_tsupport I b χ s) hder
  exact ⟨x,hx,toEuclidean.injective hxz⟩

omit [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [ContMDiffVectorBundle ∞ F V I]
  [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] [UnitaryAtlas F V] in
theorem firstJetModel_hasCompactSupport (a b : M) {χ : M → ℝ}
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (s : ContMDiffSection I F ∞ V) (v : EuStd) :
    HasCompactSupport (firstJetModel I a b χ s v) :=
  ((image_extChartAt_compact_subset_target_of_subset (I := I)
    (isClosed_tsupport χ).isCompact ha).1).of_isClosed_subset
      (isClosed_tsupport _) (firstJetModel_tsupport I a b ha s v)

omit [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [ContMDiffVectorBundle ∞ F V I]
  [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] [UnitaryAtlas F V] in
theorem firstJetModel_target (a b : M) {χ : M → ℝ}
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (s : ContMDiffSection I F ∞ V) (v : EuStd) :
    tsupport (firstJetModel I a b χ s v) ⊆ (extChartAt I a).target :=
  (firstJetModel_tsupport I a b ha s v).trans
    (image_extChartAt_compact_subset_target_of_subset (I := I) (isClosed_tsupport χ).isCompact ha).2

omit [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [ContMDiffVectorBundle ∞ F V I]
  [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] [UnitaryAtlas F V] in
theorem firstJetModel_inverse_support (a b : M) {χ : M → ℝ}
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (s : ContMDiffSection I F ∞ V) (v : EuStd) :
    (extChartAt I a).symm '' tsupport (firstJetModel I a b χ s v) ⊆ tsupport χ := by
  rintro x ⟨z,hz,rfl⟩
  obtain ⟨y,hy,rfl⟩ := firstJetModel_tsupport I a b ha s v hz
  have hys : y ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using ha hy
  simpa only [(extChartAt I a).left_inv hys] using hy

/-- Original smooth bundle section constructed from the actual first jet;
its existence does not assume any higher Sobolev or elliptic conclusion. -/
def firstJetLift (g : SmoothRiemannianMetric I M) (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt F V b).baseSet)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) (v : EuStd) :
    SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) :=
  liftTest I g a b (firstJetModel I a b χ (toSection I _ s) v)
    (firstJetModel_contDiff I a b hχ ha hb (toSection I _ s) v)
    (firstJetModel_hasCompactSupport I a b ha (toSection I _ s) v)
    (firstJetModel_target I a b ha (toSection I _ s) v)
    ((firstJetModel_inverse_support I a b ha (toSection I _ s) v).trans hb)

omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] [UnitaryAtlas F V] in
theorem firstJetLift_coordinates (g : SmoothRiemannianMetric I M) (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt F V b).baseSet)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) (v : EuStd)
    (η : M → ℝ) (hηone : ∀ x ∈ tsupport χ, η x = 1) :
    chartCoordinatesLinear I a b η (toSection I _ (firstJetLift I g a b hχ ha hb s v)) =
      fun y => fderiv ℝ (chartCoordinatesLinear I a b χ (toSection I _ s)) y v := by
  rw [firstJetLift, chartCoordinates_liftTest I g a b _ _ _ _ _ η
    (fun x hx => hηone x (firstJetModel_inverse_support I a b ha (toSection I _ s) v hx))]
  funext y
  simp only [firstJetModel, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] [UnitaryAtlas F V] in
theorem firstJetLift_derivativeL2 (g : SmoothRiemannianMetric I M) (a b : M) {χ η : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt F V b).baseSet)
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ (trivializationAt F V b).baseSet)
    (hηone : ∀ x ∈ tsupport χ, η x = 1)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) (v w : EuStd) :
    HermitianSectionH1.derivativeL2Linear I a b hη hηa hηb w
      (toSection I _ (firstJetLift I g a b hχ ha hb s v)) =
        secondDerivativeL2Linear I a b hχ ha hb v w (toSection I _ s) := by
  apply Lp.ext
  filter_upwards [(chartCoordinates_fderiv_memLp I a b hη hηa hηb
      (toSection I _ (firstJetLift I g a b hχ ha hb s v)) w).coeFn_toLp,
    (secondDerivativeCoordinates_memLp I a b hχ ha hb (toSection I _ s) v w).coeFn_toLp]
    with y hy hz
  simp only [HermitianSectionH1.derivativeL2Linear, secondDerivativeL2Linear,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [hy,hz,firstJetLift_coordinates I g a b hχ ha hb s v η hηone]

end IndexTheory.Index.FirstJetLift
