import IndexTheory.Index.HermitianSectionH2
import IndexTheory.Index.HermitianSectionChartTestReconstruction
import IndexTheory.Index.HermitianSectionNestedCutoff
import IndexTheory.Index.SpinorH1ChartDerivatives4

/-! Genuine original smooth lifts of first defining-cutoff coordinate derivatives.
These are geometric lift/extraction estimates, not the final smooth H2 Peetre inequality. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.FirstJetLift
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH2
open HermitianScalarMultiplier ChartTestReconstruction LocalizedReconstruction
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
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The actual first Euclidean coordinate derivative, returned to the original
base model using the fixed PC/GC coordinate equivalence. -/
def firstJetModel (a b : M) (χ : M → ℝ) (s : ContMDiffSection I F ∞ V) (v : EuStd) : E → F :=
  fun z => fderiv ℝ (chartCoordinatesLinear I a b χ s) (toEuclidean z) v

omit [T2Space M] [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] [UnitaryAtlas F V] in
theorem firstJetModel_contDiff (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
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
  ((image_extChartAt_compact_subset_target_of_subset (I := I) (isClosed_tsupport χ).isCompact ha).1).of_isClosed_subset (isClosed_tsupport _) (firstJetModel_tsupport I a b ha s v)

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
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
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
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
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

omit [SecondCountableTopology F] [UnitaryAtlas F V] in
theorem firstJetLift_fixed (g : SmoothRiemannianMetric I M) (a b : M) {χ η : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt F V b).baseSet)
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η) (hηone : ∀ x ∈ tsupport χ, η x = 1)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) (v : EuStd) :
    smoothMultiplier I (riemannianVolumeMeasure I M g) hη (firstJetLift I g a b hχ ha hb s v) =
      firstJetLift I g a b hχ ha hb s v :=
  smoothMultiplier_liftTest I g a b _ _ _ _ _ hη
    (fun x hx => hηone x (firstJetModel_inverse_support I a b ha (toSection I _ s) v hx))

omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] [UnitaryAtlas F V] in
theorem firstJetLift_derivativeL2 (g : SmoothRiemannianMetric I M) (a b : M) {χ η : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt F V b).baseSet)
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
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
    (secondDerivativeCoordinates_memLp I a b hχ ha hb (toSection I _ s) v w).coeFn_toLp] with y hy hz
  simp only [HermitianSectionH1.derivativeL2Linear, secondDerivativeL2Linear,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [hy,hz,firstJetLift_coordinates I g a b hχ ha hb s v η hηone]

omit [SecondCountableTopology F] [∀ x, IsScalarTower ℝ ℂ (V x)] [UnitaryAtlas F V] in
theorem firstJetLift_chartL2 (g : SmoothRiemannianMetric I M) (a b : M) {χ η : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt F V b).baseSet)
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ (trivializationAt F V b).baseSet)
    (hηone : ∀ x ∈ tsupport χ, η x = 1)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) (v : EuStd) :
    smoothChartL2 I g a b hη hηa hηb (firstJetLift I g a b hχ ha hb s v) =
      HermitianSectionH1.derivativeL2Linear I a b hχ ha hb v (toSection I _ s) := by
  apply Lp.ext
  filter_upwards [(chartCoordinates_memLp I a b hη hηa hηb
      (toSection I _ (firstJetLift I g a b hχ ha hb s v))).coeFn_toLp,
    (chartCoordinates_fderiv_memLp I a b hχ ha hb (toSection I _ s) v).coeFn_toLp] with y hy hz
  simp only [smoothChartL2, HermitianSectionH1.derivativeL2Linear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hy,hz]
  exact congrFun (firstJetLift_coordinates I g a b hχ ha hb s v η hηone) y

/-- One fixed geometric constant controls the original L2 norm of every first
jet lift by its actual Euclidean derivative norm, uniformly also in the direction. -/
theorem exists_firstJetLift_norm_le_derivative (g : SmoothRiemannianMetric I M)
    (a b : M) {χ η : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt F V b).baseSet)
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ (trivializationAt F V b).baseSet)
    (hηone : ∀ x ∈ tsupport χ, η x = 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g),
      ∀ v : EuStd, ‖firstJetLift I g a b hχ ha hb s v‖ ≤
        K * ‖HermitianSectionH1.derivativeL2Linear I a b hχ ha hb v (toSection I _ s)‖ := by
  obtain ⟨K,hK,hbound⟩ := exists_smoothMultiplier_norm_le_chart (F := F) (V := V) I g a b hη hηa hηb
  refine ⟨K,hK,?_⟩
  intro s v
  simpa only [firstJetLift_fixed I g a b hχ ha hb hη hηone s v,
    firstJetLift_chartL2 I g a b hχ ha hb hη hηa hηb hηone s v] using
    hbound (firstJetLift I g a b hχ ha hb s v)

end IndexTheory.Index.FirstJetLift

namespace IndexTheory.Index.Spin4.FirstJetBounds4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionH1 FirstJetLift H1ChartDerivatives4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (R : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include A q R in
set_option backward.isDefEq.respectTransparency false in
/-- The genuine first-jet lift has an original L2 bound by the unchanged H1,
with its outer cutoff constructed from the fixed actual chart support. -/
theorem exists_positive_firstJetLift_L2_le_oldH1 (v : EuStd) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : PositiveSmoothL2 C g,
      ‖firstJetLift I g c d χ.contMDiff hc hd s v‖ ≤
        K * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
  obtain ⟨η,hη,hηa,hηb,he,_⟩ := NestedChartCutoff.exists_nested_chart_cutoff
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ hc hd
  obtain ⟨L,hL,hLift⟩ := exists_firstJetLift_norm_le_derivative
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c d χ.contMDiff hc hd
    hη hηa hηb he.self_of_nhdsSet
  obtain ⟨B,hB,hbound⟩ := exists_positive_arbitrary_cutoff_derivative_le_oldH1
    A g q R ρ a b ha hb c d χ hc hd v
  refine ⟨L * B,mul_nonneg hL.le hB,?_⟩
  intro s
  exact (hLift s v).trans ((mul_le_mul_of_nonneg_left (hbound s) hL.le).trans_eq (mul_assoc L B _).symm)

include A q R in
set_option backward.isDefEq.respectTransparency false in
/-- A genuine second cutoff coordinate is controlled by the oldH1 norm of the
original first-jet lift. This is an extraction estimate, not yet elliptic H2 gain. -/
theorem exists_positive_secondJet_le_firstJet_H1 (v w : EuStd) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : PositiveSmoothL2 C g,
      ‖HermitianSectionH2.secondDerivativeL2Linear I c d χ.contMDiff hc hd v w (toSection I _ s)‖ ≤
        K * ‖smoothEmbeddingH1 I g ρ a b ha hb
          (firstJetLift I g c d χ.contMDiff hc hd s v)‖ := by
  obtain ⟨η,hη,hηa,hηb,he,_⟩ := NestedChartCutoff.exists_nested_chart_cutoff
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I c d χ hc hd
  let ηm : C^∞⟮I, M; ℝ⟯ := ⟨η,hη⟩
  obtain ⟨K,hK,hbound⟩ := exists_positive_arbitrary_cutoff_derivative_le_oldH1
    A g q R ρ a b ha hb c d ηm hηa hηb w
  refine ⟨K,hK,?_⟩
  intro s
  rw [← firstJetLift_derivativeL2 I g c d χ.contMDiff hc hd hη hηa hηb he.self_of_nhdsSet s v w]
  exact hbound (firstJetLift I g c d χ.contMDiff hc hd s v)

include A q R in
set_option backward.isDefEq.respectTransparency false in
/-- The genuine first-jet lift has an original L2 bound by the unchanged H1,
with its outer cutoff constructed from the fixed actual chart support. -/
theorem exists_negative_firstJetLift_L2_le_oldH1 (v : EuStd) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : NegativeSmoothL2 C g,
      ‖firstJetLift I g c d χ.contMDiff hc hd s v‖ ≤
        K * ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ := by
  obtain ⟨η,hη,hηa,hηb,he,_⟩ := NestedChartCutoff.exists_nested_chart_cutoff
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ hc hd
  obtain ⟨L,hL,hLift⟩ := exists_firstJetLift_norm_le_derivative
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c d χ.contMDiff hc hd
    hη hηa hηb he.self_of_nhdsSet
  obtain ⟨B,hB,hbound⟩ := exists_negative_arbitrary_cutoff_derivative_le_oldH1
    A g q R ρ a b ha hb c d χ hc hd v
  refine ⟨L * B,mul_nonneg hL.le hB,?_⟩
  intro s
  exact (hLift s v).trans ((mul_le_mul_of_nonneg_left (hbound s) hL.le).trans_eq (mul_assoc L B _).symm)

include A q R in
set_option backward.isDefEq.respectTransparency false in
/-- A genuine second cutoff coordinate is controlled by the oldH1 norm of the
original first-jet lift. This is an extraction estimate, not yet elliptic H2 gain. -/
theorem exists_negative_secondJet_le_firstJet_H1 (v w : EuStd) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : NegativeSmoothL2 C g,
      ‖HermitianSectionH2.secondDerivativeL2Linear I c d χ.contMDiff hc hd v w (toSection I _ s)‖ ≤
        K * ‖smoothEmbeddingH1 I g ρ a b ha hb
          (firstJetLift I g c d χ.contMDiff hc hd s v)‖ := by
  obtain ⟨η,hη,hηa,hηb,he,_⟩ := NestedChartCutoff.exists_nested_chart_cutoff
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I c d χ hc hd
  let ηm : C^∞⟮I, M; ℝ⟯ := ⟨η,hη⟩
  obtain ⟨K,hK,hbound⟩ := exists_negative_arbitrary_cutoff_derivative_le_oldH1
    A g q R ρ a b ha hb c d ηm hηa hηb w
  refine ⟨K,hK,?_⟩
  intro s
  rw [← firstJetLift_derivativeL2 I g c d χ.contMDiff hc hd hη hηa hηb he.self_of_nhdsSet s v w]
  exact hbound (firstJetLift I g c d χ.contMDiff hc hd s v)

end IndexTheory.Index.Spin4.FirstJetBounds4
