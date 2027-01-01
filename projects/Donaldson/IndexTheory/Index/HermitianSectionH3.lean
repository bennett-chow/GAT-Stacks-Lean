import IndexTheory.Index.HermitianSectionH2
import IndexTheory.Index.VectorWeakDerivative

/-! Faithful minimal third-jet completion over the existing H2.
All ordered triples use the SAME defining cutoffs and independent base/bundle
charts. This construction proves no weak-H3 realization or elliptic gain. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.HermitianSectionH3
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The ordered second cutoff derivative is still globally smooth on the exact Euclidean model. -/
theorem secondDerivativeCoordinates_contDiff (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet)
    (s : ContMDiffSection I F ∞ V) (v w : EuStd) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ (fun z =>
      fderiv ℝ (chartCoordinatesLinear I a b ρ s) z v) y w) :=
  ((HermitianSectionH2.derivativeCoordinates_contDiff I a b hρ hρa hρb s v).contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

/-- Ordered third coordinate derivatives are genuine L2 functions. -/
theorem thirdDerivativeCoordinates_memLp (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet)
    (s : ContMDiffSection I F ∞ V) (v w t : EuStd) :
    MemLp (fun y => fderiv ℝ (fun z => fderiv ℝ (fun x =>
      fderiv ℝ (chartCoordinatesLinear I a b ρ s) x v) z w) y t) 2 volume :=
  (((secondDerivativeCoordinates_contDiff I a b hρ hρa hρb s v w).continuous_fderiv
    (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((((chartCoordinates_hasCompactSupport I a b hρa s).fderiv_apply ℝ v).fderiv_apply ℝ w).fderiv_apply ℝ t)

/-- Ordered third cutoff differentiation is complex linear in the original section. -/
def thirdDerivativeCoordinatesLinear (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) (v w t : EuStd) :
    ContMDiffSection I F ∞ V →ₗ[ℂ] (EuStd → F) where
  toFun s := fun y => fderiv ℝ
    (HermitianSectionH2.secondDerivativeCoordinatesLinear I a b hρ hρa hρb v w s) y t
  map_add' s r := by
    ext y
    change fderiv ℝ (HermitianSectionH2.secondDerivativeCoordinatesLinear I a b hρ hρa hρb v w (s+r)) y t = _
    have hs : DifferentiableAt ℝ (HermitianSectionH2.secondDerivativeCoordinatesLinear I a b hρ hρa hρb v w s) y :=
      ((secondDerivativeCoordinates_contDiff I a b hρ hρa hρb s v w).differentiable (by simp)).differentiableAt
    have hr : DifferentiableAt ℝ (HermitianSectionH2.secondDerivativeCoordinatesLinear I a b hρ hρa hρb v w r) y :=
      ((secondDerivativeCoordinates_contDiff I a b hρ hρa hρb r v w).differentiable (by simp)).differentiableAt
    rw [(HermitianSectionH2.secondDerivativeCoordinatesLinear I a b hρ hρa hρb v w).map_add,
      fderiv_add hs hr]
    rfl
  map_smul' z s := by
    ext y
    change fderiv ℝ (HermitianSectionH2.secondDerivativeCoordinatesLinear I a b hρ hρa hρb v w (z • s)) y t = _
    have hs : DifferentiableAt ℝ (HermitianSectionH2.secondDerivativeCoordinatesLinear I a b hρ hρa hρb v w s) y :=
      ((secondDerivativeCoordinates_contDiff I a b hρ hρa hρb s v w).differentiable (by simp)).differentiableAt
    rw [(HermitianSectionH2.secondDerivativeCoordinatesLinear I a b hρ hρa hρb v w).map_smul,
      fderiv_const_smul hs z]
    rfl

/-- Actual ordered third derivatives, as L2 classes for Euclidean volume. -/
def thirdDerivativeL2Linear (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) (v w t : EuStd) :
    ContMDiffSection I F ∞ V →ₗ[ℂ] Lp F 2 (volume : Measure EuStd) where
  toFun s := (thirdDerivativeCoordinates_memLp I a b hρ hρa hρb s v w t).toLp
    (fun y => fderiv ℝ (fun z => fderiv ℝ (fun x =>
      fderiv ℝ (chartCoordinatesLinear I a b ρ s) x v) z w) y t)
  map_add' s r := by
    apply Lp.ext
    filter_upwards [(thirdDerivativeCoordinates_memLp I a b hρ hρa hρb (s+r) v w t).coeFn_toLp,
      (thirdDerivativeCoordinates_memLp I a b hρ hρa hρb s v w t).coeFn_toLp,
      (thirdDerivativeCoordinates_memLp I a b hρ hρa hρb r v w t).coeFn_toLp,
      Lp.coeFn_add ((thirdDerivativeCoordinates_memLp I a b hρ hρa hρb s v w t).toLp _)
        ((thirdDerivativeCoordinates_memLp I a b hρ hρa hρb r v w t).toLp _)] with y hst hs ht hadd
    rw [hadd, Pi.add_apply, hst, hs, ht]
    exact congrFun ((thirdDerivativeCoordinatesLinear I a b hρ hρa hρb v w t).map_add s r) y
  map_smul' z s := by
    apply Lp.ext
    filter_upwards [(thirdDerivativeCoordinates_memLp I a b hρ hρa hρb (z • s) v w t).coeFn_toLp,
      (thirdDerivativeCoordinates_memLp I a b hρ hρa hρb s v w t).coeFn_toLp,
      Lp.coeFn_smul z ((thirdDerivativeCoordinates_memLp I a b hρ hρa hρb s v w t).toLp _)] with y hzs hs hsmul
    simp only [RingHom.id_apply]
    rw [hsmul, Pi.smul_apply, hzs, hs]
    exact congrFun ((thirdDerivativeCoordinatesLinear I a b hρ hρa hρb v w t).map_smul z s) y

section FiniteCharts
variable [T2Space M] [UnitaryAtlas F V] [SecondCountableTopology F]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

private local instance lowerNormedAddCommGroup :
    NormedAddCommGroup (HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb) := inferInstance
private local instance lowerInnerProductSpace :
    InnerProductSpace ℂ (HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb) :=
  HermitianSectionH2.h2InnerProductSpace I g ρ a b ha hb
private local instance lowerNormedSpace :
    NormedSpace ℂ (HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb) := by
  unfold HermitianSectionH2.H2 HermitianSectionH2.h2Submodule
  infer_instance

/-- All ordered third partials, with no symmetry quotient and genuine L2 norms. -/
abbrev ThirdJetAmbient := PiLp 2
  (fun _ : J × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))) =>
    Lp F 2 (volume : Measure EuStd))

/-- The first factor is literally the previously constructed H2. -/
abbrev GraphAmbient := WithLp 2
  (HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb ×
    ThirdJetAmbient (E := E) (F := F) (J := J))

/-- Original smooth sections with their old H2 image and actual third partials. -/
def graphMap : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
    GraphAmbient I g ρ a b ha hb :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
    ((HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb).prod
      ((WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp (LinearMap.pi fun j =>
        thirdDerivativeL2Linear I (a j.1) (b j.1) (ρ j.1).contMDiff
          (ha j.1) (hb j.1) (EuclideanSpace.single j.2.1 1) (EuclideanSpace.single j.2.2.1 1) (EuclideanSpace.single j.2.2.2 1))))

def h3Submodule : Submodule ℂ (GraphAmbient (F := F) (V := V) I g ρ a b ha hb) :=
  (graphMap I g ρ a b ha hb).range.topologicalClosure

/-- The minimal third-order graph completion OVER the existing H2. -/
abbrev H3 := h3Submodule I g ρ a b ha hb

private local instance h3NormedSpace :
    NormedSpace ℂ (H3 (F := F) (V := V) I g ρ a b ha hb) := by
  unfold H3 h3Submodule GraphAmbient ThirdJetAmbient
  infer_instance

def smoothEmbeddingH3 : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
    H3 I g ρ a b ha hb :=
  (graphMap I g ρ a b ha hb).codRestrict _ (fun s =>
    (graphMap I g ρ a b ha hb).range.le_topologicalClosure ⟨s, rfl⟩)

/-- Bounded projection to the unchanged second-order completion. -/
def toH2 : H3 (F := F) (V := V) I g ρ a b ha hb →L[ℂ]
    HermitianSectionH2.H2 I g ρ a b ha hb :=
  (WithLp.fstL 2 ℂ _ _).comp (h3Submodule I g ρ a b ha hb).subtypeL

/-- Literal bounded projection through H2 to the ORIGINAL H1. -/
def toH1 : H3 (F := F) (V := V) I g ρ a b ha hb →L[ℂ]
    HermitianSectionH1.H1 I g ρ a b ha hb :=
  (HermitianSectionH2.toH1 I g ρ a b ha hb).comp (toH2 I g ρ a b ha hb)

/-- Projection to the original Hermitian L2 completion, through the existing H2. -/
def inclusion : H3 (F := F) (V := V) I g ρ a b ha hb →L[ℂ]
    L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g) :=
  (HermitianSectionH2.inclusion I g ρ a b ha hb).comp (toH2 I g ρ a b ha hb)

/-- Every ordered third derivative is a bounded coordinate on H3. -/
def thirdJetCoordinate (j : J) (i k l : Fin (Module.finrank ℝ E)) :
    H3 (F := F) (V := V) I g ρ a b ha hb →L[ℂ] Lp F 2 (volume : Measure EuStd) :=
  (PiLp.proj 2 (fun _ : J × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))) =>
      Lp F 2 (volume : Measure EuStd)) (j,i,k,l)).comp
    ((WithLp.sndL 2 ℂ _ _).comp (h3Submodule I g ρ a b ha hb).subtypeL)

omit [SecondCountableTopology F] in
theorem toH2_smoothEmbedding (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    toH2 I g ρ a b ha hb (smoothEmbeddingH3 I g ρ a b ha hb s) =
      HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s := rfl

omit [SecondCountableTopology F] in
theorem inclusion_smoothEmbedding (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    inclusion I g ρ a b ha hb (smoothEmbeddingH3 I g ρ a b ha hb s) =
      smoothEmbedding I (riemannianVolumeMeasure I M g) s := rfl

omit [SecondCountableTopology F] in
theorem thirdJetCoordinate_smoothEmbedding
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (j : J) (i k l : Fin (Module.finrank ℝ E)) :
    thirdJetCoordinate I g ρ a b ha hb j i k l (smoothEmbeddingH3 I g ρ a b ha hb s) =
      thirdDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (toSection I _ s) := rfl

omit [SecondCountableTopology F] in
theorem smoothEmbeddingH3_injective :
    Function.Injective (smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb) := by
  intro s t h
  apply (smoothEmbedding I (riemannianVolumeMeasure I M g)).injective
  exact congrArg (inclusion I g ρ a b ha hb) h

omit [SecondCountableTopology F] in
theorem smoothEmbeddingH3_norm_sq
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖smoothEmbeddingH3 I g ρ a b ha hb s‖ ^ 2 =
      ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ ^ 2 +
        ∑ j, ‖(graphMap I g ρ a b ha hb s).snd j‖ ^ 2 := by
  change ‖graphMap I g ρ a b ha hb s‖ ^ 2 = _
  have hp := WithLp.prod_norm_sq_eq_of_L2 (graphMap I g ρ a b ha hb s)
  have hj := PiLp.norm_sq_eq_of_L2
    (fun _ : J × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))) =>
      Lp F 2 (volume : Measure EuStd)) (graphMap I g ρ a b ha hb s).snd
  exact hp.trans (congrArg (fun z : ℝ => ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖^2 + z) hj)

/-- The original Hilbert product induces the complex inner product with its existing norm. -/
instance h3InnerProductSpace : InnerProductSpace ℂ (H3 (F := F) (V := V) I g ρ a b ha hb) := by
  letI : NormedAddCommGroup (HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb) := inferInstance
  letI : InnerProductSpace ℂ (HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb) := inferInstance
  unfold H3 h3Submodule GraphAmbient ThirdJetAmbient
  infer_instance

instance h3Complete [CompleteSpace F] : CompleteSpace (H3 (F := F) (V := V) I g ρ a b ha hb) := by
  unfold H3 h3Submodule GraphAmbient ThirdJetAmbient
  infer_instance

omit [SecondCountableTopology F] in
theorem exists_smooth_sequence (x : H3 (F := F) (V := V) I g ρ a b ha hb) :
    ∃ s : ℕ → SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g),
      Tendsto (fun n => graphMap I g ρ a b ha hb (s n)) atTop (𝓝 x.val) := by
  obtain ⟨w, hw, ht⟩ := mem_closure_iff_seq_limit.mp x.property
  have he : ∀ n, ∃ s, graphMap I g ρ a b ha hb s = w n := hw
  choose s hs using he
  refine ⟨s, ?_⟩
  have heq : (fun n => graphMap I g ρ a b ha hb (s n)) = w := funext hs
  rw [heq]
  exact ht

omit [SecondCountableTopology F] in
theorem denseRange_smoothEmbeddingH3 :
    DenseRange (smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb) := by
  intro x
  have hseq := exists_smooth_sequence (F := F) (V := V) I g ρ a b ha hb x
  obtain ⟨s,hs⟩ := hseq
  have ht : Tendsto (fun n => smoothEmbeddingH3 I g ρ a b ha hb (s n)) atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr hs
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => ⟨s n,rfl⟩)

omit [SecondCountableTopology F] in
theorem toH2_norm_le (x : H3 (F := F) (V := V) I g ρ a b ha hb) :
    ‖toH2 I g ρ a b ha hb x‖ ≤ ‖x‖ := WithLp.norm_fst_le _ x.val

omit [SecondCountableTopology F] in
theorem inclusion_norm_le (x : H3 (F := F) (V := V) I g ρ a b ha hb) :
    ‖inclusion I g ρ a b ha hb x‖ ≤ ‖x‖ :=
  (HermitianSectionH2.inclusion_norm_le I g ρ a b ha hb _).trans (toH2_norm_le I g ρ a b ha hb x)

omit [SecondCountableTopology F] in
theorem denseRange_toH2 : DenseRange (toH2 (F := F) (V := V) I g ρ a b ha hb) := by
  apply (HermitianSectionH2.denseRange_smoothEmbeddingH2 (F := F) (V := V) I g ρ a b ha hb).mono
  rintro y ⟨s, rfl⟩
  exact ⟨smoothEmbeddingH3 I g ρ a b ha hb s, rfl⟩

omit [SecondCountableTopology F] in
theorem denseRange_inclusion : DenseRange (inclusion (F := F) (V := V) I g ρ a b ha hb) := by
  apply (denseRange_smoothEmbedding (F := F) (V := V) I (riemannianVolumeMeasure I M g)).mono
  rintro y ⟨s, rfl⟩
  exact ⟨smoothEmbeddingH3 I g ρ a b ha hb s, rfl⟩

omit [SecondCountableTopology F] in
/-- Faithfulness follows from zero-limit closability of the actual first derivative
of each second-coordinate derivative, whose L2 limit is controlled by the OLD H2. -/
theorem toH2_eq_zero [FiniteDimensional ℝ F]
    (x : H3 (F := F) (V := V) I g ρ a b ha hb)
    (hx : toH2 I g ρ a b ha hb x = 0) : x = 0 := by
  have hseq := exists_smooth_sequence (F := F) (V := V) I g ρ a b ha hb x
  obtain ⟨s,hs⟩ := hseq
  have hfirst : Tendsto (fun n => HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb (s n))
      atTop (𝓝 0) := by
    have ht := ((WithLp.fstL 2 ℂ
      (HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb)
      (ThirdJetAmbient (E := E) (F := F) (J := J))).continuous.tendsto x.val).comp hs
    change Tendsto _ atTop (𝓝 (toH2 I g ρ a b ha hb x)) at ht
    rw [hx] at ht
    exact ht
  have hvalues (j : J) (i k : Fin (Module.finrank ℝ E)) : Tendsto
      (fun n => HermitianSectionH2.secondDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff
        (ha j) (hb j) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
        (toSection I _ (s n))) atTop (𝓝 0) := by
    have ht := ((HermitianSectionH2.secondJetCoordinate I g ρ a b ha hb j i k).continuous.tendsto 0).comp hfirst
    convert ht using 1
    · funext n
      rfl
    · simp only [map_zero]
  have hcoords (j : J × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)))) : Tendsto
      (fun n => (graphMap I g ρ a b ha hb (s n)).snd j) atTop (𝓝 (x.val.snd j)) :=
    (((PiLp.proj 2 (fun _ : J × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))) =>
      Lp F 2 (volume : Measure EuStd)) j).comp (WithLp.sndL 2 ℂ _ _)).continuous.tendsto x.val).comp hs
  have hthird0 (j : J) (i k l : Fin (Module.finrank ℝ E)) : x.val.snd (j,i,k,l) = 0 := by
    apply HermitianSectionH1.partial_derivative_closable_toLp_volume l
      (u := fun n => HermitianSectionH2.secondDerivativeCoordinatesLinear I (a j) (b j)
        (ρ j).contMDiff (ha j) (hb j) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
        (toSection I _ (s n)))
      (fun n => (secondDerivativeCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)).of_le (by simp))
      (fun n => HermitianSectionH2.secondDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff
        (ha j) (hb j) (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1))
      (fun n => thirdDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1))
    · exact hvalues j i k
    · exact hcoords (j,i,k,l)
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact hx
  · apply (WithLp.equiv 2 _).injective
    funext j
    exact hthird0 j.1 j.2.1 j.2.2.1 j.2.2.2

omit [SecondCountableTopology F] in
theorem toH2_injective [FiniteDimensional ℝ F] :
    Function.Injective (toH2 (F := F) (V := V) I g ρ a b ha hb) := by
  intro x y h
  have hm := (toH2 (F := F) (V := V) I g ρ a b ha hb).map_sub x y
  have hz := hm.trans (sub_eq_zero.mpr h)
  exact sub_eq_zero.mp (toH2_eq_zero (F := F) (V := V) I g ρ a b ha hb (x-y) hz)

theorem inclusion_injective [FiniteDimensional ℝ F] :
    Function.Injective (inclusion (F := F) (V := V) I g ρ a b ha hb) :=
  (HermitianSectionH2.inclusion_injective (F := F) (V := V) I g ρ a b ha hb).comp
    (toH2_injective (F := F) (V := V) I g ρ a b ha hb)

omit [SecondCountableTopology F] in
theorem toH1_smoothEmbedding
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    toH1 I g ρ a b ha hb (smoothEmbeddingH3 I g ρ a b ha hb s) =
      HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb s := rfl

omit [SecondCountableTopology F] in
theorem toH1_norm_le (x : H3 (F := F) (V := V) I g ρ a b ha hb) :
    ‖toH1 I g ρ a b ha hb x‖ ≤ ‖x‖ :=
  (HermitianSectionH2.toH1_norm_le I g ρ a b ha hb _).trans (toH2_norm_le I g ρ a b ha hb x)

omit [SecondCountableTopology F] in
theorem toH1_injective [FiniteDimensional ℝ F] :
    Function.Injective (toH1 (F := F) (V := V) I g ρ a b ha hb) :=
  (HermitianSectionH2.toH1_injective (F := F) (V := V) I g ρ a b ha hb).comp
    (toH2_injective (F := F) (V := V) I g ρ a b ha hb)

omit [SecondCountableTopology F] in
/-- Every literal third graph coordinate is the true outer weak partial of
its existing H2 second coordinate. ONE original smooth H3 sequence supplies
both L2 limits. No third-order elliptic regularity or reverse weak realization
is an input to this meaning theorem. -/
theorem thirdJetCoordinate_hasWeakPartialDeriv
    (x : H3 (F := F) (V := V) I g ρ a b ha hb)
    (j : J) (i k l : Fin (Module.finrank ℝ E)) :
    ∀ L : F →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv l
      (fun y => L (thirdJetCoordinate I g ρ a b ha hb j i k l x y))
      (fun y => L (HermitianSectionH2.secondJetCoordinate I g ρ a b ha hb j i k
        (toH2 I g ρ a b ha hb x) y)) Set.univ := by
  have hseq := exists_smooth_sequence (F := F) (V := V) I g ρ a b ha hb x
  obtain ⟨s,hs⟩ := hseq
  have ht : Tendsto (fun n => smoothEmbeddingH3 I g ρ a b ha hb (s n)) atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr hs
  apply VectorWeakDerivative.hasWeakPartialDeriv_of_smooth_tendsto_toLp_volume l
    (fun n => (secondDerivativeCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)).of_le (by simp))
    (fun n => HermitianSectionH2.secondDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1))
    (fun n => thirdDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1))
  · have hh := ((HermitianSectionH2.secondJetCoordinate I g ρ a b ha hb j i k).continuous.tendsto _).comp
      (((toH2 I g ρ a b ha hb).continuous.tendsto x).comp ht)
    convert hh using 1
    funext n
    rfl
  · have hh := ((thirdJetCoordinate I g ρ a b ha hb j i k l).continuous.tendsto x).comp ht
    convert hh using 1
    funext n
    rfl

end FiniteCharts
end IndexTheory.Index.HermitianSectionH3
