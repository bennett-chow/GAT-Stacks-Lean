import IndexTheory.Index.HermitianSectionH3
import IndexTheory.Index.VectorWeakDerivative

/-! Faithful minimal fourth-jet completion over the existing H3.
All ordered quadruples use the SAME defining cutoffs and independent base/bundle
charts. This construction proves no weak-H4 realization or elliptic gain. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.HermitianSectionH4
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

private theorem sequence_of_closure_range {X Y : Type*} [TopologicalSpace Y]
    [FrechetUrysohnSpace Y] (f : X → Y) (y : Y)
    (hy : y ∈ closure (Set.range f)) :
    ∃ s : ℕ → X, Tendsto (fun n => f (s n)) atTop (𝓝 y) := by
  have hseq := mem_closure_iff_seq_limit.mp hy
  obtain ⟨w, hw, ht⟩ := hseq
  choose s hs using hw
  refine ⟨s, ?_⟩
  have heq : (fun n => f (s n)) = w := funext hs
  exact heq ▸ ht

private theorem tendsto_nhds_eq {X Y : Type*} [TopologicalSpace Y]
    {l : Filter X} {f : X → Y} {a b : Y}
    (hf : Tendsto f l (𝓝 a)) (h : a = b) : Tendsto f l (𝓝 b) := h ▸ hf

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

/-- The ordered third cutoff derivative is globally smooth on the same Euclidean model. -/
theorem thirdDerivativeCoordinates_contDiff (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet)
    (s : ContMDiffSection I F ∞ V) (v w t : EuStd) :
    ContDiff ℝ ∞ (HermitianSectionH3.thirdDerivativeCoordinatesLinear I a b hρ hρa hρb v w t s) :=
  ((HermitianSectionH3.secondDerivativeCoordinates_contDiff I a b hρ hρa hρb s v w).contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

/-- The genuine ordered fourth cutoff derivative belongs to Euclidean L2. -/
theorem fourthDerivativeCoordinates_memLp (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet)
    (s : ContMDiffSection I F ∞ V) (v w t u : EuStd) :
    MemLp (fun y => fderiv ℝ
      (HermitianSectionH3.thirdDerivativeCoordinatesLinear I a b hρ hρa hρb v w t s) y u) 2 volume :=
  (((thirdDerivativeCoordinates_contDiff I a b hρ hρa hρb s v w t).continuous_fderiv
    (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (((((chartCoordinates_hasCompactSupport I a b hρa s).fderiv_apply ℝ v).fderiv_apply ℝ w).fderiv_apply ℝ t).fderiv_apply ℝ u)

/-- Ordered fourth differentiation is complex linear in the ORIGINAL smooth section. -/
def fourthDerivativeCoordinatesLinear (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) (v w t u : EuStd) :
    ContMDiffSection I F ∞ V →ₗ[ℂ] (EuStd → F) where
  toFun s := fun y => fderiv ℝ
    (HermitianSectionH3.thirdDerivativeCoordinatesLinear I a b hρ hρa hρb v w t s) y u
  map_add' s r := by
    ext y
    change fderiv ℝ (HermitianSectionH3.thirdDerivativeCoordinatesLinear I a b hρ hρa hρb v w t (s+r)) y u = _
    have hs : DifferentiableAt ℝ (HermitianSectionH3.thirdDerivativeCoordinatesLinear I a b hρ hρa hρb v w t s) y :=
      ((thirdDerivativeCoordinates_contDiff I a b hρ hρa hρb s v w t).differentiable (by simp)).differentiableAt
    have hr : DifferentiableAt ℝ (HermitianSectionH3.thirdDerivativeCoordinatesLinear I a b hρ hρa hρb v w t r) y :=
      ((thirdDerivativeCoordinates_contDiff I a b hρ hρa hρb r v w t).differentiable (by simp)).differentiableAt
    rw [(HermitianSectionH3.thirdDerivativeCoordinatesLinear I a b hρ hρa hρb v w t).map_add,
      fderiv_add hs hr]
    rfl
  map_smul' z s := by
    ext y
    change fderiv ℝ (HermitianSectionH3.thirdDerivativeCoordinatesLinear I a b hρ hρa hρb v w t (z • s)) y u = _
    have hs : DifferentiableAt ℝ (HermitianSectionH3.thirdDerivativeCoordinatesLinear I a b hρ hρa hρb v w t s) y :=
      ((thirdDerivativeCoordinates_contDiff I a b hρ hρa hρb s v w t).differentiable (by simp)).differentiableAt
    rw [(HermitianSectionH3.thirdDerivativeCoordinatesLinear I a b hρ hρa hρb v w t).map_smul,
      fderiv_const_smul hs z]
    rfl

/-- The actual ordered fourth derivative as an ordinary Euclidean L2 class. -/
def fourthDerivativeL2Linear (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) (v w t u : EuStd) :
    ContMDiffSection I F ∞ V →ₗ[ℂ] Lp F 2 (volume : Measure EuStd) where
  toFun s := (fourthDerivativeCoordinates_memLp I a b hρ hρa hρb s v w t u).toLp
    (fun y => fderiv ℝ (HermitianSectionH3.thirdDerivativeCoordinatesLinear I a b hρ hρa hρb v w t s) y u)
  map_add' s r := by
    apply Lp.ext
    filter_upwards [(fourthDerivativeCoordinates_memLp I a b hρ hρa hρb (s+r) v w t u).coeFn_toLp,
      (fourthDerivativeCoordinates_memLp I a b hρ hρa hρb s v w t u).coeFn_toLp,
      (fourthDerivativeCoordinates_memLp I a b hρ hρa hρb r v w t u).coeFn_toLp,
      Lp.coeFn_add ((fourthDerivativeCoordinates_memLp I a b hρ hρa hρb s v w t u).toLp _)
        ((fourthDerivativeCoordinates_memLp I a b hρ hρa hρb r v w t u).toLp _)] with y hst hs ht hadd
    rw [hadd, Pi.add_apply, hst, hs, ht]
    exact congrFun ((fourthDerivativeCoordinatesLinear I a b hρ hρa hρb v w t u).map_add s r) y
  map_smul' z s := by
    apply Lp.ext
    filter_upwards [(fourthDerivativeCoordinates_memLp I a b hρ hρa hρb (z • s) v w t u).coeFn_toLp,
      (fourthDerivativeCoordinates_memLp I a b hρ hρa hρb s v w t u).coeFn_toLp,
      Lp.coeFn_smul z ((fourthDerivativeCoordinates_memLp I a b hρ hρa hρb s v w t u).toLp _)] with y hzs hs hsmul
    simp only [RingHom.id_apply]
    rw [hsmul, Pi.smul_apply, hzs, hs]
    exact congrFun ((fourthDerivativeCoordinatesLinear I a b hρ hρa hρb v w t u).map_smul z s) y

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
    NormedAddCommGroup (HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) := inferInstance
private local instance lowerInnerProductSpace :
    InnerProductSpace ℂ (HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) :=
  HermitianSectionH3.h3InnerProductSpace I g ρ a b ha hb
private local instance lowerNormedSpace :
    NormedSpace ℂ (HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) := by
  unfold HermitianSectionH3.H3 HermitianSectionH3.h3Submodule
  infer_instance

/-- All ordered fourth partials, with no symmetry quotient and genuine L2 norms. -/
abbrev FourthJetAmbient := PiLp 2
  (fun _ : J × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)))) =>
    Lp F 2 (volume : Measure EuStd))

/-- The first factor is literally the previously constructed H3. -/
abbrev GraphAmbient := WithLp 2
  (HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb ×
    FourthJetAmbient (E := E) (F := F) (J := J))

/-- Original smooth sections with their old H3 image and actual fourth partials. -/
def graphMap : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
    GraphAmbient I g ρ a b ha hb :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
    ((HermitianSectionH3.smoothEmbeddingH3 I g ρ a b ha hb).prod
      ((WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp (LinearMap.pi fun j =>
        fourthDerivativeL2Linear I (a j.1) (b j.1) (ρ j.1).contMDiff
          (ha j.1) (hb j.1) (EuclideanSpace.single j.2.1 1) (EuclideanSpace.single j.2.2.1 1) (EuclideanSpace.single j.2.2.2.1 1) (EuclideanSpace.single j.2.2.2.2 1))))

def h4Submodule : Submodule ℂ (GraphAmbient (F := F) (V := V) I g ρ a b ha hb) :=
  (graphMap I g ρ a b ha hb).range.topologicalClosure

/-- The minimal fourth-order graph completion OVER the existing H3. -/
abbrev H4 := h4Submodule I g ρ a b ha hb

private local instance h4NormedSpace :
    NormedSpace ℂ (H4 (F := F) (V := V) I g ρ a b ha hb) := by
  unfold H4 h4Submodule GraphAmbient FourthJetAmbient
  infer_instance

def smoothEmbeddingH4 : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
    H4 I g ρ a b ha hb :=
  (graphMap I g ρ a b ha hb).codRestrict _ (fun s =>
    (graphMap I g ρ a b ha hb).range.le_topologicalClosure ⟨s, rfl⟩)

/-- Bounded projection to the unchanged third-order completion. -/
def toH3 : H4 (F := F) (V := V) I g ρ a b ha hb →L[ℂ]
    HermitianSectionH3.H3 I g ρ a b ha hb :=
  (WithLp.fstL 2 ℂ _ _).comp (h4Submodule I g ρ a b ha hb).subtypeL

/-- Literal bounded projection through H3 to the ORIGINAL H1. -/
def toH1 : H4 (F := F) (V := V) I g ρ a b ha hb →L[ℂ]
    HermitianSectionH1.H1 I g ρ a b ha hb :=
  (HermitianSectionH3.toH1 I g ρ a b ha hb).comp (toH3 I g ρ a b ha hb)

/-- Projection to the original Hermitian L2 completion, through the existing H3. -/
def inclusion : H4 (F := F) (V := V) I g ρ a b ha hb →L[ℂ]
    L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g) :=
  (HermitianSectionH3.inclusion I g ρ a b ha hb).comp (toH3 I g ρ a b ha hb)

/-- Every ordered fourth derivative is a bounded coordinate on H4. -/
def fourthJetCoordinate (j : J) (i k l m : Fin (Module.finrank ℝ E)) :
    H4 (F := F) (V := V) I g ρ a b ha hb →L[ℂ] Lp F 2 (volume : Measure EuStd) :=
  (PiLp.proj 2 (fun _ : J × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)))) =>
      Lp F 2 (volume : Measure EuStd)) (j,i,k,l,m)).comp
    ((WithLp.sndL 2 ℂ _ _).comp (h4Submodule I g ρ a b ha hb).subtypeL)

omit [SecondCountableTopology F] in
theorem toH3_smoothEmbedding (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    toH3 I g ρ a b ha hb (smoothEmbeddingH4 I g ρ a b ha hb s) =
      HermitianSectionH3.smoothEmbeddingH3 I g ρ a b ha hb s := rfl

omit [SecondCountableTopology F] in
theorem inclusion_smoothEmbedding (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    inclusion I g ρ a b ha hb (smoothEmbeddingH4 I g ρ a b ha hb s) =
      smoothEmbedding I (riemannianVolumeMeasure I M g) s := rfl

omit [SecondCountableTopology F] in
theorem fourthJetCoordinate_smoothEmbedding
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (j : J) (i k l m : Fin (Module.finrank ℝ E)) :
    fourthJetCoordinate I g ρ a b ha hb j i k l m (smoothEmbeddingH4 I g ρ a b ha hb s) =
      fourthDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (EuclideanSpace.single m 1) (toSection I _ s) := rfl

omit [SecondCountableTopology F] in
theorem smoothEmbeddingH4_injective :
    Function.Injective (smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb) := by
  intro s t h
  apply (smoothEmbedding I (riemannianVolumeMeasure I M g)).injective
  exact congrArg (inclusion I g ρ a b ha hb) h

omit [SecondCountableTopology F] in
theorem smoothEmbeddingH4_norm_sq
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖smoothEmbeddingH4 I g ρ a b ha hb s‖ ^ 2 =
      ‖HermitianSectionH3.smoothEmbeddingH3 I g ρ a b ha hb s‖ ^ 2 +
        ∑ j, ‖(graphMap I g ρ a b ha hb s).snd j‖ ^ 2 := by
  change ‖graphMap I g ρ a b ha hb s‖ ^ 2 = _
  have hp := WithLp.prod_norm_sq_eq_of_L2 (graphMap I g ρ a b ha hb s)
  have hj := PiLp.norm_sq_eq_of_L2
    (fun _ : J × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)))) =>
      Lp F 2 (volume : Measure EuStd)) (graphMap I g ρ a b ha hb s).snd
  exact hp.trans (congrArg (fun z : ℝ => ‖HermitianSectionH3.smoothEmbeddingH3 I g ρ a b ha hb s‖^2 + z) hj)

/-- The original Hilbert product induces the complex inner product with its existing norm. -/
instance h4InnerProductSpace : InnerProductSpace ℂ (H4 (F := F) (V := V) I g ρ a b ha hb) := by
  letI : NormedAddCommGroup (HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) := inferInstance
  letI : InnerProductSpace ℂ (HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) := inferInstance
  unfold H4 h4Submodule GraphAmbient FourthJetAmbient
  infer_instance

instance h4Complete [CompleteSpace F] : CompleteSpace (H4 (F := F) (V := V) I g ρ a b ha hb) := by
  unfold H4 h4Submodule GraphAmbient FourthJetAmbient
  infer_instance

omit [SecondCountableTopology F] in
theorem exists_smooth_sequence (x : H4 (F := F) (V := V) I g ρ a b ha hb) :
    ∃ s : ℕ → SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g),
      Tendsto (fun n => graphMap I g ρ a b ha hb (s n)) atTop (𝓝 x.val) := by
  exact sequence_of_closure_range (graphMap I g ρ a b ha hb) x.val x.property

omit [SecondCountableTopology F] in
theorem denseRange_smoothEmbeddingH4 :
    DenseRange (smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb) := by
  intro x
  have hseq := exists_smooth_sequence (F := F) (V := V) I g ρ a b ha hb x
  obtain ⟨s,hs⟩ := hseq
  have ht : Tendsto (fun n => smoothEmbeddingH4 I g ρ a b ha hb (s n)) atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr hs
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => ⟨s n,rfl⟩)

omit [SecondCountableTopology F] in
theorem toH3_norm_le (x : H4 (F := F) (V := V) I g ρ a b ha hb) :
    ‖toH3 I g ρ a b ha hb x‖ ≤ ‖x‖ := WithLp.norm_fst_le _ x.val

omit [SecondCountableTopology F] in
theorem inclusion_norm_le (x : H4 (F := F) (V := V) I g ρ a b ha hb) :
    ‖inclusion I g ρ a b ha hb x‖ ≤ ‖x‖ :=
  (HermitianSectionH3.inclusion_norm_le I g ρ a b ha hb _).trans (toH3_norm_le I g ρ a b ha hb x)

omit [SecondCountableTopology F] in
theorem denseRange_toH3 : DenseRange (toH3 (F := F) (V := V) I g ρ a b ha hb) := by
  apply (HermitianSectionH3.denseRange_smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb).mono
  rintro y ⟨s, rfl⟩
  exact ⟨smoothEmbeddingH4 I g ρ a b ha hb s, rfl⟩

omit [SecondCountableTopology F] in
theorem denseRange_inclusion : DenseRange (inclusion (F := F) (V := V) I g ρ a b ha hb) := by
  apply (denseRange_smoothEmbedding (F := F) (V := V) I (riemannianVolumeMeasure I M g)).mono
  rintro y ⟨s, rfl⟩
  exact ⟨smoothEmbeddingH4 I g ρ a b ha hb s, rfl⟩

omit [SecondCountableTopology F] in
/-- Faithfulness follows from zero-limit closability of the actual first derivative
of each third-coordinate derivative, whose L2 limit is controlled by the OLD H3. -/
theorem toH3_eq_zero [FiniteDimensional ℝ F]
    (x : H4 (F := F) (V := V) I g ρ a b ha hb)
    (hx : toH3 I g ρ a b ha hb x = 0) : x = 0 := by
  have hseq := exists_smooth_sequence (F := F) (V := V) I g ρ a b ha hb x
  obtain ⟨s,hs⟩ := hseq
  have hfirst : Tendsto (fun n => HermitianSectionH3.smoothEmbeddingH3 I g ρ a b ha hb (s n))
      atTop (𝓝 0) := by
    have ht := ((WithLp.fstL 2 ℂ
      (HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb)
      (FourthJetAmbient (E := E) (F := F) (J := J))).continuous.tendsto x.val).comp hs
    change Tendsto _ atTop (𝓝 (toH3 I g ρ a b ha hb x)) at ht
    exact tendsto_nhds_eq ht hx
  have hvalues (j : J) (i k l : Fin (Module.finrank ℝ E)) : Tendsto
      (fun n => HermitianSectionH3.thirdDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff
        (ha j) (hb j) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)
        (toSection I _ (s n))) atTop (𝓝 0) := by
    have ht := ((HermitianSectionH3.thirdJetCoordinate I g ρ a b ha hb j i k l).continuous.tendsto 0).comp hfirst
    convert ht using 1
    · funext n
      rfl
    · simp only [map_zero]
  have hcoords (j : J × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))))) : Tendsto
      (fun n => (graphMap I g ρ a b ha hb (s n)).snd j) atTop (𝓝 (x.val.snd j)) :=
    (((PiLp.proj 2 (fun _ : J × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)))) =>
      Lp F 2 (volume : Measure EuStd)) j).comp (WithLp.sndL 2 ℂ _ _)).continuous.tendsto x.val).comp hs
  have hfourth0 (j : J) (i k l m : Fin (Module.finrank ℝ E)) : x.val.snd (j,i,k,l,m) = 0 := by
    apply HermitianSectionH1.partial_derivative_closable_toLp_volume m
      (u := fun n => HermitianSectionH3.thirdDerivativeCoordinatesLinear I (a j) (b j)
        (ρ j).contMDiff (ha j) (hb j) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)
        (toSection I _ (s n)))
      (fun n => (thirdDerivativeCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)).of_le (by simp))
      (fun n => HermitianSectionH3.thirdDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff
        (ha j) (hb j) (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1))
      (fun n => fourthDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (EuclideanSpace.single m 1))
    · exact hvalues j i k l
    · exact hcoords (j,i,k,l,m)
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact hx
  · apply (WithLp.equiv 2 _).injective
    funext j
    exact hfourth0 j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2

omit [SecondCountableTopology F] in
theorem toH3_injective [FiniteDimensional ℝ F] :
    Function.Injective (toH3 (F := F) (V := V) I g ρ a b ha hb) := by
  intro x y h
  have hm := (toH3 (F := F) (V := V) I g ρ a b ha hb).map_sub x y
  have hz := hm.trans (sub_eq_zero.mpr h)
  exact sub_eq_zero.mp (toH3_eq_zero (F := F) (V := V) I g ρ a b ha hb (x-y) hz)

theorem inclusion_injective [FiniteDimensional ℝ F] :
    Function.Injective (inclusion (F := F) (V := V) I g ρ a b ha hb) :=
  (HermitianSectionH3.inclusion_injective (F := F) (V := V) I g ρ a b ha hb).comp
    (toH3_injective (F := F) (V := V) I g ρ a b ha hb)

omit [SecondCountableTopology F] in
theorem toH1_smoothEmbedding
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    toH1 I g ρ a b ha hb (smoothEmbeddingH4 I g ρ a b ha hb s) =
      HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb s := rfl

omit [SecondCountableTopology F] in
theorem toH1_norm_le (x : H4 (F := F) (V := V) I g ρ a b ha hb) :
    ‖toH1 I g ρ a b ha hb x‖ ≤ ‖x‖ :=
  (HermitianSectionH3.toH1_norm_le I g ρ a b ha hb _).trans (toH3_norm_le I g ρ a b ha hb x)

omit [SecondCountableTopology F] in
theorem toH1_injective [FiniteDimensional ℝ F] :
    Function.Injective (toH1 (F := F) (V := V) I g ρ a b ha hb) :=
  (HermitianSectionH3.toH1_injective (F := F) (V := V) I g ρ a b ha hb).comp
    (toH3_injective (F := F) (V := V) I g ρ a b ha hb)

omit [SecondCountableTopology F] in
/-- Every literal fourth graph coordinate is the true outer weak partial of
its existing H3 third coordinate. ONE original smooth H4 sequence supplies
both L2 limits. No fourth-order elliptic regularity or reverse weak realization
is an input to this meaning theorem. -/
theorem fourthJetCoordinate_hasWeakPartialDeriv
    (x : H4 (F := F) (V := V) I g ρ a b ha hb)
    (j : J) (i k l m : Fin (Module.finrank ℝ E)) :
    ∀ L : F →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv m
      (fun y => L (fourthJetCoordinate I g ρ a b ha hb j i k l m x y))
      (fun y => L (HermitianSectionH3.thirdJetCoordinate I g ρ a b ha hb j i k l
        (toH3 I g ρ a b ha hb x) y)) Set.univ := by
  have hseq := exists_smooth_sequence (F := F) (V := V) I g ρ a b ha hb x
  obtain ⟨s,hs⟩ := hseq
  have ht : Tendsto (fun n => smoothEmbeddingH4 I g ρ a b ha hb (s n)) atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr hs
  apply VectorWeakDerivative.hasWeakPartialDeriv_of_smooth_tendsto_toLp_volume m
    (fun n => (thirdDerivativeCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)).of_le (by simp))
    (fun n => HermitianSectionH3.thirdDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1))
    (fun n => fourthDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (EuclideanSpace.single m 1))
  · have hh := ((HermitianSectionH3.thirdJetCoordinate I g ρ a b ha hb j i k l).continuous.tendsto _).comp
      (((toH3 I g ρ a b ha hb).continuous.tendsto x).comp ht)
    convert hh using 1
    funext n
    rfl
  · have hh := ((fourthJetCoordinate I g ρ a b ha hb j i k l m).continuous.tendsto x).comp ht
    convert hh using 1
    funext n
    rfl

end FiniteCharts
end IndexTheory.Index.HermitianSectionH4
