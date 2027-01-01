import IndexTheory.Index.FifthJetCoordinates
import IndexTheory.Index.VectorWeakDerivative

/-! Faithful minimal fifth-jet completion over the existing H4.
All ordered quintuples use the SAME defining cutoffs and independent base/bundle
charts. This construction proves no weak-H5 realization or elliptic gain. -/
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.HermitianSectionH5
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

private def InheritedCarrier {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (S : Submodule ℂ G) := ↥S
private instance inheritedGroup {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (S : Submodule ℂ G) : NormedAddCommGroup (InheritedCarrier S) :=
  inferInstanceAs (NormedAddCommGroup ↥S)
private instance inheritedModule {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (S : Submodule ℂ G) : Module ℂ (InheritedCarrier S) :=
  inferInstanceAs (Module ℂ ↥S)
private instance inheritedNormedSpace {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (S : Submodule ℂ G) : NormedSpace ℂ (InheritedCarrier S) := by
  unfold InheritedCarrier
  infer_instance

private instance inheritedInnerProductSpace {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] (S : Submodule ℂ G) :
    InnerProductSpace ℂ (InheritedCarrier S) := by
  unfold InheritedCarrier
  infer_instance

private theorem scalar_add_transport {r a b c d : ℝ}
    (h : r = a + b) (ha : a = c) (hb : b = d) : r = c + d :=
  h.trans (congrArg₂ (fun x y : ℝ => x + y) ha hb)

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
    NormedAddCommGroup (HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb) := inferInstance
private local instance lowerInnerProductSpace :
    InnerProductSpace ℂ (HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb) :=
  HermitianSectionH4.h4InnerProductSpace I g ρ a b ha hb
private local instance lowerNormedSpace :
    NormedSpace ℂ (HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb) :=
  (lowerInnerProductSpace (F := F) (V := V) I g ρ a b ha hb).toNormedSpace

/-- All ordered fifth partials, with no symmetry quotient and genuine L2 norms. -/
abbrev FifthJetAmbient := PiLp 2
  (fun _ : J × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))))) =>
    Lp F 2 (volume : Measure EuStd))

/-- The first factor is literally the previously constructed H4. -/
abbrev GraphAmbient := WithLp 2
  (HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb ×
    FifthJetAmbient (E := E) (F := F) (J := J))

private local instance graphNormedAddCommGroup :
    NormedAddCommGroup (GraphAmbient (F := F) (V := V) I g ρ a b ha hb) := inferInstance
private local instance graphInnerProductSpace :
    InnerProductSpace ℂ (GraphAmbient (F := F) (V := V) I g ρ a b ha hb) := inferInstance
private local instance graphNormedSpace :
    NormedSpace ℂ (GraphAmbient (F := F) (V := V) I g ρ a b ha hb) :=
  (graphInnerProductSpace (F := F) (V := V) I g ρ a b ha hb).toNormedSpace
private local instance graphModule :
    Module ℂ (GraphAmbient (F := F) (V := V) I g ρ a b ha hb) :=
  (graphNormedSpace (F := F) (V := V) I g ρ a b ha hb).toModule

/-- Original smooth sections with their old H4 image and actual fifth partials. -/
def graphMap : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
    GraphAmbient I g ρ a b ha hb :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
    ((HermitianSectionH4.smoothEmbeddingH4 I g ρ a b ha hb).prod
      ((WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp (LinearMap.pi fun j =>
        fifthDerivativeL2Linear I (a j.1) (b j.1) (ρ j.1).contMDiff
          (ha j.1) (hb j.1) (EuclideanSpace.single j.2.1 1) (EuclideanSpace.single j.2.2.1 1) (EuclideanSpace.single j.2.2.2.1 1) (EuclideanSpace.single j.2.2.2.2.1 1) (EuclideanSpace.single j.2.2.2.2.2 1))))

private local instance graphContinuousAdd :
    ContinuousAdd (GraphAmbient (F := F) (V := V) I g ρ a b ha hb) := inferInstance
private local instance graphContinuousConstSMul :
    ContinuousConstSMul ℂ (GraphAmbient (F := F) (V := V) I g ρ a b ha hb) := inferInstance

def h5Submodule : Submodule ℂ (GraphAmbient (F := F) (V := V) I g ρ a b ha hb) :=
  (graphMap (F := F) (V := V) I g ρ a b ha hb).range.topologicalClosure

/-- The minimal fifth-order graph completion OVER the existing H4. -/
def H5 := InheritedCarrier (h5Submodule (F := F) (V := V) I g ρ a b ha hb)
instance h5NormedAddCommGroup :
    NormedAddCommGroup (H5 (F := F) (V := V) I g ρ a b ha hb) := by
  unfold H5
  infer_instance

instance h5NormedSpace :
    NormedSpace ℂ (H5 (F := F) (V := V) I g ρ a b ha hb) := by
  unfold H5
  infer_instance
def smoothEmbeddingH5 : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
    H5 I g ρ a b ha hb :=
  (graphMap (F := F) (V := V) I g ρ a b ha hb).codRestrict _ (fun s =>
    (graphMap (F := F) (V := V) I g ρ a b ha hb).range.le_topologicalClosure ⟨s, rfl⟩)

/-- Bounded projection to the unchanged fourth-order completion. -/
def toH4 : H5 (F := F) (V := V) I g ρ a b ha hb →L[ℂ]
    HermitianSectionH4.H4 I g ρ a b ha hb :=
  (WithLp.fstL 2 ℂ _ _).comp (h5Submodule I g ρ a b ha hb).subtypeL

/-- Literal bounded projection through H4 to the ORIGINAL H1. -/
def toH1 : H5 (F := F) (V := V) I g ρ a b ha hb →L[ℂ]
    HermitianSectionH1.H1 I g ρ a b ha hb :=
  (HermitianSectionH4.toH1 I g ρ a b ha hb).comp (toH4 I g ρ a b ha hb)

/-- Projection to the original Hermitian L2 completion, through the existing H4. -/
def inclusion : H5 (F := F) (V := V) I g ρ a b ha hb →L[ℂ]
    L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g) :=
  (HermitianSectionH4.inclusion I g ρ a b ha hb).comp (toH4 I g ρ a b ha hb)

/-- Every ordered fifth derivative is a bounded coordinate on H5. -/
def fifthJetCoordinate (j : J) (i k l m p : Fin (Module.finrank ℝ E)) :
    H5 (F := F) (V := V) I g ρ a b ha hb →L[ℂ] Lp F 2 (volume : Measure EuStd) :=
  (PiLp.proj 2 (fun _ : J × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))))) =>
      Lp F 2 (volume : Measure EuStd)) (j,i,k,l,m,p)).comp
    ((WithLp.sndL 2 ℂ _ _).comp (h5Submodule I g ρ a b ha hb).subtypeL)

omit [SecondCountableTopology F] in
theorem toH4_smoothEmbedding (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    toH4 I g ρ a b ha hb (smoothEmbeddingH5 I g ρ a b ha hb s) =
      HermitianSectionH4.smoothEmbeddingH4 I g ρ a b ha hb s := rfl

omit [SecondCountableTopology F] in
theorem inclusion_smoothEmbedding (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    inclusion I g ρ a b ha hb (smoothEmbeddingH5 I g ρ a b ha hb s) =
      smoothEmbedding I (riemannianVolumeMeasure I M g) s := rfl

omit [SecondCountableTopology F] in
theorem fifthJetCoordinate_smoothEmbedding
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (j : J) (i k l m p : Fin (Module.finrank ℝ E)) :
    fifthJetCoordinate I g ρ a b ha hb j i k l m p (smoothEmbeddingH5 I g ρ a b ha hb s) =
      fifthDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (EuclideanSpace.single m 1) (EuclideanSpace.single p 1) (toSection I _ s) := rfl

omit [SecondCountableTopology F] in
theorem smoothEmbeddingH5_injective :
    Function.Injective (smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hb) := by
  intro s t h
  apply (smoothEmbedding I (riemannianVolumeMeasure I M g)).injective
  exact congrArg (inclusion I g ρ a b ha hb) h

omit [SecondCountableTopology F] in
theorem smoothEmbeddingH5_norm_sq
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖smoothEmbeddingH5 I g ρ a b ha hb s‖ ^ 2 =
      ‖HermitianSectionH4.smoothEmbeddingH4 I g ρ a b ha hb s‖ ^ 2 +
        ∑ j, ‖(graphMap (F := F) (V := V) I g ρ a b ha hb s).snd j‖ ^ 2 := by
  change ‖graphMap I g ρ a b ha hb s‖ ^ 2 = _
  have hp := WithLp.prod_norm_sq_eq_of_L2 (graphMap (F := F) (V := V) I g ρ a b ha hb s)
  have hj := PiLp.norm_sq_eq_of_L2
    (fun _ : J × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))))) =>
      Lp F 2 (volume : Measure EuStd)) (graphMap (F := F) (V := V) I g ρ a b ha hb s).snd
  have hf : (graphMap (F := F) (V := V) I g ρ a b ha hb s).fst =
      HermitianSectionH4.smoothEmbeddingH4 I g ρ a b ha hb s := rfl
  have hfn := congrArg (fun x : HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb => ‖x‖ ^ 2) hf
  exact scalar_add_transport hp hfn hj


instance h5InnerProductSpace :
    InnerProductSpace ℂ (H5 (F := F) (V := V) I g ρ a b ha hb) := by
  unfold H5
  infer_instance

instance h5Complete [CompleteSpace F] : CompleteSpace (H5 (F := F) (V := V) I g ρ a b ha hb) := by
  unfold H5 InheritedCarrier h5Submodule GraphAmbient FifthJetAmbient
  infer_instance
omit [SecondCountableTopology F] in
theorem exists_smooth_sequence (x : H5 (F := F) (V := V) I g ρ a b ha hb) :
    ∃ s : ℕ → SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g),
      Tendsto (fun n => graphMap I g ρ a b ha hb (s n)) atTop (𝓝 x.val) := by
  exact sequence_of_closure_range (graphMap (F := F) (V := V) I g ρ a b ha hb) x.val x.property

omit [SecondCountableTopology F] in
theorem denseRange_smoothEmbeddingH5 :
    DenseRange (smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hb) := by
  intro x
  have hseq := exists_smooth_sequence (F := F) (V := V) I g ρ a b ha hb x
  obtain ⟨s,hs⟩ := hseq
  have ht : Tendsto (fun n => smoothEmbeddingH5 I g ρ a b ha hb (s n)) atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr hs
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => ⟨s n,rfl⟩)

omit [SecondCountableTopology F] in
theorem toH4_norm_le (x : H5 (F := F) (V := V) I g ρ a b ha hb) :
    ‖toH4 I g ρ a b ha hb x‖ ≤ ‖x‖ := WithLp.norm_fst_le _ x.val

omit [SecondCountableTopology F] in
theorem inclusion_norm_le (x : H5 (F := F) (V := V) I g ρ a b ha hb) :
    ‖inclusion I g ρ a b ha hb x‖ ≤ ‖x‖ :=
  (HermitianSectionH4.inclusion_norm_le I g ρ a b ha hb _).trans (toH4_norm_le I g ρ a b ha hb x)

omit [SecondCountableTopology F] in
theorem denseRange_toH4 : DenseRange (toH4 (F := F) (V := V) I g ρ a b ha hb) := by
  apply (HermitianSectionH4.denseRange_smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb).mono
  rintro y ⟨s, rfl⟩
  exact ⟨smoothEmbeddingH5 I g ρ a b ha hb s, rfl⟩

omit [SecondCountableTopology F] in
theorem denseRange_inclusion : DenseRange (inclusion (F := F) (V := V) I g ρ a b ha hb) := by
  apply (denseRange_smoothEmbedding (F := F) (V := V) I (riemannianVolumeMeasure I M g)).mono
  rintro y ⟨s, rfl⟩
  exact ⟨smoothEmbeddingH5 I g ρ a b ha hb s, rfl⟩

omit [SecondCountableTopology F] in
/-- Faithfulness follows from zero-limit closability of the actual first derivative
of each fourth-coordinate derivative, whose L2 limit is controlled by the OLD H4. -/
theorem toH4_eq_zero [FiniteDimensional ℝ F]
    (x : H5 (F := F) (V := V) I g ρ a b ha hb)
    (hx : toH4 I g ρ a b ha hb x = 0) : x = 0 := by
  have hseq := exists_smooth_sequence (F := F) (V := V) I g ρ a b ha hb x
  obtain ⟨s,hs⟩ := hseq
  have hfirst : Tendsto (fun n => HermitianSectionH4.smoothEmbeddingH4 I g ρ a b ha hb (s n))
      atTop (𝓝 0) := by
    have ht := ((WithLp.fstL 2 ℂ
      (HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb)
      (FifthJetAmbient (E := E) (F := F) (J := J))).continuous.tendsto x.val).comp hs
    change Tendsto _ atTop (𝓝 (toH4 I g ρ a b ha hb x)) at ht
    exact tendsto_nhds_eq ht hx
  have hvalues (j : J) (i k l m : Fin (Module.finrank ℝ E)) : Tendsto
      (fun n => HermitianSectionH4.fourthDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff
        (ha j) (hb j) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (EuclideanSpace.single m 1)
        (toSection I _ (s n))) atTop (𝓝 0) := by
    have ht := ((HermitianSectionH4.fourthJetCoordinate I g ρ a b ha hb j i k l m).continuous.tendsto 0).comp hfirst
    have hz := (HermitianSectionH4.fourthJetCoordinate (F := F) (V := V)
      I g ρ a b ha hb j i k l m).map_zero
    exact tendsto_nhds_eq ht hz
  have hcoords (j : J × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)))))) : Tendsto
      (fun n => (graphMap (F := F) (V := V) I g ρ a b ha hb (s n)).snd j) atTop (𝓝 (x.val.snd j)) :=
    (((PiLp.proj 2 (fun _ : J × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))))) =>
      Lp F 2 (volume : Measure EuStd)) j).comp (WithLp.sndL 2 ℂ _ _)).continuous.tendsto x.val).comp hs
  have hfifth0 (j : J) (i k l m p : Fin (Module.finrank ℝ E)) : x.val.snd (j,i,k,l,m,p) = 0 := by
    apply HermitianSectionH1.partial_derivative_closable_toLp_volume p
      (u := fun n => HermitianSectionH4.fourthDerivativeCoordinatesLinear I (a j) (b j)
        (ρ j).contMDiff (ha j) (hb j) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (EuclideanSpace.single m 1)
        (toSection I _ (s n)))
      (fun n => (fourthDerivativeCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (EuclideanSpace.single m 1)).of_le (by simp))
      (fun n => HermitianSectionH4.fourthDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff
        (ha j) (hb j) (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (EuclideanSpace.single m 1))
      (fun n => fifthDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (EuclideanSpace.single m 1) (EuclideanSpace.single p 1))
    · exact hvalues j i k l m
    · exact hcoords (j,i,k,l,m,p)
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact hx
  · apply (WithLp.equiv 2 _).injective
    funext j
    exact hfifth0 j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2.1 j.2.2.2.2.2

omit [SecondCountableTopology F] in
theorem toH4_injective [FiniteDimensional ℝ F] :
    Function.Injective (toH4 (F := F) (V := V) I g ρ a b ha hb) := by
  intro x y h
  have hm := (toH4 (F := F) (V := V) I g ρ a b ha hb).map_sub x y
  have hz := hm.trans (sub_eq_zero.mpr h)
  exact sub_eq_zero.mp (toH4_eq_zero (F := F) (V := V) I g ρ a b ha hb (x-y) hz)

theorem inclusion_injective [FiniteDimensional ℝ F] :
    Function.Injective (inclusion (F := F) (V := V) I g ρ a b ha hb) :=
  (HermitianSectionH4.inclusion_injective (F := F) (V := V) I g ρ a b ha hb).comp
    (toH4_injective (F := F) (V := V) I g ρ a b ha hb)

omit [SecondCountableTopology F] in
theorem toH1_smoothEmbedding
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    toH1 I g ρ a b ha hb (smoothEmbeddingH5 I g ρ a b ha hb s) =
      HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb s := rfl

omit [SecondCountableTopology F] in
theorem toH1_norm_le (x : H5 (F := F) (V := V) I g ρ a b ha hb) :
    ‖toH1 I g ρ a b ha hb x‖ ≤ ‖x‖ :=
  (HermitianSectionH4.toH1_norm_le I g ρ a b ha hb _).trans (toH4_norm_le I g ρ a b ha hb x)

omit [SecondCountableTopology F] in
theorem toH1_injective [FiniteDimensional ℝ F] :
    Function.Injective (toH1 (F := F) (V := V) I g ρ a b ha hb) :=
  (HermitianSectionH4.toH1_injective (F := F) (V := V) I g ρ a b ha hb).comp
    (toH4_injective (F := F) (V := V) I g ρ a b ha hb)

omit [SecondCountableTopology F] in
/-- Every literal fifth graph coordinate is the true outer weak partial of
its existing H4 fourth coordinate. ONE original smooth H5 sequence supplies
both L2 limits. No fifth-order elliptic regularity or reverse weak realization
is an input to this meaning theorem. -/
theorem fifthJetCoordinate_hasWeakPartialDeriv
    (x : H5 (F := F) (V := V) I g ρ a b ha hb)
    (j : J) (i k l m p : Fin (Module.finrank ℝ E)) :
    ∀ L : F →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv p
      (fun y => L (fifthJetCoordinate I g ρ a b ha hb j i k l m p x y))
      (fun y => L (HermitianSectionH4.fourthJetCoordinate I g ρ a b ha hb j i k l m
        (toH4 I g ρ a b ha hb x) y)) Set.univ := by
  have hseq := exists_smooth_sequence (F := F) (V := V) I g ρ a b ha hb x
  obtain ⟨s,hs⟩ := hseq
  have ht : Tendsto (fun n => smoothEmbeddingH5 I g ρ a b ha hb (s n)) atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr hs
  apply VectorWeakDerivative.hasWeakPartialDeriv_of_smooth_tendsto_toLp_volume p
    (fun n => (fourthDerivativeCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (EuclideanSpace.single m 1)).of_le (by simp))
    (fun n => HermitianSectionH4.fourthDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (EuclideanSpace.single m 1))
    (fun n => fifthDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (EuclideanSpace.single m 1) (EuclideanSpace.single p 1))
  · have hh := ((HermitianSectionH4.fourthJetCoordinate I g ρ a b ha hb j i k l m).continuous.tendsto _).comp
      (((toH4 I g ρ a b ha hb).continuous.tendsto x).comp ht)
    convert hh using 1
    funext n
    rfl
  · have hh := ((fifthJetCoordinate I g ρ a b ha hb j i k l m p).continuous.tendsto x).comp ht
    convert hh using 1
    funext n
    rfl

end FiniteCharts
end IndexTheory.Index.HermitianSectionH5
