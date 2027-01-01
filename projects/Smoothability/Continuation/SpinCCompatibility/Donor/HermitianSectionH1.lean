import Continuation.SpinCCompatibility.Donor.HermitianSectionChartL2
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Literal finite-cutoff H1 graph carrier and density only.
The donor closability and injectivity proof blocks are not included in this slice. -/
noncomputable section
namespace IndexTheory.Index.HermitianSectionH1
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
open scoped IndexTheory.Index.ComplexSmoothSections

section OriginalSections
open Bundle IndexTheory.Index HermitianSectionL2 IndexTheory.Index.HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold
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

/-- The ACTUAL first derivative of the actual cutoff coordinates is complex
linear in the original smooth section. It is not bounded for the L2 norm. -/
def derivativeCoordinatesLinear (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) (v : EuStd) :
    ContMDiffSection I F ∞ V →ₗ[ℂ] (EuStd → F) where
  toFun s := fun y => fderiv ℝ (chartCoordinatesLinear I a b ρ s) y v
  map_add' s t := by
    ext y
    change fderiv ℝ (chartCoordinatesLinear I a b ρ (s + t)) y v =
      fderiv ℝ (chartCoordinatesLinear I a b ρ s) y v +
        fderiv ℝ (chartCoordinatesLinear I a b ρ t) y v
    rw [(chartCoordinatesLinear I a b ρ).map_add,
      fderiv_add
        ((chartCoordinates_contDiff I a b hρ hρa hρb s).differentiable (by simp)).differentiableAt
        ((chartCoordinates_contDiff I a b hρ hρa hρb t).differentiable (by simp)).differentiableAt]
    rfl
  map_smul' z s := by
    ext y
    change fderiv ℝ (chartCoordinatesLinear I a b ρ (z • s)) y v =
      z • fderiv ℝ (chartCoordinatesLinear I a b ρ s) y v
    rw [(chartCoordinatesLinear I a b ρ).map_smul,
      fderiv_const_smul
        ((chartCoordinates_contDiff I a b hρ hρa hρb s).differentiable (by simp)).differentiableAt
        z]
    rfl

def derivativeL2Linear (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) (v : EuStd) :
    ContMDiffSection I F ∞ V →ₗ[ℂ] Lp F 2 (volume : Measure EuStd) where
  toFun s := (chartCoordinates_fderiv_memLp I a b hρ hρa hρb s v).toLp
    (fun y => fderiv ℝ (chartCoordinatesLinear I a b ρ s) y v)
  map_add' s t := by
    apply Lp.ext
    filter_upwards [(chartCoordinates_fderiv_memLp I a b hρ hρa hρb (s+t) v).coeFn_toLp,
      (chartCoordinates_fderiv_memLp I a b hρ hρa hρb s v).coeFn_toLp,
      (chartCoordinates_fderiv_memLp I a b hρ hρa hρb t v).coeFn_toLp,
      Lp.coeFn_add ((chartCoordinates_fderiv_memLp I a b hρ hρa hρb s v).toLp _)
        ((chartCoordinates_fderiv_memLp I a b hρ hρa hρb t v).toLp _)] with y hst hs ht hadd
    rw [hadd, Pi.add_apply, hst, hs, ht]
    exact congrFun ((derivativeCoordinatesLinear I a b hρ hρa hρb v).map_add s t) y
  map_smul' z s := by
    apply Lp.ext
    filter_upwards [(chartCoordinates_fderiv_memLp I a b hρ hρa hρb (z • s) v).coeFn_toLp,
      (chartCoordinates_fderiv_memLp I a b hρ hρa hρb s v).coeFn_toLp,
      Lp.coeFn_smul z ((chartCoordinates_fderiv_memLp I a b hρ hρa hρb s v).toLp _)]
      with y hzs hs hsmul
    simp only [RingHom.id_apply]
    rw [hsmul, Pi.smul_apply, hzs, hs]
    exact congrFun ((derivativeCoordinatesLinear I a b hρ hρa hρb v).map_smul z s) y


section FiniteCharts
variable [T2Space M] [UnitaryAtlas F V] [SecondCountableTopology F]
private local instance h1Borel : MeasurableSpace M := borel M
private local instance h1BorelSpace : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]

/-- Actual chart values and derivatives in the finite L2 Hilbert product. -/
abbrev ChartAmbient := PiLp 2 (fun _ : J × Option (Fin (Module.finrank ℝ E)) =>
  Lp F 2 (volume : Measure EuStd))

/-- The outer product also has its genuine L2 norm, not the usual max norm. -/
abbrev GraphAmbient := WithLp 2
  (L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g) ×
    ChartAmbient (E := E) (F := F) (J := J))

variable (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

/-- The original smooth graph; the actual finite partition of unity is
geometric input, so the cutoffs cannot all vanish on a nonempty manifold. -/
def graphMap : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
    GraphAmbient (J := J) (F := F) (V := V) I g :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
    ((smoothEmbedding I (riemannianVolumeMeasure I M g)).toLinearMap.prod
      ((WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp (LinearMap.pi fun j =>
        match j.2 with
        | none => smoothChartL2 I g (a j.1) (b j.1) (ρ j.1).contMDiff (ha j.1) (hb j.1)
        | some i => derivativeL2Linear I (a j.1) (b j.1) (ρ j.1).contMDiff
            (ha j.1) (hb j.1) (EuclideanSpace.single i 1))))

def h1Submodule : Submodule ℂ (GraphAmbient (J := J) (F := F) (V := V) I g) :=
  (graphMap I g ρ a b ha hb).range.topologicalClosure

/-- The actual completion of the finite-cutoff derivative graph, with its
inherited Hilbert norm. No projection faithfulness is assumed. -/
abbrev H1 := h1Submodule I g ρ a b ha hb

def smoothEmbeddingH1 : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
    H1 I g ρ a b ha hb :=
  (graphMap I g ρ a b ha hb).codRestrict _ (fun s =>
    (graphMap I g ρ a b ha hb).range.le_topologicalClosure ⟨s, rfl⟩)

def inclusion : H1 I g ρ a b ha hb →L[ℂ]
    L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g) :=
  (WithLp.fstL 2 ℂ _ _).comp
    (h1Submodule I g ρ a b ha hb).subtypeL

omit [SecondCountableTopology F] in
theorem inclusion_smoothEmbedding
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    inclusion I g ρ a b ha hb (smoothEmbeddingH1 I g ρ a b ha hb s) =
      smoothEmbedding I (riemannianVolumeMeasure I M g) s := rfl

omit [SecondCountableTopology F] in
theorem smoothEmbeddingH1_injective :
    Function.Injective (smoothEmbeddingH1 (F := F) (V := V) I g ρ a b ha hb) := by
  intro s t h
  apply (smoothEmbedding I (riemannianVolumeMeasure I M g)).injective
  exact congrArg (inclusion I g ρ a b ha hb) h

omit [SecondCountableTopology F] in
theorem smoothEmbeddingH1_norm_sq
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ^ 2 =
      ‖s‖ ^ 2 + ∑ j, ‖(graphMap I g ρ a b ha hb s).snd j‖ ^ 2 := by
  change ‖graphMap I g ρ a b ha hb s‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  change ‖smoothEmbedding I (riemannianVolumeMeasure I M g) s‖ ^ 2 + _ = _
  rw [(smoothEmbedding I (riemannianVolumeMeasure I M g)).norm_map]


instance h1Complete [CompleteSpace F] : CompleteSpace (H1 (F := F) (V := V) I g ρ a b ha hb) := by
  unfold H1 h1Submodule
  infer_instance

omit [SecondCountableTopology F] in
theorem exists_smooth_sequence (x : H1 (F := F) (V := V) I g ρ a b ha hb) :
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
theorem denseRange_smoothEmbeddingH1 :
    DenseRange (smoothEmbeddingH1 (F := F) (V := V) I g ρ a b ha hb) := by
  intro x
  obtain ⟨s, hs⟩ := exists_smooth_sequence I g ρ a b ha hb x
  have ht : Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb (s n)) atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr hs
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => Set.mem_range_self (s n))

omit [SecondCountableTopology F] in
theorem inclusion_norm_le (x : H1 (F := F) (V := V) I g ρ a b ha hb) :
    ‖inclusion I g ρ a b ha hb x‖ ≤ ‖x‖ :=
  WithLp.norm_fst_le _ x.val

omit [SecondCountableTopology F] in
theorem denseRange_inclusion : DenseRange (inclusion (F := F) (V := V) I g ρ a b ha hb) := by
  apply (denseRange_smoothEmbedding (F := F) (V := V) I (riemannianVolumeMeasure I M g)).mono
  rintro y ⟨s, rfl⟩
  exact ⟨smoothEmbeddingH1 I g ρ a b ha hb s, rfl⟩


end FiniteCharts
end OriginalSections
end IndexTheory.Index.HermitianSectionH1
end
