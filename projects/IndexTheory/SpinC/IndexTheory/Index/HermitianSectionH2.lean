import IndexTheory.Index.HermitianSectionH1

/-! The minimal order-two Hermitian section completion over the existing H1.
The second jet has ALL ordered coordinate pairs, for the original defining
cutoffs, base charts and bundle charts. No maximal weak-jet realization or
elliptic regularity is asserted by this construction. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.HermitianSectionH2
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

/-- The first cutoff derivative is still globally smooth on the exact Euclidean model. -/
theorem derivativeCoordinates_contDiff (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet)
    (s : ContMDiffSection I F ∞ V) (v : EuStd) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ (chartCoordinatesLinear I a b ρ s) y v) :=
  ((chartCoordinates_contDiff I a b hρ hρa hρb s).contDiff_fderiv_apply (by simp)).comp
    (contDiff_id.prodMk contDiff_const)

/-- Ordered second coordinate derivatives are genuine L2 functions. -/
theorem secondDerivativeCoordinates_memLp (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet)
    (s : ContMDiffSection I F ∞ V) (v w : EuStd) :
    MemLp (fun y => fderiv ℝ (fun z =>
      fderiv ℝ (chartCoordinatesLinear I a b ρ s) z v) y w) 2 volume :=
  (((derivativeCoordinates_contDiff I a b hρ hρa hρb s v).continuous_fderiv
    (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (((chartCoordinates_hasCompactSupport I a b hρa s).fderiv_apply ℝ v).fderiv_apply ℝ w)

/-- Ordered second cutoff differentiation is complex linear in the original section. -/
def secondDerivativeCoordinatesLinear (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) (v w : EuStd) :
    ContMDiffSection I F ∞ V →ₗ[ℂ] (EuStd → F) where
  toFun s := fun y => fderiv ℝ
    (HermitianSectionH1.derivativeCoordinatesLinear I a b hρ hρa hρb v s) y w
  map_add' s t := by
    ext y
    change fderiv ℝ (HermitianSectionH1.derivativeCoordinatesLinear I a b hρ hρa hρb v (s+t)) y w = _
    have hs : DifferentiableAt ℝ (HermitianSectionH1.derivativeCoordinatesLinear I a b hρ hρa hρb v s) y :=
      ((derivativeCoordinates_contDiff I a b hρ hρa hρb s v).differentiable (by simp)).differentiableAt
    have ht : DifferentiableAt ℝ (HermitianSectionH1.derivativeCoordinatesLinear I a b hρ hρa hρb v t) y :=
      ((derivativeCoordinates_contDiff I a b hρ hρa hρb t v).differentiable (by simp)).differentiableAt
    rw [(HermitianSectionH1.derivativeCoordinatesLinear I a b hρ hρa hρb v).map_add,
      fderiv_add hs ht]
    rfl
  map_smul' z s := by
    ext y
    change fderiv ℝ (HermitianSectionH1.derivativeCoordinatesLinear I a b hρ hρa hρb v (z • s)) y w = _
    have hs : DifferentiableAt ℝ (HermitianSectionH1.derivativeCoordinatesLinear I a b hρ hρa hρb v s) y :=
      ((derivativeCoordinates_contDiff I a b hρ hρa hρb s v).differentiable (by simp)).differentiableAt
    rw [(HermitianSectionH1.derivativeCoordinatesLinear I a b hρ hρa hρb v).map_smul,
      fderiv_const_smul hs z]
    rfl

/-- Actual ordered second derivatives, as L2 classes for Euclidean volume. -/
def secondDerivativeL2Linear (a b : M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρa : tsupport ρ ⊆ (chartAt H a).source)
    (hρb : tsupport ρ ⊆ (trivializationAt F V b).baseSet) (v w : EuStd) :
    ContMDiffSection I F ∞ V →ₗ[ℂ] Lp F 2 (volume : Measure EuStd) where
  toFun s := (secondDerivativeCoordinates_memLp I a b hρ hρa hρb s v w).toLp
    (fun y => fderiv ℝ (fun z => fderiv ℝ (chartCoordinatesLinear I a b ρ s) z v) y w)
  map_add' s t := by
    apply Lp.ext
    filter_upwards [(secondDerivativeCoordinates_memLp I a b hρ hρa hρb (s+t) v w).coeFn_toLp,
      (secondDerivativeCoordinates_memLp I a b hρ hρa hρb s v w).coeFn_toLp,
      (secondDerivativeCoordinates_memLp I a b hρ hρa hρb t v w).coeFn_toLp,
      Lp.coeFn_add ((secondDerivativeCoordinates_memLp I a b hρ hρa hρb s v w).toLp _)
        ((secondDerivativeCoordinates_memLp I a b hρ hρa hρb t v w).toLp _)] with y hst hs ht hadd
    rw [hadd, Pi.add_apply, hst, hs, ht]
    exact congrFun ((secondDerivativeCoordinatesLinear I a b hρ hρa hρb v w).map_add s t) y
  map_smul' z s := by
    apply Lp.ext
    filter_upwards [(secondDerivativeCoordinates_memLp I a b hρ hρa hρb (z • s) v w).coeFn_toLp,
      (secondDerivativeCoordinates_memLp I a b hρ hρa hρb s v w).coeFn_toLp,
      Lp.coeFn_smul z ((secondDerivativeCoordinates_memLp I a b hρ hρa hρb s v w).toLp _)] with y hzs hs hsmul
    simp only [RingHom.id_apply]
    rw [hsmul, Pi.smul_apply, hzs, hs]
    exact congrFun ((secondDerivativeCoordinatesLinear I a b hρ hρa hρb v w).map_smul z s) y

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

/-- All ordered second partials, with no symmetry quotient and genuine L2 norms. -/
abbrev SecondJetAmbient := PiLp 2
  (fun _ : J × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) =>
    Lp F 2 (volume : Measure EuStd))

/-- The first factor is literally the previously constructed H1. -/
abbrev GraphAmbient := WithLp 2
  (HermitianSectionH1.H1 (F := F) (V := V) I g ρ a b ha hb ×
    SecondJetAmbient (E := E) (F := F) (J := J))

/-- Original smooth sections with their old H1 image and actual second partials. -/
def graphMap : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
    GraphAmbient I g ρ a b ha hb :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
    ((HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb).prod
      ((WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp (LinearMap.pi fun j =>
        secondDerivativeL2Linear I (a j.1) (b j.1) (ρ j.1).contMDiff
          (ha j.1) (hb j.1) (EuclideanSpace.single j.2.1 1) (EuclideanSpace.single j.2.2 1))))

def h2Submodule : Submodule ℂ (GraphAmbient (F := F) (V := V) I g ρ a b ha hb) :=
  (graphMap I g ρ a b ha hb).range.topologicalClosure

/-- The minimal second-order graph completion OVER the existing H1. -/
abbrev H2 := h2Submodule I g ρ a b ha hb

def smoothEmbeddingH2 : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
    H2 I g ρ a b ha hb :=
  (graphMap I g ρ a b ha hb).codRestrict _ (fun s =>
    (graphMap I g ρ a b ha hb).range.le_topologicalClosure ⟨s, rfl⟩)

/-- Bounded projection to the unchanged first-order completion. -/
def toH1 : H2 (F := F) (V := V) I g ρ a b ha hb →L[ℂ]
    HermitianSectionH1.H1 I g ρ a b ha hb :=
  (WithLp.fstL 2 ℂ _ _).comp (h2Submodule I g ρ a b ha hb).subtypeL

/-- Projection to the original Hermitian L2 completion, through the existing H1. -/
def inclusion : H2 (F := F) (V := V) I g ρ a b ha hb →L[ℂ]
    L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g) :=
  (HermitianSectionH1.inclusion I g ρ a b ha hb).comp (toH1 I g ρ a b ha hb)

/-- Every ordered second derivative is a bounded coordinate on H2. -/
def secondJetCoordinate (j : J) (i k : Fin (Module.finrank ℝ E)) :
    H2 (F := F) (V := V) I g ρ a b ha hb →L[ℂ] Lp F 2 (volume : Measure EuStd) :=
  (PiLp.proj 2 (fun _ : J × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) =>
      Lp F 2 (volume : Measure EuStd)) (j,i,k)).comp
    ((WithLp.sndL 2 ℂ _ _).comp (h2Submodule I g ρ a b ha hb).subtypeL)

omit [SecondCountableTopology F] in
theorem toH1_smoothEmbedding (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    toH1 I g ρ a b ha hb (smoothEmbeddingH2 I g ρ a b ha hb s) =
      HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb s := rfl

omit [SecondCountableTopology F] in
theorem inclusion_smoothEmbedding (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    inclusion I g ρ a b ha hb (smoothEmbeddingH2 I g ρ a b ha hb s) =
      smoothEmbedding I (riemannianVolumeMeasure I M g) s := rfl

omit [SecondCountableTopology F] in
theorem secondJetCoordinate_smoothEmbedding
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (j : J) (i k : Fin (Module.finrank ℝ E)) :
    secondJetCoordinate I g ρ a b ha hb j i k (smoothEmbeddingH2 I g ρ a b ha hb s) =
      secondDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (toSection I _ s) := rfl

omit [SecondCountableTopology F] in
theorem smoothEmbeddingH2_injective :
    Function.Injective (smoothEmbeddingH2 (F := F) (V := V) I g ρ a b ha hb) := by
  intro s t h
  apply (smoothEmbedding I (riemannianVolumeMeasure I M g)).injective
  exact congrArg (inclusion I g ρ a b ha hb) h

omit [SecondCountableTopology F] in
theorem smoothEmbeddingH2_norm_sq
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖smoothEmbeddingH2 I g ρ a b ha hb s‖ ^ 2 =
      ‖HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb s‖ ^ 2 +
        ∑ j, ‖(graphMap I g ρ a b ha hb s).snd j‖ ^ 2 := by
  change ‖graphMap I g ρ a b ha hb s‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  rfl

/-- The original Hilbert product induces the complex inner product with its existing norm. -/
instance h2InnerProductSpace : InnerProductSpace ℂ (H2 (F := F) (V := V) I g ρ a b ha hb) := by
  letI : NormedAddCommGroup (HermitianSectionH1.H1 (F := F) (V := V) I g ρ a b ha hb) := inferInstance
  letI : InnerProductSpace ℂ (HermitianSectionH1.H1 (F := F) (V := V) I g ρ a b ha hb) := inferInstance
  unfold H2 h2Submodule
  infer_instance

instance h2Complete [CompleteSpace F] : CompleteSpace (H2 (F := F) (V := V) I g ρ a b ha hb) := by
  unfold H2 h2Submodule
  infer_instance

omit [SecondCountableTopology F] in
theorem exists_smooth_sequence (x : H2 (F := F) (V := V) I g ρ a b ha hb) :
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
theorem denseRange_smoothEmbeddingH2 :
    DenseRange (smoothEmbeddingH2 (F := F) (V := V) I g ρ a b ha hb) := by
  intro x
  obtain ⟨s, hs⟩ := exists_smooth_sequence I g ρ a b ha hb x
  have ht : Tendsto (fun n => smoothEmbeddingH2 I g ρ a b ha hb (s n)) atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr hs
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => Set.mem_range_self (s n))

omit [SecondCountableTopology F] in
theorem toH1_norm_le (x : H2 (F := F) (V := V) I g ρ a b ha hb) :
    ‖toH1 I g ρ a b ha hb x‖ ≤ ‖x‖ := WithLp.norm_fst_le _ x.val

omit [SecondCountableTopology F] in
theorem inclusion_norm_le (x : H2 (F := F) (V := V) I g ρ a b ha hb) :
    ‖inclusion I g ρ a b ha hb x‖ ≤ ‖x‖ :=
  (HermitianSectionH1.inclusion_norm_le I g ρ a b ha hb _).trans (toH1_norm_le I g ρ a b ha hb x)

omit [SecondCountableTopology F] in
theorem denseRange_toH1 : DenseRange (toH1 (F := F) (V := V) I g ρ a b ha hb) := by
  apply (HermitianSectionH1.denseRange_smoothEmbeddingH1 (F := F) (V := V) I g ρ a b ha hb).mono
  rintro y ⟨s, rfl⟩
  exact ⟨smoothEmbeddingH2 I g ρ a b ha hb s, rfl⟩

omit [SecondCountableTopology F] in
theorem denseRange_inclusion : DenseRange (inclusion (F := F) (V := V) I g ρ a b ha hb) := by
  apply (denseRange_smoothEmbedding (F := F) (V := V) I (riemannianVolumeMeasure I M g)).mono
  rintro y ⟨s, rfl⟩
  exact ⟨smoothEmbeddingH2 I g ρ a b ha hb s, rfl⟩

omit [SecondCountableTopology F] in
/-- Faithfulness follows from zero-limit closability of the actual first derivative
of each first-coordinate derivative, whose L2 limit is controlled by the OLD H1. -/
theorem toH1_eq_zero [FiniteDimensional ℝ F]
    (x : H2 (F := F) (V := V) I g ρ a b ha hb)
    (hx : toH1 I g ρ a b ha hb x = 0) : x = 0 := by
  obtain ⟨s, hs⟩ := exists_smooth_sequence I g ρ a b ha hb x
  have hfirst : Tendsto (fun n => HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb (s n))
      atTop (𝓝 0) := by
    have ht := ((WithLp.fstL 2 ℂ
      (HermitianSectionH1.H1 (F := F) (V := V) I g ρ a b ha hb)
      (SecondJetAmbient (E := E) (F := F) (J := J))).continuous.tendsto x.val).comp hs
    change Tendsto _ atTop (𝓝 (toH1 I g ρ a b ha hb x)) at ht
    rw [hx] at ht
    exact ht
  have hvalues (j : J) (i : Fin (Module.finrank ℝ E)) : Tendsto
      (fun n => HermitianSectionH1.derivativeL2Linear I (a j) (b j) (ρ j).contMDiff
        (ha j) (hb j) (EuclideanSpace.single i 1) (toSection I _ (s n))) atTop (𝓝 0) := by
    have ht := (((PiLp.proj 2
        (fun _ : J × Option (Fin (Module.finrank ℝ E)) => Lp F 2 (volume : Measure EuStd))
        (j, some i)).comp ((WithLp.sndL 2 ℂ _ _).comp
          (HermitianSectionH1.h1Submodule (F := F) (V := V) I g ρ a b ha hb).subtypeL)).continuous.tendsto 0).comp hfirst
    convert ht using 1
    · funext n
      rfl
    · simp only [map_zero]
  have hcoords (j : J × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))) : Tendsto
      (fun n => (graphMap I g ρ a b ha hb (s n)).snd j) atTop (𝓝 (x.val.snd j)) :=
    (((PiLp.proj 2 (fun _ : J × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) =>
      Lp F 2 (volume : Measure EuStd)) j).comp (WithLp.sndL 2 ℂ _ _)).continuous.tendsto x.val).comp hs
  have hsecond0 (j : J) (i k : Fin (Module.finrank ℝ E)) : x.val.snd (j,i,k) = 0 := by
    apply HermitianSectionH1.partial_derivative_closable_toLp_volume k
      (u := fun n y => fderiv ℝ
        (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ (s n))) y (EuclideanSpace.single i 1))
      (fun n => (derivativeCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (toSection I _ (s n)) (EuclideanSpace.single i 1)).of_le (by simp))
      (fun n => chartCoordinates_fderiv_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (toSection I _ (s n)) (EuclideanSpace.single i 1))
      (fun n => secondDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1))
    · exact hvalues j i
    · exact hcoords (j,i,k)
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact hx
  · apply (WithLp.equiv 2 _).injective
    funext j
    exact hsecond0 j.1 j.2.1 j.2.2

omit [SecondCountableTopology F] in
theorem toH1_injective [FiniteDimensional ℝ F] :
    Function.Injective (toH1 (F := F) (V := V) I g ρ a b ha hb) := by
  intro x y h
  have hz : toH1 I g ρ a b ha hb (x-y) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp (toH1_eq_zero I g ρ a b ha hb (x-y) hz)

theorem inclusion_injective [FiniteDimensional ℝ F] :
    Function.Injective (inclusion (F := F) (V := V) I g ρ a b ha hb) :=
  (HermitianSectionH1.inclusion_injective I g ρ a b ha hb).comp (toH1_injective I g ρ a b ha hb)

end FiniteCharts
end IndexTheory.Index.HermitianSectionH2
