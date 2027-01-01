import IndexTheory.Index.MetricCotangentL2Real
import IndexTheory.Index.HermitianSectionH1

/-!
# Reality on the original metric cotangent H1 graph completion

Conjugation commutes with the actual defining cutoff chart coordinates and
their actual first derivatives. The resulting real H1 space is a closed
subspace of the literal existing complex H1, with its inherited graph norm.
-/
noncomputable section
open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.MetricCotangentH1Real
open MetricComplexCotangent MetricCotangentL2Real HermitianSectionChartL2 HermitianSectionH1

/-- Coordinate conjugation is a real-linear isometry of the actual C4 model. -/
def modelConjugation : C4 →ₗᵢ[ℝ] C4 where
  toFun z := WithLp.toLp 2 (fun r => star (z r))
  map_add' z w := by
    ext r
    exact star_add _ _
  map_smul' a z := by
    ext r
    change star (a • z r) = a • star (z r)
    simp [Complex.real_smul]
  norm_map' z := by
    change ‖(WithLp.toLp 2 (fun r => star (z r)) : C4)‖ = ‖z‖
    have h : ‖(WithLp.toLp 2 (fun r => star (z r)) : C4)‖^2 = ‖z‖^2 := by
      rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro r _
      simp only [norm_star]
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun r => star (z r)) : C4),norm_nonneg z]

@[simp] theorem modelConjugation_apply (z : C4) (r : Fin 4) :
    (modelConjugation z).ofLp r = star (z.ofLp r) := rfl

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

/-- Every actual bundle trivialization commutes with the original conjugation. -/
theorem trivialization_conjugate (b x : M)
    (hx : x ∈ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) :
    (trivializationAt C4 Q.complexCore.Fiber b).linearMapAt ℂ x (Q.conjugateSection s x) =
      modelConjugation ((trivializationAt C4 Q.complexCore.Fiber b).linearMapAt ℂ x (s x)) := by
  rw [(trivializationAt C4 Q.complexCore.Fiber b).coe_linearMapAt_of_mem (R := ℂ) hx]
  apply PiLp.ext
  intro r
  exact Q.conjugateSection_localTriv s (Q.indexAt b) x r

/-- Real cutoffs and the actual zero-extended chart coordinates commute with conjugation. -/
theorem cutoffCoordinates_conjugate (b : M) {χ : M → ℝ}
    (hχ : tsupport χ ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) :
    cutoffCoordinates I b χ (Q.conjugateSection s) =
      fun x => modelConjugation (cutoffCoordinates I b χ s x) := by
  funext x
  by_cases hx : χ x = 0
  · simp only [cutoffCoordinates,hx,zero_smul,map_zero]
  · have hb := hχ (subset_tsupport χ hx)
    change χ x • _ = modelConjugation (χ x • _)
    rw [map_smul,trivialization_conjugate Q b x hb s]

/-- This is the SAME pushed coordinate map used to define the existing H1. -/
theorem chartCoordinates_conjugate (a b : M) {χ : M → ℝ}
    (hχ : tsupport χ ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) :
    chartCoordinatesLinear I a b χ (Q.conjugateSection s) =
      fun y => modelConjugation (chartCoordinatesLinear I a b χ s y) := by
  change pushed I a (cutoffCoordinates I b χ (Q.conjugateSection s)) = _
  rw [cutoffCoordinates_conjugate Q b hχ s]
  funext y
  change pushed I a (fun x => modelConjugation (cutoffCoordinates I b χ s x)) y =
    modelConjugation (pushed I a (cutoffCoordinates I b χ s) y)
  simp only [pushed]
  split_ifs
  · rfl
  · exact (modelConjugation.map_zero).symm

variable [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] in
/-- The actual first derivative, without a weak or formal derivative premise. -/
theorem chartDerivative_conjugate (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) (y v : EuStd) :
    fderiv ℝ (chartCoordinatesLinear I a b χ (Q.conjugateSection s)) y v =
      modelConjugation (fderiv ℝ (chartCoordinatesLinear I a b χ s) y v) := by
  rw [chartCoordinates_conjugate Q a b hb s]
  have h := modelConjugation.toContinuousLinearMap.hasFDerivAt.comp y
    ((chartCoordinates_contDiff I a b hχ ha hb s).differentiable (by simp)).differentiableAt.hasFDerivAt
  exact congrArg (fun T : EuStd →L[ℝ] C4 => T v) h.fderiv

/-- The literal ordinary-L2 value coordinate norm is preserved. -/
theorem smoothChartL2_conjugate_norm (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) :
    ‖smoothChartL2 I g a b hχ ha hb (Q.conjugateSection s)‖ =
      ‖smoothChartL2 I g a b hχ ha hb s‖ := by
  change ‖(chartCoordinates_memLp I a b hχ ha hb (Q.conjugateSection s)).toLp _‖ =
    ‖(chartCoordinates_memLp I a b hχ ha hb s).toLp _‖
  rw [Lp.norm_toLp,Lp.norm_toLp]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae
    (chartCoordinates_memLp I a b hχ ha hb (Q.conjugateSection s)).aestronglyMeasurable
    (chartCoordinates_memLp I a b hχ ha hb s).aestronglyMeasurable
  exact Eventually.of_forall (fun y => by
    rw [congrFun (chartCoordinates_conjugate Q a b hb s) y,modelConjugation.norm_map])

omit [T2Space M] in
/-- The literal ordinary-L2 derivative coordinate norm is preserved. -/
theorem derivativeL2_conjugate_norm (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) (v : EuStd) :
    ‖derivativeL2Linear I a b hχ ha hb v (Q.conjugateSection s)‖ =
      ‖derivativeL2Linear I a b hχ ha hb v s‖ := by
  change ‖(chartCoordinates_fderiv_memLp I a b hχ ha hb (Q.conjugateSection s) v).toLp _‖ =
    ‖(chartCoordinates_fderiv_memLp I a b hχ ha hb s v).toLp _‖
  rw [Lp.norm_toLp,Lp.norm_toLp]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae
    (chartCoordinates_fderiv_memLp I a b hχ ha hb (Q.conjugateSection s) v).aestronglyMeasurable
    (chartCoordinates_fderiv_memLp I a b hχ ha hb s v).aestronglyMeasurable
  exact Eventually.of_forall (fun y => by
    rw [chartDerivative_conjugate Q a b hχ ha hb s y v,modelConjugation.norm_map])

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)

/-- This is literally the existing HermitianSectionH1 carrier on this actual core. -/
abbrev ComplexH1 := HermitianSectionH1.H1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb

private local instance complexH1RealNormedSpace : NormedSpace ℝ (ComplexH1 Q ρ a b ha hb) :=
  NormedSpace.restrictScalars ℝ ℂ (ComplexH1 Q ρ a b ha hb)

private local instance complexH1RealBoundedSMul : IsBoundedSMul ℝ (ComplexH1 Q ρ a b ha hb) :=
  IsBoundedSMul.of_norm_smul_le (fun c u => by
    change ‖(c : ℂ) • u‖ ≤ ‖c‖ * ‖u‖
    simpa only [Complex.norm_real] using norm_smul_le (c : ℂ) u)

/-- The ENTIRE old H1 graph norm, including its original L2 and all defining
value/first-derivative coordinates, is preserved. -/
theorem smoothH1_conjugate_norm (s : HermitianSectionL2.SmoothL2
    (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)) :
    ‖smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (smoothConjugate Q s)‖ =
      ‖smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s‖ := by
  have h : ‖smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (smoothConjugate Q s)‖^2 =
      ‖smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s‖^2 := by
    rw [smoothEmbeddingH1_norm_sq,smoothEmbeddingH1_norm_sq,conjugateSection_l2_norm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rcases j with ⟨j,i⟩
    cases i with
    | none =>
      exact congrArg (fun t : ℝ => t^2)
        (smoothChartL2_conjugate_norm Q (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s)
    | some i =>
      exact congrArg (fun t : ℝ => t^2)
        (derivativeL2_conjugate_norm Q (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s
          (EuclideanSpace.single i 1))
  nlinarith [norm_nonneg (smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (smoothConjugate Q s)),
    norm_nonneg (smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s)]

/-- Reality is extended into the SAME complex H1 using its original smooth density. -/
def conjugationH1 : ComplexH1 Q ρ a b ha hb →ₗᵢ[ℝ] ComplexH1 Q ρ a b ha hb := by
  let e : HermitianSectionL2.SmoothL2 (F := C4) (V := Q.complexCore.Fiber)
      I (riemannianVolumeMeasure I M g) →ₗ[ℝ] ComplexH1 Q ρ a b ha hb :=
    (smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ
  let f := e.comp (smoothConjugation Q).toLinearMap
  have hd : DenseRange e :=
    denseRange_smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb
  have hn : ∀ s, ‖f s‖ = ‖e s‖ := smoothH1_conjugate_norm Q ρ a b ha hb
  exact f.extendOfIsometry (e := e) hd hn

theorem conjugationH1_smooth (s : HermitianSectionL2.SmoothL2
    (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)) :
    conjugationH1 Q ρ a b ha hb (smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s) =
      smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (smoothConjugate Q s) :=
  by
    unfold conjugationH1
    exact LinearMap.extendOfIsometry_eq
      (((smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ).comp
        (smoothConjugation Q).toLinearMap)
      (denseRange_smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
      (e := (smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ)
      (smoothH1_conjugate_norm Q ρ a b ha hb) s

/-- The actual lower inclusion commutes with the already constructed L2 conjugation. -/
theorem inclusion_conjugationH1 (u : ComplexH1 Q ρ a b ha hb) :
    inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (conjugationH1 Q ρ a b ha hb u) =
      conjugation Q (inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u) := by
  apply isClosed_property (denseRange_smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (isClosed_eq ((inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).continuous.comp
      (conjugationH1 Q ρ a b ha hb).continuous)
      ((conjugation Q).continuous.comp (inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).continuous))
  intro s
  dsimp only [Function.comp_apply]
  exact (congrArg (inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) (conjugationH1_smooth Q ρ a b ha hb s)).trans
    (conjugation_smooth Q s).symm

theorem conjugationH1_involutive : Function.Involutive (conjugationH1 Q ρ a b ha hb) := by
  intro u
  apply (inclusion_injective (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
  exact (inclusion_conjugationH1 Q ρ a b ha hb _).trans
    ((congrArg (conjugation Q) (inclusion_conjugationH1 Q ρ a b ha hb u)).trans
      (conjugation_involutive Q (inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u)))


/-- Real H1 coefficients form a closed subspace of the ORIGINAL complex H1. -/
def realH1Subspace : Submodule ℝ (ComplexH1 Q ρ a b ha hb) :=
  LinearMap.ker ((conjugationH1 Q ρ a b ha hb).toLinearMap - LinearMap.id)

theorem mem_realH1Subspace (u : ComplexH1 Q ρ a b ha hb) :
    u ∈ realH1Subspace Q ρ a b ha hb ↔ conjugationH1 Q ρ a b ha hb u = u := by
  change conjugationH1 Q ρ a b ha hb u - u = 0 ↔ _
  exact sub_eq_zero

theorem isClosed_realH1Subspace : IsClosed (realH1Subspace Q ρ a b ha hb : Set (ComplexH1 Q ρ a b ha hb)) := by
  have h : (realH1Subspace Q ρ a b ha hb : Set (ComplexH1 Q ρ a b ha hb)) =
      {u | conjugationH1 Q ρ a b ha hb u = u} := by
    ext u
    exact mem_realH1Subspace Q ρ a b ha hb u
  rw [h]
  exact isClosed_eq (conjugationH1 Q ρ a b ha hb).continuous continuous_id

instance realH1CompleteSpace : CompleteSpace (realH1Subspace Q ρ a b ha hb) :=
  (isClosed_realH1Subspace Q ρ a b ha hb).completeSpace_coe

/-- The inner product is inherited from the SAME old H1 Hermitian graph pairing. -/
instance realH1InnerProductSpace : InnerProductSpace ℝ (realH1Subspace Q ρ a b ha hb) := by
  letI : InnerProductSpace ℝ (ComplexH1 Q ρ a b ha hb) :=
    InnerProductSpace.rclikeToReal ℂ (ComplexH1 Q ρ a b ha hb)
  exact Submodule.innerProductSpace (realH1Subspace Q ρ a b ha hb)

theorem realH1_inner (u v : realH1Subspace Q ρ a b ha hb) :
    inner ℝ u v = (inner ℂ u.1 v.1).re := rfl

/-- The SAME original H1-to-L2 inclusion, restricted to actual real coefficients. -/
def realInclusion : realH1Subspace Q ρ a b ha hb →L[ℝ] realSubspace Q :=
  (((inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ).comp
    (realH1Subspace Q ρ a b ha hb).subtypeL).codRestrict (realSubspace Q) (by
      intro u
      apply (mem_realSubspace Q _).mpr
      exact (inclusion_conjugationH1 Q ρ a b ha hb u.1).symm.trans
        (congrArg (inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
          ((mem_realH1Subspace Q ρ a b ha hb u.1).mp u.2)))

theorem realInclusion_original (u : realH1Subspace Q ρ a b ha hb) :
    (realInclusion Q ρ a b ha hb u).1 =
      inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1 := rfl

theorem realInclusion_injective : Function.Injective (realInclusion Q ρ a b ha hb) := by
  intro u v h
  apply Subtype.ext
  exact inclusion_injective (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb
    (congrArg Subtype.val h)

theorem realInclusion_norm_le (u : realH1Subspace Q ρ a b ha hb) :
    ‖realInclusion Q ρ a b ha hb u‖ ≤ ‖u‖ :=
  inclusion_norm_le (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1

/-- Original smooth real one-forms enter this literal fixed-real H1. -/
def realSmoothH1 : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M) →ₗ[ℝ]
    realH1Subspace Q ρ a b ha hb where
  toFun β := ⟨smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb
    (Q.fromRealForm β), by
      apply (mem_realH1Subspace Q ρ a b ha hb _).mpr
      exact (conjugationH1_smooth Q ρ a b ha hb (Q.fromRealForm β)).trans
        (congrArg (smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
          (Q.realSmoothEquiv β).property)⟩
  map_add' β γ := by
    apply Subtype.ext
    change smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (Q.fromRealForm (β+γ)) = _
    exact (congrArg (smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
      (Q.fromRealForm_add β γ)).trans
      ((smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).map_add _ _)
  map_smul' c β := by
    apply Subtype.ext
    change smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (Q.fromRealForm (c • β)) = _
    exact (congrArg (smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
      (Q.fromRealForm_real_smul c β)).trans
      (((smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ).map_smul c _)

theorem realInclusion_smooth (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    realInclusion Q ρ a b ha hb (realSmoothH1 Q ρ a b ha hb β) = realSmoothEmbedding Q β := rfl

theorem realSmoothH1_injective : Function.Injective (realSmoothH1 Q ρ a b ha hb) := by
  intro β γ h
  exact realSmoothEmbedding_injective Q (congrArg (realInclusion Q ρ a b ha hb) h)

private def averageProjection {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] X) : X →L[ℝ] X :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ X + T)

private theorem averageProjection_fixed {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] X) (u : X) (hu : T u = u) : averageProjection T u = u := by
  change (1/2 : ℝ) • (u+T u) = u
  rw [hu,← two_smul ℝ u,smul_smul]
  norm_num

private def taggedRealPart (s : HermitianSectionL2.SmoothL2
    (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)) :
    HermitianSectionL2.SmoothL2 (F := C4) (V := Q.complexCore.Fiber)
      I (riemannianVolumeMeasure I M g) := Q.fromRealForm (Q.realPartForm s)

omit [I.Boundaryless] in
private theorem taggedRealPart_average (s : HermitianSectionL2.SmoothL2
    (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)) :
    taggedRealPart Q s = (1/2 : ℝ) • (s+smoothConjugate Q s) :=
  fromReal_realPart_eq_average Q s

private theorem projected_subtype_sequence {S X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (e : S → X) (hd : DenseRange e) (P : X → X) (hP : Continuous P)
    {p : X → Prop} (r : S → Subtype p) (hr : ∀ s, P (e s) = (r s).val)
    (u : Subtype p) (hu : P u.val = u.val) :
    ∃ s : ℕ → S, Tendsto (fun n => e (s n)) atTop (𝓝 u.val) ∧
      Tendsto (fun n => r (s n)) atTop (𝓝 u) := by
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (hd u.val)
  choose s hs using hv
  have ht' : Tendsto (fun n => e (s n)) atTop (𝓝 u.val) := (funext hs).symm ▸ ht
  refine ⟨s,ht',tendsto_subtype_rng.mpr ?_⟩
  have hp := (hP.tendsto u.val).comp ht'
  simpa only [Function.comp_def,hr,hu] using hp

private theorem dense_of_sequence {S X : Type*} [TopologicalSpace X]
    (r : S → X) (h : ∀ u, ∃ s : ℕ → S, Tendsto (fun n => r (s n)) atTop (𝓝 u)) : DenseRange r := by
  intro u
  obtain ⟨s,hs⟩ := h u
  exact mem_closure_of_tendsto hs (Eventually.of_forall fun n => Set.mem_range_self _)

/-- Real averaging on the original complex H1 is an actual bounded map. -/
def realProjectionH1 : ComplexH1 Q ρ a b ha hb →L[ℝ] ComplexH1 Q ρ a b ha hb :=
  averageProjection (conjugationH1 Q ρ a b ha hb).toContinuousLinearMap

theorem realProjectionH1_eq_self (u : ComplexH1 Q ρ a b ha hb)
    (hu : conjugationH1 Q ρ a b ha hb u = u) : realProjectionH1 Q ρ a b ha hb u = u :=
  averageProjection_fixed (conjugationH1 Q ρ a b ha hb).toContinuousLinearMap u hu

theorem realProjectionH1_smooth (s : HermitianSectionL2.SmoothL2
    (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)) :
    realProjectionH1 Q ρ a b ha hb (smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s) =
      (realSmoothH1 Q ρ a b ha hb (Q.realPartForm s)).1 := by
  let e := (smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ
  calc
    realProjectionH1 Q ρ a b ha hb (e s) = (1/2 : ℝ) • (e s + e (smoothConjugate Q s)) :=
      congrArg (fun v => (1/2 : ℝ) • (e s+v)) (conjugationH1_smooth Q ρ a b ha hb s)
    _ = e ((1/2 : ℝ) • (s+smoothConjugate Q s)) :=
      ((e.map_smul (1/2) (s+smoothConjugate Q s)).trans
        (congrArg ((1/2 : ℝ) • ·) (e.map_add s (smoothConjugate Q s)))).symm
    _ = e (taggedRealPart Q s) := congrArg e (taggedRealPart_average Q s).symm

/-- A SINGLE original smooth complex H1 sequence supplies real H1 density by
projection; no maximal weak-derivative realization is used. -/
theorem exists_original_projected_H1_sequence (u : realH1Subspace Q ρ a b ha hb) :
    ∃ s : ℕ → HermitianSectionL2.SmoothL2 (F := C4) (V := Q.complexCore.Fiber)
        I (riemannianVolumeMeasure I M g),
      Tendsto (fun n => smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u.1) ∧
      Tendsto (fun n => realSmoothH1 Q ρ a b ha hb (Q.realPartForm (s n))) atTop (𝓝 u) := by
  exact projected_subtype_sequence
    (smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (denseRange_smoothEmbeddingH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (realProjectionH1 Q ρ a b ha hb) (realProjectionH1 Q ρ a b ha hb).continuous
    (fun s => realSmoothH1 Q ρ a b ha hb (Q.realPartForm s))
    (realProjectionH1_smooth Q ρ a b ha hb) u
    (realProjectionH1_eq_self Q ρ a b ha hb u.1 ((mem_realH1Subspace Q ρ a b ha hb u.1).mp u.2))

theorem denseRange_realSmoothH1 : DenseRange (realSmoothH1 Q ρ a b ha hb) := by
  apply dense_of_sequence
  intro u
  have h := exists_original_projected_H1_sequence Q ρ a b ha hb u
  exact h.elim (fun s hs => ⟨fun n => Q.realPartForm (s n),hs.2⟩)

end IndexTheory.Index.MetricCotangentH1Real
