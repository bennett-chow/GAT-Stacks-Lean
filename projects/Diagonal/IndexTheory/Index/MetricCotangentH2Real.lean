import IndexTheory.Index.MetricCotangentH1Real
import IndexTheory.Index.HermitianSectionH2
import Mathlib.Tactic.Linter

/-! Reality on the literal existing metric cotangent H2 graph. -/
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.MetricCotangentH2Real
open MetricComplexCotangent MetricCotangentL2Real MetricCotangentH1Real
open HermitianSectionChartL2 HermitianSectionH2
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
variable [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] in
/-- Actual ordered second chart derivatives commute with real conjugation. -/
theorem chartSecondDerivative_conjugate (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) (y v w : EuStd) :
    fderiv ℝ (fun z => fderiv ℝ (chartCoordinatesLinear I a b χ (Q.conjugateSection s)) z v) y w =
      modelConjugation (fderiv ℝ (fun z => fderiv ℝ (chartCoordinatesLinear I a b χ s) z v) y w) := by
  have he : (fun z => fderiv ℝ (chartCoordinatesLinear I a b χ (Q.conjugateSection s)) z v) =
      fun z => modelConjugation (fderiv ℝ (chartCoordinatesLinear I a b χ s) z v) :=
    funext (fun z => chartDerivative_conjugate Q a b hχ ha hb s z v)
  rw [he]
  have h := modelConjugation.toContinuousLinearMap.hasFDerivAt.comp y
    ((derivativeCoordinates_contDiff I a b hχ ha hb s v).differentiable (by simp)).differentiableAt.hasFDerivAt
  exact congrArg (fun T : EuStd →L[ℝ] C4 => T w) h.fderiv

omit [T2Space M] in
/-- The actual ordered second Euclidean L2 coordinate keeps its original norm. -/
theorem secondDerivativeL2_conjugate_norm (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) (v w : EuStd) :
    ‖secondDerivativeL2Linear I a b hχ ha hb v w (Q.conjugateSection s)‖ =
      ‖secondDerivativeL2Linear I a b hχ ha hb v w s‖ := by
  change ‖(secondDerivativeCoordinates_memLp I a b hχ ha hb (Q.conjugateSection s) v w).toLp _‖ =
    ‖(secondDerivativeCoordinates_memLp I a b hχ ha hb s v w).toLp _‖
  rw [Lp.norm_toLp,Lp.norm_toLp]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae
    (secondDerivativeCoordinates_memLp I a b hχ ha hb (Q.conjugateSection s) v w).aestronglyMeasurable
    (secondDerivativeCoordinates_memLp I a b hχ ha hb s v w).aestronglyMeasurable
  exact Eventually.of_forall (fun y => by
    rw [chartSecondDerivative_conjugate Q a b hχ ha hb s y v w,modelConjugation.norm_map])

variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)

/-- This is literally the existing HermitianSectionH2 carrier on this actual core. -/
abbrev ComplexH2 := HermitianSectionH2.H2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb

private local instance complexH2RealNormedSpace : NormedSpace ℝ (ComplexH2 Q ρ a b ha hb) :=
  NormedSpace.restrictScalars ℝ ℂ (ComplexH2 Q ρ a b ha hb)

private local instance complexH2RealBoundedSMul : IsBoundedSMul ℝ (ComplexH2 Q ρ a b ha hb) :=
  IsBoundedSMul.of_norm_smul_le (fun c u => by
    change ‖(c : ℂ) • u‖ ≤ ‖c‖ * ‖u‖
    simpa only [Complex.norm_real] using norm_smul_le (c : ℂ) u)

private theorem eq_of_sq_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^2 = y^2) : x = y := by
  nlinarith only [hx,hy,h]

/-- The same H2 graph norm, with its old H1 component and every ordered
second defining coordinate, is preserved by actual conjugation. -/
theorem smoothH2_conjugate_norm (s : HermitianSectionL2.SmoothL2
    (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)) :
    ‖smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (smoothConjugate Q s)‖ =
      ‖smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s‖ := by
  have hfirst := smoothH1_conjugate_norm Q ρ a b ha hb s
  have hsecond :
      (∑ j, ‖(graphMap (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (smoothConjugate Q s)).snd j‖^2) =
      ∑ j, ‖(graphMap (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s).snd j‖^2 := by
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun t : ℝ => t^2)
      (secondDerivativeL2_conjugate_norm Q (a j.1) (b j.1) (ρ j.1).contMDiff
        (ha j.1) (hb j.1) s (EuclideanSpace.single j.2.1 1) (EuclideanSpace.single j.2.2 1))
  have h := (smoothEmbeddingH2_norm_sq (F := C4) (V := Q.complexCore.Fiber)
    I g ρ a b ha hb (smoothConjugate Q s)).trans
    ((congrArg₂ (fun x y : ℝ => x^2+y) hfirst hsecond).trans
      (smoothEmbeddingH2_norm_sq (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s).symm)
  exact eq_of_sq_eq (norm_nonneg _) (norm_nonneg _) h

/-- Reality is extended into the SAME complex H2 using its original smooth density. -/
def conjugationH2 : ComplexH2 Q ρ a b ha hb →ₗᵢ[ℝ] ComplexH2 Q ρ a b ha hb := by
  let e : HermitianSectionL2.SmoothL2 (F := C4) (V := Q.complexCore.Fiber)
      I (riemannianVolumeMeasure I M g) →ₗ[ℝ] ComplexH2 Q ρ a b ha hb :=
    (smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ
  let f := e.comp (smoothConjugation Q).toLinearMap
  have hd : DenseRange e :=
    denseRange_smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb
  have hn : ∀ s, ‖f s‖ = ‖e s‖ := smoothH2_conjugate_norm Q ρ a b ha hb
  exact f.extendOfIsometry (e := e) hd hn

theorem conjugationH2_smooth (s : HermitianSectionL2.SmoothL2
    (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)) :
    conjugationH2 Q ρ a b ha hb (smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s) =
      smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (smoothConjugate Q s) :=
  by
    unfold conjugationH2
    exact LinearMap.extendOfIsometry_eq
      (((smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ).comp
        (smoothConjugation Q).toLinearMap)
      (denseRange_smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
      (e := (smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ)
      (smoothH2_conjugate_norm Q ρ a b ha hb) s

/-- The actual lower inclusion commutes with the already constructed L2 conjugation. -/
theorem inclusion_conjugationH2 (u : ComplexH2 Q ρ a b ha hb) :
    inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (conjugationH2 Q ρ a b ha hb u) =
      conjugation Q (inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u) := by
  apply isClosed_property (denseRange_smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (isClosed_eq ((inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).continuous.comp
      (conjugationH2 Q ρ a b ha hb).continuous)
      ((conjugation Q).continuous.comp (inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).continuous))
  intro s
  dsimp only [Function.comp_apply]
  exact (congrArg (inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) (conjugationH2_smooth Q ρ a b ha hb s)).trans
    (conjugation_smooth Q s).symm

theorem conjugationH2_involutive : Function.Involutive (conjugationH2 Q ρ a b ha hb) := by
  intro u
  apply (inclusion_injective (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
  exact (inclusion_conjugationH2 Q ρ a b ha hb _).trans
    ((congrArg (conjugation Q) (inclusion_conjugationH2 Q ρ a b ha hb u)).trans
      (conjugation_involutive Q (inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u)))


/-- Real H2 coefficients form a closed subspace of the ORIGINAL complex H2. -/
def realH2Subspace : Submodule ℝ (ComplexH2 Q ρ a b ha hb) :=
  LinearMap.ker ((conjugationH2 Q ρ a b ha hb).toLinearMap - LinearMap.id)

theorem mem_realH2Subspace (u : ComplexH2 Q ρ a b ha hb) :
    u ∈ realH2Subspace Q ρ a b ha hb ↔ conjugationH2 Q ρ a b ha hb u = u := by
  change conjugationH2 Q ρ a b ha hb u - u = 0 ↔ _
  exact sub_eq_zero

theorem isClosed_realH2Subspace : IsClosed (realH2Subspace Q ρ a b ha hb : Set (ComplexH2 Q ρ a b ha hb)) := by
  have h : (realH2Subspace Q ρ a b ha hb : Set (ComplexH2 Q ρ a b ha hb)) =
      {u | conjugationH2 Q ρ a b ha hb u = u} := by
    ext u
    exact mem_realH2Subspace Q ρ a b ha hb u
  rw [h]
  exact isClosed_eq (conjugationH2 Q ρ a b ha hb).continuous continuous_id

instance realH2CompleteSpace : CompleteSpace (realH2Subspace Q ρ a b ha hb) :=
  (isClosed_realH2Subspace Q ρ a b ha hb).completeSpace_coe

/-- The inner product is inherited from the SAME old H2 Hermitian graph pairing. -/
instance realH2InnerProductSpace : InnerProductSpace ℝ (realH2Subspace Q ρ a b ha hb) := by
  letI : InnerProductSpace ℝ (ComplexH2 Q ρ a b ha hb) :=
    InnerProductSpace.rclikeToReal ℂ (ComplexH2 Q ρ a b ha hb)
  exact Submodule.innerProductSpace (realH2Subspace Q ρ a b ha hb)

theorem realH2_inner (u v : realH2Subspace Q ρ a b ha hb) :
    inner ℝ u v = (inner ℂ u.1 v.1).re := rfl

/-- The SAME original H2-to-L2 inclusion, restricted to actual real coefficients. -/
def realInclusion : realH2Subspace Q ρ a b ha hb →L[ℝ] realSubspace Q :=
  (((inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ).comp
    (realH2Subspace Q ρ a b ha hb).subtypeL).codRestrict (realSubspace Q) (by
      intro u
      apply (mem_realSubspace Q _).mpr
      exact (inclusion_conjugationH2 Q ρ a b ha hb u.1).symm.trans
        (congrArg (inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
          ((mem_realH2Subspace Q ρ a b ha hb u.1).mp u.2)))

theorem realInclusion_original (u : realH2Subspace Q ρ a b ha hb) :
    (realInclusion Q ρ a b ha hb u).1 =
      inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1 := rfl

theorem realInclusion_injective : Function.Injective (realInclusion Q ρ a b ha hb) := by
  intro u v h
  apply Subtype.ext
  exact inclusion_injective (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb
    (congrArg Subtype.val h)

theorem realInclusion_norm_le (u : realH2Subspace Q ρ a b ha hb) :
    ‖realInclusion Q ρ a b ha hb u‖ ≤ ‖u‖ :=
  inclusion_norm_le (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1

/-- Original smooth real one-forms enter this literal fixed-real H2. -/
def realSmoothH2 : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M) →ₗ[ℝ]
    realH2Subspace Q ρ a b ha hb where
  toFun β := ⟨smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb
    (Q.fromRealForm β), by
      apply (mem_realH2Subspace Q ρ a b ha hb _).mpr
      exact (conjugationH2_smooth Q ρ a b ha hb (Q.fromRealForm β)).trans
        (congrArg (smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
          (Q.realSmoothEquiv β).property)⟩
  map_add' β γ := by
    apply Subtype.ext
    change smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (Q.fromRealForm (β+γ)) = _
    exact (congrArg (smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
      (Q.fromRealForm_add β γ)).trans
      ((smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).map_add _ _)
  map_smul' c β := by
    apply Subtype.ext
    change smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (Q.fromRealForm (c • β)) = _
    exact (congrArg (smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
      (Q.fromRealForm_real_smul c β)).trans
      (((smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ).map_smul c _)

theorem realInclusion_smooth (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    realInclusion Q ρ a b ha hb (realSmoothH2 Q ρ a b ha hb β) = realSmoothEmbedding Q β := rfl

theorem realSmoothH2_injective : Function.Injective (realSmoothH2 Q ρ a b ha hb) := by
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

/-- Real averaging on the original complex H2 is an actual bounded map. -/
def realProjectionH2 : ComplexH2 Q ρ a b ha hb →L[ℝ] ComplexH2 Q ρ a b ha hb :=
  averageProjection (conjugationH2 Q ρ a b ha hb).toContinuousLinearMap

theorem realProjectionH2_eq_self (u : ComplexH2 Q ρ a b ha hb)
    (hu : conjugationH2 Q ρ a b ha hb u = u) : realProjectionH2 Q ρ a b ha hb u = u :=
  averageProjection_fixed (conjugationH2 Q ρ a b ha hb).toContinuousLinearMap u hu

theorem realProjectionH2_smooth (s : HermitianSectionL2.SmoothL2
    (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)) :
    realProjectionH2 Q ρ a b ha hb (smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s) =
      (realSmoothH2 Q ρ a b ha hb (Q.realPartForm s)).1 := by
  let e := (smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ
  calc
    realProjectionH2 Q ρ a b ha hb (e s) = (1/2 : ℝ) • (e s + e (smoothConjugate Q s)) :=
      congrArg (fun v => (1/2 : ℝ) • (e s+v)) (conjugationH2_smooth Q ρ a b ha hb s)
    _ = e ((1/2 : ℝ) • (s+smoothConjugate Q s)) :=
      ((e.map_smul (1/2) (s+smoothConjugate Q s)).trans
        (congrArg ((1/2 : ℝ) • ·) (e.map_add s (smoothConjugate Q s)))).symm
    _ = e (taggedRealPart Q s) := congrArg e (taggedRealPart_average Q s).symm

/-- A SINGLE original smooth complex H2 sequence supplies real H2 density by
projection; no maximal weak-derivative realization is used. -/
theorem exists_original_projected_H2_sequence (u : realH2Subspace Q ρ a b ha hb) :
    ∃ s : ℕ → HermitianSectionL2.SmoothL2 (F := C4) (V := Q.complexCore.Fiber)
        I (riemannianVolumeMeasure I M g),
      Tendsto (fun n => smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u.1) ∧
      Tendsto (fun n => realSmoothH2 Q ρ a b ha hb (Q.realPartForm (s n))) atTop (𝓝 u) := by
  exact projected_subtype_sequence
    (smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (denseRange_smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (realProjectionH2 Q ρ a b ha hb) (realProjectionH2 Q ρ a b ha hb).continuous
    (fun s => realSmoothH2 Q ρ a b ha hb (Q.realPartForm s))
    (realProjectionH2_smooth Q ρ a b ha hb) u
    (realProjectionH2_eq_self Q ρ a b ha hb u.1 ((mem_realH2Subspace Q ρ a b ha hb u.1).mp u.2))

theorem denseRange_realSmoothH2 : DenseRange (realSmoothH2 Q ρ a b ha hb) := by
  apply dense_of_sequence
  intro u
  have h := exists_original_projected_H2_sequence Q ρ a b ha hb u
  exact h.elim (fun s hs => ⟨fun n => Q.realPartForm (s n),hs.2⟩)


/-- The actual old-H1 projection commutes with its already constructed reality map. -/
theorem toH1_conjugationH2 (u : ComplexH2 Q ρ a b ha hb) :
    toH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (conjugationH2 Q ρ a b ha hb u) =
      conjugationH1 Q ρ a b ha hb (toH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u) := by
  apply isClosed_property (denseRange_smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (isClosed_eq ((toH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).continuous.comp
      (conjugationH2 Q ρ a b ha hb).continuous)
      ((conjugationH1 Q ρ a b ha hb).continuous.comp (toH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).continuous))
  intro s
  dsimp only [Function.comp_apply]
  exact (congrArg (toH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (conjugationH2_smooth Q ρ a b ha hb s)).trans
    (conjugationH1_smooth Q ρ a b ha hb s).symm

/-- Literal H2-to-H1 projection restricted to the two actual fixed-real spaces. -/
def realToH1 : realH2Subspace Q ρ a b ha hb →L[ℝ] realH1Subspace Q ρ a b ha hb :=
  (((toH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ).comp
    (realH2Subspace Q ρ a b ha hb).subtypeL).codRestrict (realH1Subspace Q ρ a b ha hb) (by
      intro u
      apply (mem_realH1Subspace Q ρ a b ha hb _).mpr
      exact (toH1_conjugationH2 Q ρ a b ha hb u.1).symm.trans
        (congrArg (toH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
          ((mem_realH2Subspace Q ρ a b ha hb u.1).mp u.2)))

theorem realToH1_original (u : realH2Subspace Q ρ a b ha hb) :
    (realToH1 Q ρ a b ha hb u).1 =
      toH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1 := rfl

theorem realToH1_smooth (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    realToH1 Q ρ a b ha hb (realSmoothH2 Q ρ a b ha hb β) = realSmoothH1 Q ρ a b ha hb β := rfl

theorem realToH1_norm_le (u : realH2Subspace Q ρ a b ha hb) :
    ‖realToH1 Q ρ a b ha hb u‖ ≤ ‖u‖ :=
  toH1_norm_le (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1

theorem realToH1_injective : Function.Injective (realToH1 Q ρ a b ha hb) := by
  intro u v h
  apply Subtype.ext
  exact toH1_injective (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb
    (congrArg Subtype.val h)

theorem realInclusion_eq_realH1 (u : realH2Subspace Q ρ a b ha hb) :
    realInclusion Q ρ a b ha hb u = MetricCotangentH1Real.realInclusion Q ρ a b ha hb
      (realToH1 Q ρ a b ha hb u) := rfl


/-- Conjugation on literal H2 commutes with every actual completed ordered second coordinate. -/
theorem secondJetCoordinate_conjugationH2 (u : ComplexH2 Q ρ a b ha hb)
    (j : J) (i k : Fin (Module.finrank ℝ R4)) :
    secondJetCoordinate (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb j i k (conjugationH2 Q ρ a b ha hb u) =
      modelConjugation.toContinuousLinearMap.compLp
        (secondJetCoordinate (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb j i k u) := by
  let d := (secondJetCoordinate (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb j i k).restrictScalars ℝ
  let T := modelConjugation.toContinuousLinearMap.compLpL 2 (volume : Measure EuStd)
  change d (conjugationH2 Q ρ a b ha hb u) = T (d u)
  apply isClosed_property (denseRange_smoothEmbeddingH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (isClosed_eq (d.continuous.comp (conjugationH2 Q ρ a b ha hb).continuous)
      (T.continuous.comp d.continuous))
  intro s
  exact (congrArg d (conjugationH2_smooth Q ρ a b ha hb s)).trans (by
    change secondDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (Q.conjugateSection s) = _
    apply Lp.ext
    filter_upwards [
      (secondDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (Q.conjugateSection s) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)).coeFn_toLp,
      (secondDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        s (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)).coeFn_toLp,
      modelConjugation.toContinuousLinearMap.coeFn_compLp
        (secondDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
          (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) s)] with y hc hs ht
    exact hc.trans ((chartSecondDerivative_conjugate Q (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) s y (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)).trans
      ((congrArg modelConjugation hs).symm.trans ht.symm)))


/-- Completed second coordinates of real H2 coefficients are actually real almost everywhere. -/
theorem secondJetCoordinate_real (u : realH2Subspace Q ρ a b ha hb)
    (j : J) (i k : Fin (Module.finrank ℝ R4)) :
    ∀ᵐ y ∂(volume : Measure EuStd), modelConjugation
      (secondJetCoordinate (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb j i k u.1 y) =
        secondJetCoordinate (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb j i k u.1 y := by
  let d := secondJetCoordinate (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb j i k
  have h : d u.1 = modelConjugation.toContinuousLinearMap.compLp (d u.1) :=
    (congrArg d ((mem_realH2Subspace Q ρ a b ha hb u.1).mp u.2)).symm.trans
      (secondJetCoordinate_conjugationH2 Q ρ a b ha hb u.1 j i k)
  filter_upwards [modelConjugation.toContinuousLinearMap.coeFn_compLp (d u.1)] with y hy
  exact hy.symm.trans (congrArg (fun f : Lp C4 2 (volume : Measure EuStd) => f y) h.symm)

end IndexTheory.Index.MetricCotangentH2Real

#lint- only unusedArguments simpNF synTaut
