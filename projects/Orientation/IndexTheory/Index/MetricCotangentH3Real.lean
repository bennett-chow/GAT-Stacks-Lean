import IndexTheory.Index.MetricCotangentH2Real
import IndexTheory.Index.HermitianSectionH3
import Mathlib.Tactic.Linter

/-! Reality on the literal existing metric cotangent H3 graph. -/
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.MetricCotangentH3Real
open MetricComplexCotangent MetricCotangentL2Real MetricCotangentH1Real MetricCotangentH2Real
open HermitianSectionChartL2 HermitianSectionH3
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
variable [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] in
/-- Actual ordered third chart derivatives commute with real conjugation. -/
theorem chartThirdDerivative_conjugate (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) (y v w t : EuStd) :
    fderiv ℝ (fun z => fderiv ℝ (fun x => fderiv ℝ
      (chartCoordinatesLinear I a b χ (Q.conjugateSection s)) x v) z w) y t =
      modelConjugation (fderiv ℝ (fun z => fderiv ℝ (fun x => fderiv ℝ
        (chartCoordinatesLinear I a b χ s) x v) z w) y t) := by
  have he : (fun z => fderiv ℝ (fun x => fderiv ℝ
      (chartCoordinatesLinear I a b χ (Q.conjugateSection s)) x v) z w) =
      fun z => modelConjugation (fderiv ℝ (fun x => fderiv ℝ
        (chartCoordinatesLinear I a b χ s) x v) z w) :=
    funext (fun z => chartSecondDerivative_conjugate Q a b hχ ha hb s z v w)
  rw [he]
  have h := modelConjugation.toContinuousLinearMap.hasFDerivAt.comp y
    ((secondDerivativeCoordinates_contDiff I a b hχ ha hb s v w).differentiable (by simp)).differentiableAt.hasFDerivAt
  exact congrArg (fun T : EuStd →L[ℝ] C4 => T t) h.fderiv

omit [T2Space M] in
/-- The actual ordered third Euclidean L2 coordinate keeps its original norm. -/
theorem thirdDerivativeL2_conjugate_norm (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) (v w t : EuStd) :
    ‖thirdDerivativeL2Linear I a b hχ ha hb v w t (Q.conjugateSection s)‖ =
      ‖thirdDerivativeL2Linear I a b hχ ha hb v w t s‖ := by
  change ‖(thirdDerivativeCoordinates_memLp I a b hχ ha hb (Q.conjugateSection s) v w t).toLp _‖ =
    ‖(thirdDerivativeCoordinates_memLp I a b hχ ha hb s v w t).toLp _‖
  rw [Lp.norm_toLp,Lp.norm_toLp]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae
    (thirdDerivativeCoordinates_memLp I a b hχ ha hb (Q.conjugateSection s) v w t).aestronglyMeasurable
    (thirdDerivativeCoordinates_memLp I a b hχ ha hb s v w t).aestronglyMeasurable
  exact Eventually.of_forall (fun y => by
    rw [chartThirdDerivative_conjugate Q a b hχ ha hb s y v w t,modelConjugation.norm_map])

variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)

/-- This is literally the existing HermitianSectionH3 carrier on this actual core. -/
abbrev ComplexH3 := HermitianSectionH3.H3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb

set_option synthInstance.maxHeartbeats 1000000 in
private local instance complexH3T2Space : T2Space (ComplexH3 Q ρ a b ha hb) :=
  inferInstanceAs (T2Space (HermitianSectionH3.H3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb))

set_option synthInstance.maxHeartbeats 1000000 in
private local instance complexH3RealModule : Module ℝ (ComplexH3 Q ρ a b ha hb) :=
  inferInstanceAs (Module ℝ (HermitianSectionH3.H3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb))

private local instance complexH3RealNormedSpace : NormedSpace ℝ (ComplexH3 Q ρ a b ha hb) :=
  NormedSpace.restrictScalars ℝ ℂ (ComplexH3 Q ρ a b ha hb)

private local instance complexH3RealBoundedSMul : IsBoundedSMul ℝ (ComplexH3 Q ρ a b ha hb) :=
  IsBoundedSMul.of_norm_smul_le (fun c u => by
    change ‖(c : ℂ) • u‖ ≤ ‖c‖ * ‖u‖
    simpa only [Complex.norm_real] using norm_smul_le (c : ℂ) u)

private theorem eq_of_sq_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^2 = y^2) : x = y := by
  nlinarith only [hx,hy,h]

/-- The same H3 graph norm, with its old H2 component and every ordered
third defining coordinate, is preserved by actual conjugation. -/
theorem smoothH3_conjugate_norm (s : HermitianSectionL2.SmoothL2
    (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)) :
    ‖smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (smoothConjugate Q s)‖ =
      ‖smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s‖ := by
  have hfirst := smoothH2_conjugate_norm Q ρ a b ha hb s
  have hsecond :
      (∑ j, ‖(graphMap (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (smoothConjugate Q s)).snd j‖^2) =
      ∑ j, ‖(graphMap (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s).snd j‖^2 := by
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun t : ℝ => t^2)
      (thirdDerivativeL2_conjugate_norm Q (a j.1) (b j.1) (ρ j.1).contMDiff
        (ha j.1) (hb j.1) s (EuclideanSpace.single j.2.1 1) (EuclideanSpace.single j.2.2.1 1) (EuclideanSpace.single j.2.2.2 1))
  have h := (smoothEmbeddingH3_norm_sq (F := C4) (V := Q.complexCore.Fiber)
    I g ρ a b ha hb (smoothConjugate Q s)).trans
    ((congrArg₂ (fun x y : ℝ => x^2+y) hfirst hsecond).trans
      (smoothEmbeddingH3_norm_sq (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s).symm)
  exact eq_of_sq_eq (norm_nonneg _) (norm_nonneg _) h

/-- Reality is extended into the SAME complex H3 using its original smooth density. -/
def conjugationH3 : ComplexH3 Q ρ a b ha hb →ₗᵢ[ℝ] ComplexH3 Q ρ a b ha hb := by
  let e : HermitianSectionL2.SmoothL2 (F := C4) (V := Q.complexCore.Fiber)
      I (riemannianVolumeMeasure I M g) →ₗ[ℝ] ComplexH3 Q ρ a b ha hb :=
    (smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ
  let f := e.comp (smoothConjugation Q).toLinearMap
  have hd : DenseRange e :=
    denseRange_smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb
  have hn : ∀ s, ‖f s‖ = ‖e s‖ := smoothH3_conjugate_norm Q ρ a b ha hb
  exact f.extendOfIsometry (e := e) hd hn

theorem conjugationH3_smooth (s : HermitianSectionL2.SmoothL2
    (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)) :
    conjugationH3 Q ρ a b ha hb (smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s) =
      smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (smoothConjugate Q s) :=
  by
    unfold conjugationH3
    exact LinearMap.extendOfIsometry_eq
      (((smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ).comp
        (smoothConjugation Q).toLinearMap)
      (denseRange_smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
      (e := (smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ)
      (smoothH3_conjugate_norm Q ρ a b ha hb) s

/-- The actual lower inclusion commutes with the already constructed L2 conjugation. -/
theorem inclusion_conjugationH3 (u : ComplexH3 Q ρ a b ha hb) :
    inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (conjugationH3 Q ρ a b ha hb u) =
      conjugation Q (inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u) := by
  apply isClosed_property (denseRange_smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (isClosed_eq ((inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).continuous.comp
      (conjugationH3 Q ρ a b ha hb).continuous)
      ((conjugation Q).continuous.comp (inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).continuous))
  intro s
  dsimp only [Function.comp_apply]
  exact (congrArg (inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) (conjugationH3_smooth Q ρ a b ha hb s)).trans
    (conjugation_smooth Q s).symm

theorem conjugationH3_involutive : Function.Involutive (conjugationH3 Q ρ a b ha hb) := by
  intro u
  apply (inclusion_injective (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
  exact (inclusion_conjugationH3 Q ρ a b ha hb _).trans
    ((congrArg (conjugation Q) (inclusion_conjugationH3 Q ρ a b ha hb u)).trans
      (conjugation_involutive Q (inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u)))


/-- Real H3 coefficients form a closed subspace of the ORIGINAL complex H3. -/
def realH3Subspace : Submodule ℝ (ComplexH3 Q ρ a b ha hb) :=
  LinearMap.ker ((conjugationH3 Q ρ a b ha hb).toLinearMap - LinearMap.id)

theorem mem_realH3Subspace (u : ComplexH3 Q ρ a b ha hb) :
    u ∈ realH3Subspace Q ρ a b ha hb ↔ conjugationH3 Q ρ a b ha hb u = u := by
  change conjugationH3 Q ρ a b ha hb u - u = 0 ↔ _
  exact sub_eq_zero

theorem isClosed_realH3Subspace : IsClosed (realH3Subspace Q ρ a b ha hb : Set (ComplexH3 Q ρ a b ha hb)) := by
  have h : (realH3Subspace Q ρ a b ha hb : Set (ComplexH3 Q ρ a b ha hb)) =
      {u | conjugationH3 Q ρ a b ha hb u = u} := by
    ext u
    exact mem_realH3Subspace Q ρ a b ha hb u
  exact (congrArg IsClosed h).mpr
    (isClosed_eq (conjugationH3 Q ρ a b ha hb).continuous continuous_id)

instance realH3CompleteSpace : CompleteSpace (realH3Subspace Q ρ a b ha hb) :=
  (isClosed_realH3Subspace Q ρ a b ha hb).completeSpace_coe

/-- The inner product is inherited from the SAME old H3 Hermitian graph pairing. -/
instance realH3InnerProductSpace : InnerProductSpace ℝ (realH3Subspace Q ρ a b ha hb) := by
  letI : InnerProductSpace ℝ (ComplexH3 Q ρ a b ha hb) :=
    InnerProductSpace.rclikeToReal ℂ (ComplexH3 Q ρ a b ha hb)
  exact Submodule.innerProductSpace (realH3Subspace Q ρ a b ha hb)

theorem realH3_inner (u v : realH3Subspace Q ρ a b ha hb) :
    inner ℝ u v = (inner ℂ u.1 v.1).re := rfl

/-- The SAME original H3-to-L2 inclusion, restricted to actual real coefficients. -/
def realInclusion : realH3Subspace Q ρ a b ha hb →L[ℝ] realSubspace Q :=
  (((inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ).comp
    (realH3Subspace Q ρ a b ha hb).subtypeL).codRestrict (realSubspace Q) (by
      intro u
      apply (mem_realSubspace Q _).mpr
      exact (inclusion_conjugationH3 Q ρ a b ha hb u.1).symm.trans
        (congrArg (inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
          ((mem_realH3Subspace Q ρ a b ha hb u.1).mp u.2)))

theorem realInclusion_original (u : realH3Subspace Q ρ a b ha hb) :
    (realInclusion Q ρ a b ha hb u).1 =
      inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1 := rfl

theorem realInclusion_injective : Function.Injective (realInclusion Q ρ a b ha hb) := by
  intro u v h
  apply Subtype.ext
  exact inclusion_injective (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb
    (congrArg Subtype.val h)

theorem realInclusion_norm_le (u : realH3Subspace Q ρ a b ha hb) :
    ‖realInclusion Q ρ a b ha hb u‖ ≤ ‖u‖ :=
  inclusion_norm_le (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1

/-- Original smooth real one-forms enter this literal fixed-real H3. -/
def realSmoothH3 : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M) →ₗ[ℝ]
    realH3Subspace Q ρ a b ha hb where
  toFun β := ⟨smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb
    (Q.fromRealForm β), by
      apply (mem_realH3Subspace Q ρ a b ha hb _).mpr
      exact (conjugationH3_smooth Q ρ a b ha hb (Q.fromRealForm β)).trans
        (congrArg (smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
          (Q.realSmoothEquiv β).property)⟩
  map_add' β γ := by
    apply Subtype.ext
    change smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (Q.fromRealForm (β+γ)) = _
    exact (congrArg (smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
      (Q.fromRealForm_add β γ)).trans
      ((smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).map_add _ _)
  map_smul' c β := by
    apply Subtype.ext
    change smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (Q.fromRealForm (c • β)) = _
    exact (congrArg (smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
      (Q.fromRealForm_real_smul c β)).trans
      (((smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ).map_smul c _)

theorem realInclusion_smooth (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    realInclusion Q ρ a b ha hb (realSmoothH3 Q ρ a b ha hb β) = realSmoothEmbedding Q β := rfl

theorem realSmoothH3_injective : Function.Injective (realSmoothH3 Q ρ a b ha hb) := by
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

/-- Real averaging on the original complex H3 is an actual bounded map. -/
def realProjectionH3 : ComplexH3 Q ρ a b ha hb →L[ℝ] ComplexH3 Q ρ a b ha hb :=
  averageProjection (conjugationH3 Q ρ a b ha hb).toContinuousLinearMap

theorem realProjectionH3_eq_self (u : ComplexH3 Q ρ a b ha hb)
    (hu : conjugationH3 Q ρ a b ha hb u = u) : realProjectionH3 Q ρ a b ha hb u = u :=
  averageProjection_fixed (conjugationH3 Q ρ a b ha hb).toContinuousLinearMap u hu

theorem realProjectionH3_smooth (s : HermitianSectionL2.SmoothL2
    (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)) :
    realProjectionH3 Q ρ a b ha hb (smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s) =
      (realSmoothH3 Q ρ a b ha hb (Q.realPartForm s)).1 := by
  let e := (smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ
  calc
    realProjectionH3 Q ρ a b ha hb (e s) = (1/2 : ℝ) • (e s + e (smoothConjugate Q s)) :=
      congrArg (fun v => (1/2 : ℝ) • (e s+v)) (conjugationH3_smooth Q ρ a b ha hb s)
    _ = e ((1/2 : ℝ) • (s+smoothConjugate Q s)) :=
      ((e.map_smul (1/2) (s+smoothConjugate Q s)).trans
        (congrArg ((1/2 : ℝ) • ·) (e.map_add s (smoothConjugate Q s)))).symm
    _ = e (taggedRealPart Q s) := congrArg e (taggedRealPart_average Q s).symm

/-- A SINGLE original smooth complex H3 sequence supplies real H3 density by
projection; no maximal weak-derivative realization is used. -/
theorem exists_original_projected_H3_sequence (u : realH3Subspace Q ρ a b ha hb) :
    ∃ s : ℕ → HermitianSectionL2.SmoothL2 (F := C4) (V := Q.complexCore.Fiber)
        I (riemannianVolumeMeasure I M g),
      Tendsto (fun n => smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u.1) ∧
      Tendsto (fun n => realSmoothH3 Q ρ a b ha hb (Q.realPartForm (s n))) atTop (𝓝 u) := by
  exact projected_subtype_sequence
    (smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (denseRange_smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (realProjectionH3 Q ρ a b ha hb) (realProjectionH3 Q ρ a b ha hb).continuous
    (fun s => realSmoothH3 Q ρ a b ha hb (Q.realPartForm s))
    (realProjectionH3_smooth Q ρ a b ha hb) u
    (realProjectionH3_eq_self Q ρ a b ha hb u.1 ((mem_realH3Subspace Q ρ a b ha hb u.1).mp u.2))

theorem denseRange_realSmoothH3 : DenseRange (realSmoothH3 Q ρ a b ha hb) := by
  apply dense_of_sequence
  intro u
  have h := exists_original_projected_H3_sequence Q ρ a b ha hb u
  exact h.elim (fun s hs => ⟨fun n => Q.realPartForm (s n),hs.2⟩)


/-- The actual old-H2 projection commutes with its already constructed reality map. -/
theorem toH2_conjugationH3 (u : ComplexH3 Q ρ a b ha hb) :
    toH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (conjugationH3 Q ρ a b ha hb u) =
      conjugationH2 Q ρ a b ha hb (toH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u) := by
  apply isClosed_property (denseRange_smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (isClosed_eq ((toH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).continuous.comp
      (conjugationH3 Q ρ a b ha hb).continuous)
      ((conjugationH2 Q ρ a b ha hb).continuous.comp (toH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).continuous))
  intro s
  dsimp only [Function.comp_apply]
  exact (congrArg (toH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (conjugationH3_smooth Q ρ a b ha hb s)).trans
    (conjugationH2_smooth Q ρ a b ha hb s).symm

/-- Literal H3-to-H2 projection restricted to the two actual fixed-real spaces. -/
def realToH2 : realH3Subspace Q ρ a b ha hb →L[ℝ] realH2Subspace Q ρ a b ha hb :=
  (((toH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ).comp
    (realH3Subspace Q ρ a b ha hb).subtypeL).codRestrict (realH2Subspace Q ρ a b ha hb) (by
      intro u
      apply (mem_realH2Subspace Q ρ a b ha hb _).mpr
      exact (toH2_conjugationH3 Q ρ a b ha hb u.1).symm.trans
        (congrArg (toH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
          ((mem_realH3Subspace Q ρ a b ha hb u.1).mp u.2)))

theorem realToH2_original (u : realH3Subspace Q ρ a b ha hb) :
    (realToH2 Q ρ a b ha hb u).1 =
      toH2 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1 := rfl

theorem realToH2_smooth (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    realToH2 Q ρ a b ha hb (realSmoothH3 Q ρ a b ha hb β) = realSmoothH2 Q ρ a b ha hb β := rfl

theorem realToH2_norm_le (u : realH3Subspace Q ρ a b ha hb) :
    ‖realToH2 Q ρ a b ha hb u‖ ≤ ‖u‖ :=
  toH2_norm_le (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1

theorem realToH2_injective : Function.Injective (realToH2 Q ρ a b ha hb) := by
  intro u v h
  apply Subtype.ext
  exact toH2_injective (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb
    (congrArg Subtype.val h)

theorem realInclusion_eq_realH2 (u : realH3Subspace Q ρ a b ha hb) :
    realInclusion Q ρ a b ha hb u = MetricCotangentH2Real.realInclusion Q ρ a b ha hb
      (realToH2 Q ρ a b ha hb u) := rfl


/-- Conjugation on literal H3 commutes with every actual completed ordered third coordinate. -/
theorem thirdJetCoordinate_conjugationH3 (u : ComplexH3 Q ρ a b ha hb)
    (j : J) (i k l : Fin (Module.finrank ℝ R4)) :
    thirdJetCoordinate (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb j i k l (conjugationH3 Q ρ a b ha hb u) =
      modelConjugation.toContinuousLinearMap.compLp
        (thirdJetCoordinate (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb j i k l u) := by
  let d := (thirdJetCoordinate (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb j i k l).restrictScalars ℝ
  let T := modelConjugation.toContinuousLinearMap.compLpL 2 (volume : Measure EuStd)
  change d (conjugationH3 Q ρ a b ha hb u) = T (d u)
  apply isClosed_property (denseRange_smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (isClosed_eq (d.continuous.comp (conjugationH3 Q ρ a b ha hb).continuous)
      (T.continuous.comp d.continuous))
  intro s
  exact (congrArg d (conjugationH3_smooth Q ρ a b ha hb s)).trans (by
    change thirdDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (Q.conjugateSection s) = _
    apply Lp.ext
    filter_upwards [
      (thirdDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (Q.conjugateSection s) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)).coeFn_toLp,
      (thirdDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        s (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)).coeFn_toLp,
      modelConjugation.toContinuousLinearMap.coeFn_compLp
        (thirdDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
          (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) s)] with y hc hs ht
    exact hc.trans ((chartThirdDerivative_conjugate Q (a j) (b j) (ρ j).contMDiff
      (ha j) (hb j) s y (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)).trans
      ((congrArg modelConjugation hs).symm.trans ht.symm)))


/-- Completed third coordinates of real H3 coefficients are actually real almost everywhere. -/
theorem thirdJetCoordinate_real (u : realH3Subspace Q ρ a b ha hb)
    (j : J) (i k l : Fin (Module.finrank ℝ R4)) :
    ∀ᵐ y ∂(volume : Measure EuStd), modelConjugation
      (thirdJetCoordinate (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb j i k l u.1 y) =
        thirdJetCoordinate (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb j i k l u.1 y := by
  let d := thirdJetCoordinate (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb j i k l
  have h : d u.1 = modelConjugation.toContinuousLinearMap.compLp (d u.1) :=
    (congrArg d ((mem_realH3Subspace Q ρ a b ha hb u.1).mp u.2)).symm.trans
      (thirdJetCoordinate_conjugationH3 Q ρ a b ha hb u.1 j i k l)
  filter_upwards [modelConjugation.toContinuousLinearMap.coeFn_compLp (d u.1)] with y hy
  exact hy.symm.trans (congrArg (fun f : Lp C4 2 (volume : Measure EuStd) => f y) h.symm)

end IndexTheory.Index.MetricCotangentH3Real

#lint- only unusedArguments simpNF synTaut
