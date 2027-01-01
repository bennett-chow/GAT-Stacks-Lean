import IndexTheory.Index.GraphAmbientRealConjugation
import IndexTheory.Index.MetricCotangentH3Real
import IndexTheory.Index.HermitianSectionH4
import Mathlib.Tactic.Linter

/-! Reality on the literal existing metric cotangent H4 graph. -/
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.MetricCotangentH4Real
open MetricComplexCotangent MetricCotangentL2Real MetricCotangentH1Real MetricCotangentH3Real
open HermitianSectionChartL2 HermitianSectionH4
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
variable [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] in
/-- Actual ordered fourth chart derivatives commute with real conjugation. -/
theorem chartFourthDerivative_conjugate (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) (y v w t r : EuStd) :
    fderiv ℝ (HermitianSectionH3.thirdDerivativeCoordinatesLinear I a b hχ ha hb v w t
      (Q.conjugateSection s)) y r =
      modelConjugation (fderiv ℝ (HermitianSectionH3.thirdDerivativeCoordinatesLinear
        I a b hχ ha hb v w t s) y r) := by
  have he : (HermitianSectionH3.thirdDerivativeCoordinatesLinear I a b hχ ha hb v w t
      (Q.conjugateSection s)) =
      fun z => modelConjugation (HermitianSectionH3.thirdDerivativeCoordinatesLinear
        I a b hχ ha hb v w t s z) := by
    funext z
    simpa only [HermitianSectionH3.thirdDerivativeCoordinatesLinear,
      HermitianSectionH2.secondDerivativeCoordinatesLinear,
      HermitianSectionH1.derivativeCoordinatesLinear,LinearMap.coe_mk,AddHom.coe_mk]
      using chartThirdDerivative_conjugate Q a b hχ ha hb s z v w t
  rw [he]
  have h := modelConjugation.toContinuousLinearMap.hasFDerivAt.comp y
    ((thirdDerivativeCoordinates_contDiff I a b hχ ha hb s v w t).differentiable (by simp)).differentiableAt.hasFDerivAt
  exact congrArg (fun T : EuStd →L[ℝ] C4 => T r) h.fderiv

omit [T2Space M] in
/-- The actual ordered fourth Euclidean L2 coordinate keeps its original norm. -/
theorem fourthDerivativeL2_conjugate_norm (a b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) (v w t r : EuStd) :
    ‖fourthDerivativeL2Linear I a b hχ ha hb v w t r (Q.conjugateSection s)‖ =
      ‖fourthDerivativeL2Linear I a b hχ ha hb v w t r s‖ := by
  change ‖(fourthDerivativeCoordinates_memLp I a b hχ ha hb (Q.conjugateSection s) v w t r).toLp _‖ =
    ‖(fourthDerivativeCoordinates_memLp I a b hχ ha hb s v w t r).toLp _‖
  rw [Lp.norm_toLp,Lp.norm_toLp]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae
    (fourthDerivativeCoordinates_memLp I a b hχ ha hb (Q.conjugateSection s) v w t r).aestronglyMeasurable
    (fourthDerivativeCoordinates_memLp I a b hχ ha hb s v w t r).aestronglyMeasurable
  exact Eventually.of_forall (fun y => by
    exact (congrArg norm (chartFourthDerivative_conjugate Q a b hχ ha hb s y v w t r)).trans
      (modelConjugation.norm_map _))

variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)

set_option backward.isDefEq.respectTransparency true


private local instance lowerH3NormedAddCommGroup : NormedAddCommGroup
    (MetricCotangentH3Real.ComplexH3 Q ρ a b ha hb) := inferInstance

private local instance lowerH3ComplexInnerProductSpace : InnerProductSpace ℂ
    (MetricCotangentH3Real.ComplexH3 Q ρ a b ha hb) :=
  HermitianSectionH3.h3InnerProductSpace (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb

private local instance lowerH3ComplexNormedSpace : NormedSpace ℂ
    (MetricCotangentH3Real.ComplexH3 Q ρ a b ha hb) := inferInstance

/-- This is literally the existing HermitianSectionH4 carrier on this actual core. -/
abbrev ComplexH4 := HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb


private local instance complexH4NormedAddCommGroup : NormedAddCommGroup
    (ComplexH4 Q ρ a b ha hb) :=
  Submodule.normedAddCommGroup (h4Submodule (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
private local instance complexH4SeminormedAddCommGroup : SeminormedAddCommGroup
    (ComplexH4 Q ρ a b ha hb) :=
  (complexH4NormedAddCommGroup Q ρ a b ha hb).toSeminormedAddCommGroup
private local instance complexH4MetricSpace : MetricSpace
    (ComplexH4 Q ρ a b ha hb) :=
  (complexH4NormedAddCommGroup Q ρ a b ha hb).toMetricSpace


private local instance complexH4ComplexInnerProductSpace : InnerProductSpace ℂ
    (ComplexH4 Q ρ a b ha hb) :=
  HermitianSectionH4.h4InnerProductSpace (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb

private local instance complexH4ComplexNormedSpace : NormedSpace ℂ
    (ComplexH4 Q ρ a b ha hb) :=
  (complexH4ComplexInnerProductSpace Q ρ a b ha hb).toNormedSpace


set_option synthInstance.maxHeartbeats 1000000 in
private local instance complexH4T2Space : T2Space (ComplexH4 Q ρ a b ha hb) :=
  T2Space.of_injective_continuous
    (HermitianSectionH4.toH3_injective (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH4.toH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).continuous


set_option synthInstance.maxHeartbeats 1000000 in
private local instance complexH4RealModule : Module ℝ (ComplexH4 Q ρ a b ha hb) :=
  Submodule.module' (h4Submodule (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)


private local instance complexH4RealNormedSpace : NormedSpace ℝ (ComplexH4 Q ρ a b ha hb) :=
  NormedSpace.restrictScalars ℝ ℂ (ComplexH4 Q ρ a b ha hb)


private local instance complexH4ScalarTower : IsScalarTower ℝ ℂ (ComplexH4 Q ρ a b ha hb) where
  smul_assoc c d u := Subtype.ext (smul_assoc c d u.1)

set_option backward.isDefEq.respectTransparency false



private theorem modelConjugation_involutive : Function.Involutive modelConjugation := by
  intro z
  apply PiLp.ext
  intro r
  change star (star (z.ofLp r)) = z.ofLp r
  exact star_star _

set_option backward.isDefEq.respectTransparency true in
private local instance lowerH3RealNormedSpace : NormedSpace ℝ
    (MetricCotangentH3Real.ComplexH3 Q ρ a b ha hb) :=
  NormedSpace.restrictScalars ℝ ℂ (MetricCotangentH3Real.ComplexH3 Q ρ a b ha hb)

/-- The ambient map acts on the actual old H3 and every original fourth-L2 coordinate. -/
private def ambientConjugation : GraphAmbient (F := C4) (V := Q.complexCore.Fiber)
    I g ρ a b ha hb →ₗᵢ[ℝ] GraphAmbient (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb :=
  GraphAmbientRealConjugation.ambient (conjugationH3 Q ρ a b ha hb)
    (fun _ => GraphAmbientRealConjugation.lpIsometry 2 (volume : Measure EuStd) modelConjugation)
    (fun _ => GraphAmbientRealConjugation.lpIsometry_involutive 2
      (volume : Measure EuStd) modelConjugation modelConjugation_involutive)

private theorem ambientConjugation_smooth (s : HermitianSectionL2.SmoothL2
    (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)) :
    ambientConjugation Q ρ a b ha hb (graphMap (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s) =
      graphMap (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (smoothConjugate Q s) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact conjugationH3_smooth Q ρ a b ha hb s
  · apply PiLp.ext
    intro j
    change modelConjugation.toContinuousLinearMap.compLp
      (fourthDerivativeL2Linear I (a j.1) (b j.1) (ρ j.1).contMDiff (ha j.1) (hb j.1)
        (EuclideanSpace.single j.2.1 1) (EuclideanSpace.single j.2.2.1 1)
        (EuclideanSpace.single j.2.2.2.1 1) (EuclideanSpace.single j.2.2.2.2 1) s) =
      fourthDerivativeL2Linear I (a j.1) (b j.1) (ρ j.1).contMDiff (ha j.1) (hb j.1)
        (EuclideanSpace.single j.2.1 1) (EuclideanSpace.single j.2.2.1 1)
        (EuclideanSpace.single j.2.2.2.1 1) (EuclideanSpace.single j.2.2.2.2 1) (Q.conjugateSection s)
    apply Lp.ext
    filter_upwards [
      modelConjugation.toContinuousLinearMap.coeFn_compLp
        (fourthDerivativeL2Linear I (a j.1) (b j.1) (ρ j.1).contMDiff (ha j.1) (hb j.1)
          (EuclideanSpace.single j.2.1 1) (EuclideanSpace.single j.2.2.1 1)
          (EuclideanSpace.single j.2.2.2.1 1) (EuclideanSpace.single j.2.2.2.2 1) s),
      (fourthDerivativeCoordinates_memLp I (a j.1) (b j.1) (ρ j.1).contMDiff (ha j.1) (hb j.1) s
        (EuclideanSpace.single j.2.1 1) (EuclideanSpace.single j.2.2.1 1)
        (EuclideanSpace.single j.2.2.2.1 1) (EuclideanSpace.single j.2.2.2.2 1)).coeFn_toLp,
      (fourthDerivativeCoordinates_memLp I (a j.1) (b j.1) (ρ j.1).contMDiff (ha j.1) (hb j.1)
        (Q.conjugateSection s) (EuclideanSpace.single j.2.1 1) (EuclideanSpace.single j.2.2.1 1)
        (EuclideanSpace.single j.2.2.2.1 1) (EuclideanSpace.single j.2.2.2.2 1)).coeFn_toLp] with y ht hs hc
    exact ht.trans ((congrArg modelConjugation hs).trans
      ((chartFourthDerivative_conjugate Q (a j.1) (b j.1) (ρ j.1).contMDiff (ha j.1) (hb j.1)
        s y (EuclideanSpace.single j.2.1 1) (EuclideanSpace.single j.2.2.1 1)
          (EuclideanSpace.single j.2.2.2.1 1) (EuclideanSpace.single j.2.2.2.2 1)).symm.trans hc.symm))

private theorem ambientConjugation_preserves : Set.MapsTo (ambientConjugation Q ρ a b ha hb)
    (h4Submodule (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (h4Submodule (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) := by
  change Set.MapsTo _ (closure (Set.range (graphMap (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb))) _
  exact GraphAmbientRealConjugation.mapsTo_closure_range
    (ambientConjugation Q ρ a b ha hb)
    (graphMap (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (smoothConjugate Q) (ambientConjugation_smooth Q ρ a b ha hb)

/-- Restriction of the ambient isometry retains the SAME literal H4 graph carrier and norm. -/
def conjugationH4 : ComplexH4 Q ρ a b ha hb →ₗᵢ[ℝ] ComplexH4 Q ρ a b ha hb where
  toFun u := ⟨ambientConjugation Q ρ a b ha hb u.1,
    ambientConjugation_preserves Q ρ a b ha hb u.property⟩
  map_add' u v := Subtype.ext ((ambientConjugation Q ρ a b ha hb).map_add u.1 v.1)
  map_smul' c u := Subtype.ext ((ambientConjugation Q ρ a b ha hb).map_smul c u.1)
  norm_map' u := (ambientConjugation Q ρ a b ha hb).norm_map u.1

theorem conjugationH4_smooth (s : HermitianSectionL2.SmoothL2
    (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)) :
    conjugationH4 Q ρ a b ha hb (smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s) =
      smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (smoothConjugate Q s) := by
  apply Subtype.ext
  exact ambientConjugation_smooth Q ρ a b ha hb s

/-- The same H4 graph norm, with its old H3 component and every ordered
fourth defining coordinate, is preserved by actual conjugation. -/
theorem smoothH4_conjugate_norm (s : HermitianSectionL2.SmoothL2
    (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)) :
    ‖smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (smoothConjugate Q s)‖ =
      ‖smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s‖ := by
  exact (congrArg norm (conjugationH4_smooth Q ρ a b ha hb s)).symm.trans
    ((conjugationH4 Q ρ a b ha hb).norm_map
      (smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s))

/-- The actual lower inclusion commutes with the already constructed L2 conjugation. -/
theorem inclusion_conjugationH4 (u : ComplexH4 Q ρ a b ha hb) :
    inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (conjugationH4 Q ρ a b ha hb u) =
      conjugation Q (inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u) := by
  exact MetricCotangentH3Real.inclusion_conjugationH3 Q ρ a b ha hb
    (toH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u)

theorem conjugationH4_involutive : Function.Involutive (conjugationH4 Q ρ a b ha hb) := by
  intro u
  apply (inclusion_injective (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
  exact (inclusion_conjugationH4 Q ρ a b ha hb _).trans
    ((congrArg (conjugation Q) (inclusion_conjugationH4 Q ρ a b ha hb u)).trans
      (conjugation_involutive Q (inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u)))


/-- Real H4 coefficients form a closed subspace of the ORIGINAL complex H4. -/
def realH4Subspace : Submodule ℝ (ComplexH4 Q ρ a b ha hb) :=
  LinearMap.ker ((conjugationH4 Q ρ a b ha hb).toLinearMap - LinearMap.id)

theorem mem_realH4Subspace (u : ComplexH4 Q ρ a b ha hb) :
    u ∈ realH4Subspace Q ρ a b ha hb ↔ conjugationH4 Q ρ a b ha hb u = u := by
  change conjugationH4 Q ρ a b ha hb u - u = 0 ↔ _
  exact sub_eq_zero

theorem isClosed_realH4Subspace : IsClosed (realH4Subspace Q ρ a b ha hb : Set (ComplexH4 Q ρ a b ha hb)) := by
  have h : (realH4Subspace Q ρ a b ha hb : Set (ComplexH4 Q ρ a b ha hb)) =
      {u | conjugationH4 Q ρ a b ha hb u = u} := by
    ext u
    exact mem_realH4Subspace Q ρ a b ha hb u
  exact (congrArg IsClosed h).mpr
    (isClosed_eq (conjugationH4 Q ρ a b ha hb).continuous continuous_id)

instance realH4CompleteSpace : CompleteSpace (realH4Subspace Q ρ a b ha hb) :=
  (isClosed_realH4Subspace Q ρ a b ha hb).completeSpace_coe

/-- The inner product is inherited from the SAME old H4 Hermitian graph pairing. -/
instance realH4InnerProductSpace : InnerProductSpace ℝ (realH4Subspace Q ρ a b ha hb) := by
  letI : InnerProductSpace ℝ (ComplexH4 Q ρ a b ha hb) :=
    InnerProductSpace.rclikeToReal ℂ (ComplexH4 Q ρ a b ha hb)
  exact Submodule.innerProductSpace (realH4Subspace Q ρ a b ha hb)

theorem realH4_inner (u v : realH4Subspace Q ρ a b ha hb) :
    inner ℝ u v = (inner ℂ u.1 v.1).re := rfl

/-- The SAME original H4-to-L2 inclusion, restricted to actual real coefficients. -/
def realInclusion : realH4Subspace Q ρ a b ha hb →L[ℝ] realSubspace Q :=
  (((inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ).comp
    (realH4Subspace Q ρ a b ha hb).subtypeL).codRestrict (realSubspace Q) (by
      intro u
      apply (mem_realSubspace Q _).mpr
      exact (inclusion_conjugationH4 Q ρ a b ha hb u.1).symm.trans
        (congrArg (inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
          ((mem_realH4Subspace Q ρ a b ha hb u.1).mp u.2)))

theorem realInclusion_original (u : realH4Subspace Q ρ a b ha hb) :
    (realInclusion Q ρ a b ha hb u).1 =
      inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1 := rfl

theorem realInclusion_injective : Function.Injective (realInclusion Q ρ a b ha hb) := by
  intro u v h
  apply Subtype.ext
  exact inclusion_injective (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb
    (congrArg Subtype.val h)

theorem realInclusion_norm_le (u : realH4Subspace Q ρ a b ha hb) :
    ‖realInclusion Q ρ a b ha hb u‖ ≤ ‖u‖ :=
  inclusion_norm_le (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1

/-- Original smooth real one-forms enter this literal fixed-real H4. -/
def realSmoothH4 : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M) →ₗ[ℝ]
    realH4Subspace Q ρ a b ha hb where
  toFun β := ⟨smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb
    (Q.fromRealForm β), by
      apply (mem_realH4Subspace Q ρ a b ha hb _).mpr
      exact (conjugationH4_smooth Q ρ a b ha hb (Q.fromRealForm β)).trans
        (congrArg (smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
          (Q.realSmoothEquiv β).property)⟩
  map_add' β γ := by
    apply Subtype.ext
    change smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (Q.fromRealForm (β+γ)) = _
    exact (congrArg (smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
      (Q.fromRealForm_add β γ)).trans
      ((smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).map_add _ _)
  map_smul' c β := by
    apply Subtype.ext
    change smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (Q.fromRealForm (c • β)) = _
    exact (congrArg (smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
      (Q.fromRealForm_real_smul c β)).trans
      (((smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ).map_smul c _)

theorem realInclusion_smooth (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    realInclusion Q ρ a b ha hb (realSmoothH4 Q ρ a b ha hb β) = realSmoothEmbedding Q β := rfl

theorem realSmoothH4_injective : Function.Injective (realSmoothH4 Q ρ a b ha hb) := by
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

/-- Real averaging on the original complex H4 is an actual bounded map. -/
def realProjectionH4 : ComplexH4 Q ρ a b ha hb →L[ℝ] ComplexH4 Q ρ a b ha hb :=
  averageProjection (conjugationH4 Q ρ a b ha hb).toContinuousLinearMap

theorem realProjectionH4_eq_self (u : ComplexH4 Q ρ a b ha hb)
    (hu : conjugationH4 Q ρ a b ha hb u = u) : realProjectionH4 Q ρ a b ha hb u = u :=
  averageProjection_fixed (conjugationH4 Q ρ a b ha hb).toContinuousLinearMap u hu

theorem realProjectionH4_smooth (s : HermitianSectionL2.SmoothL2
    (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)) :
    realProjectionH4 Q ρ a b ha hb (smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s) =
      (realSmoothH4 Q ρ a b ha hb (Q.realPartForm s)).1 := by
  let e := (smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ
  calc
    realProjectionH4 Q ρ a b ha hb (e s) = (1/2 : ℝ) • (e s + e (smoothConjugate Q s)) :=
      congrArg (fun v => (1/2 : ℝ) • (e s+v)) (conjugationH4_smooth Q ρ a b ha hb s)
    _ = e ((1/2 : ℝ) • (s+smoothConjugate Q s)) :=
      ((e.map_smul (1/2) (s+smoothConjugate Q s)).trans
        (congrArg ((1/2 : ℝ) • ·) (e.map_add s (smoothConjugate Q s)))).symm
    _ = e (taggedRealPart Q s) := congrArg e (taggedRealPart_average Q s).symm

/-- A SINGLE original smooth complex H4 sequence supplies real H4 density by
projection; no maximal weak-derivative realization is used. -/
theorem exists_original_projected_H4_sequence (u : realH4Subspace Q ρ a b ha hb) :
    ∃ s : ℕ → HermitianSectionL2.SmoothL2 (F := C4) (V := Q.complexCore.Fiber)
        I (riemannianVolumeMeasure I M g),
      Tendsto (fun n => smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (s n)) atTop (𝓝 u.1) ∧
      Tendsto (fun n => realSmoothH4 Q ρ a b ha hb (Q.realPartForm (s n))) atTop (𝓝 u) := by
  exact projected_subtype_sequence
    (smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (denseRange_smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (realProjectionH4 Q ρ a b ha hb) (realProjectionH4 Q ρ a b ha hb).continuous
    (fun s => realSmoothH4 Q ρ a b ha hb (Q.realPartForm s))
    (realProjectionH4_smooth Q ρ a b ha hb) u
    (realProjectionH4_eq_self Q ρ a b ha hb u.1 ((mem_realH4Subspace Q ρ a b ha hb u.1).mp u.2))

theorem denseRange_realSmoothH4 : DenseRange (realSmoothH4 Q ρ a b ha hb) := by
  apply dense_of_sequence
  intro u
  have h := exists_original_projected_H4_sequence Q ρ a b ha hb u
  exact h.elim (fun s hs => ⟨fun n => Q.realPartForm (s n),hs.2⟩)


/-- The actual old-H3 projection commutes with its already constructed reality map. -/
theorem toH3_conjugationH4 (u : ComplexH4 Q ρ a b ha hb) :
    toH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (conjugationH4 Q ρ a b ha hb u) =
      conjugationH3 Q ρ a b ha hb (toH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u) := rfl

/-- Literal H4-to-H3 projection restricted to the two actual fixed-real spaces. -/
def realToH3 : realH4Subspace Q ρ a b ha hb →L[ℝ] realH3Subspace Q ρ a b ha hb :=
  (((toH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ).comp
    (realH4Subspace Q ρ a b ha hb).subtypeL).codRestrict (realH3Subspace Q ρ a b ha hb) (by
      intro u
      apply (mem_realH3Subspace Q ρ a b ha hb _).mpr
      exact (toH3_conjugationH4 Q ρ a b ha hb u.1).symm.trans
        (congrArg (toH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
          ((mem_realH4Subspace Q ρ a b ha hb u.1).mp u.2)))

theorem realToH3_original (u : realH4Subspace Q ρ a b ha hb) :
    (realToH3 Q ρ a b ha hb u).1 =
      toH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1 := rfl

theorem realToH3_smooth (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    realToH3 Q ρ a b ha hb (realSmoothH4 Q ρ a b ha hb β) = realSmoothH3 Q ρ a b ha hb β := rfl

theorem realToH3_norm_le (u : realH4Subspace Q ρ a b ha hb) :
    ‖realToH3 Q ρ a b ha hb u‖ ≤ ‖u‖ :=
  toH3_norm_le (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1

theorem realToH3_injective : Function.Injective (realToH3 Q ρ a b ha hb) := by
  intro u v h
  apply Subtype.ext
  exact toH3_injective (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb
    (congrArg Subtype.val h)

theorem realInclusion_eq_realH3 (u : realH4Subspace Q ρ a b ha hb) :
    realInclusion Q ρ a b ha hb u = MetricCotangentH3Real.realInclusion Q ρ a b ha hb
      (realToH3 Q ρ a b ha hb u) := rfl


/-- The actual lower real H1 is obtained by the SAME original successive projections. -/
def realToH1 : realH4Subspace Q ρ a b ha hb →L[ℝ] realH1Subspace Q ρ a b ha hb :=
  (MetricCotangentH2Real.realToH1 Q ρ a b ha hb).comp
    ((MetricCotangentH3Real.realToH2 Q ρ a b ha hb).comp (realToH3 Q ρ a b ha hb))

theorem realToH1_original (u : realH4Subspace Q ρ a b ha hb) :
    (realToH1 Q ρ a b ha hb u).1 =
      toH1 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1 := rfl

theorem realToH1_smooth (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    realToH1 Q ρ a b ha hb (realSmoothH4 Q ρ a b ha hb β) = realSmoothH1 Q ρ a b ha hb β := rfl

theorem realToH1_norm_le (u : realH4Subspace Q ρ a b ha hb) :
    ‖realToH1 Q ρ a b ha hb u‖ ≤ ‖u‖ :=
  toH1_norm_le (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u.1

theorem realToH1_injective : Function.Injective (realToH1 Q ρ a b ha hb) := by
  intro u v h
  apply Subtype.ext
  exact toH1_injective (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb
    (congrArg Subtype.val h)

theorem realInclusion_eq_realH1 (u : realH4Subspace Q ρ a b ha hb) :
    realInclusion Q ρ a b ha hb u = MetricCotangentH1Real.realInclusion Q ρ a b ha hb
      (realToH1 Q ρ a b ha hb u) := rfl


/-- Conjugation on literal H4 commutes with every actual completed ordered fourth coordinate. -/
theorem fourthJetCoordinate_conjugationH4 (u : ComplexH4 Q ρ a b ha hb)
    (j : J) (i k l m : Fin (Module.finrank ℝ R4)) :
    fourthJetCoordinate (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb j i k l m (conjugationH4 Q ρ a b ha hb u) =
      modelConjugation.toContinuousLinearMap.compLp
        (fourthJetCoordinate (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb j i k l m u) := rfl

/-- Completed fourth coordinates of real H4 coefficients are actually real almost everywhere. -/
theorem fourthJetCoordinate_real (u : realH4Subspace Q ρ a b ha hb)
    (j : J) (i k l m : Fin (Module.finrank ℝ R4)) :
    ∀ᵐ y ∂(volume : Measure EuStd), modelConjugation
      (fourthJetCoordinate (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb j i k l m u.1 y) =
        fourthJetCoordinate (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb j i k l m u.1 y := by
  let d := fourthJetCoordinate (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb j i k l m
  have h : d u.1 = modelConjugation.toContinuousLinearMap.compLp (d u.1) :=
    (congrArg d ((mem_realH4Subspace Q ρ a b ha hb u.1).mp u.2)).symm.trans
      (fourthJetCoordinate_conjugationH4 Q ρ a b ha hb u.1 j i k l m)
  filter_upwards [modelConjugation.toContinuousLinearMap.coeFn_compLp (d u.1)] with y hy
  exact hy.symm.trans (congrArg (fun f : Lp C4 2 (volume : Measure EuStd) => f y) h.symm)

end IndexTheory.Index.MetricCotangentH4Real

#lint- only unusedArguments simpNF synTaut
