import IndexTheory.Index.SpinCBundleVariationWeitzenbock4
import IndexTheory.Index.SpinCBundleConnectionSmooth4

/-! The actual smooth affine difference of unitary determinant connections.
The original Pro finite-frame Hom theorem supplies full cotangent smoothness.
Only active chart coefficients are compared; no global frame, exactness of the
real one-form, simple connectivity or integral Chern-class comparison is used. -/
noncomputable section
open Bundle DifferentialGeometry
open IndexTheory.Index IndexTheory.Index.Spin4
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ProUnitaryDifferenceConsumer

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}

/-- Chart-independent determinant difference, selected in the original active chart. -/
def determinantDifference (A B : SpinCConnectionForms4 C) :
    ∀ x : M, TangentSpace I x →L[ℝ] ℂ :=
  fun x => A.determinantForm (C.indexAt x) x - B.determinantForm (C.indexAt x) x

/-- The selected difference agrees with every active chart difference. -/
theorem determinantDifference_eq_on_active (A B : SpinCConnectionForms4 C)
    (i : ι) (x : M) (hx : x ∈ C.baseSet i) :
    determinantDifference A B x = A.determinantForm i x - B.determinantForm i x := by
  apply ContinuousLinearMap.ext
  intro X
  have hA := A.determinant_overlap (C.indexAt x) i x ⟨C.mem_baseSet_at x, hx⟩ X
  have hB := B.determinant_overlap (C.indexAt x) i x ⟨C.mem_baseSet_at x, hx⟩ X
  change A.determinantForm (C.indexAt x) x X - B.determinantForm (C.indexAt x) x X =
    A.determinantForm i x X - B.determinantForm i x X
  rw [hA, hB]
  abel

/-- Unitarity makes the actual global determinant difference imaginary. -/
theorem determinantDifference_imaginary (A B : SpinCConnectionForms4 C)
    (x : M) (X : TangentSpace I x) :
    star (determinantDifference A B x X) = -determinantDifference A B x X := by
  change star (A.determinantForm (C.indexAt x) x X - B.determinantForm (C.indexAt x) x X) = _
  rw [star_sub, A.determinant_imaginary _ _ (C.mem_baseSet_at x),
    B.determinant_imaginary _ _ (C.mem_baseSet_at x)]
  change -A.determinantForm (C.indexAt x) x X - -B.determinantForm (C.indexAt x) x X =
    -(A.determinantForm (C.indexAt x) x X - B.determinantForm (C.indexAt x) x X)
  abel

/-- Pointwise reconstruction by i times the actual imaginary part. -/
theorem determinant_eq_reference_add_imaginary (A B : SpinCConnectionForms4 C)
    (i : ι) (x : M) (hx : x ∈ C.baseSet i) :
    A.determinantForm i x = B.determinantForm i x +
      imaginaryOneForm (fun y => Complex.imCLM.comp (determinantDifference A B y)) x := by
  rw [imaginaryOneForm_imaginaryPart (determinantDifference A B) (determinantDifference_imaginary A B)]
  rw [determinantDifference_eq_on_active A B i x hx]
  abel

variable [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

open VariationWeitzenbock4

/-- The actual difference of two unitary determinant connections, divided by i,
with full cotangent-bundle smoothness derived from their original regularity. -/
def realDeterminantDifference (A B : SpinCConnectionForms4 C)
    (RA : SpinCFrameRegularity4 A g q) (RB : SpinCFrameRegularity4 B g q) :
    SmoothRealOneForm (I := I) (M := M) where
  toFun x := Complex.imCLM.comp (determinantDifference A B x)
  contMDiff_toFun := by
    intro x
    let i := C.indexAt x
    have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
    apply BundleConnectionSmooth4.Helpers.contMDiffAt_cotangent_of_metricFrame g (q i)
    · intro a
      exact (RA.frame_smooth i a).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx)
    · intro a
      have h := ((RA.determinant_smooth i a).contMDiffAt
        ((C.isOpen_baseSet i).mem_nhds hx)).sub
          ((RB.determinant_smooth i a).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx))
      apply (Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp x h).congr_of_eventuallyEq
      filter_upwards [(C.isOpen_baseSet i).mem_nhds hx] with y hy
      change (determinantDifference A B y
        (((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))).im = _
      rw [determinantDifference_eq_on_active A B i y hy]
      rfl

/-- Evaluation retains the imaginary part of the original coefficient difference. -/
theorem realDeterminantDifference_apply (A B : SpinCConnectionForms4 C)
    (RA : SpinCFrameRegularity4 A g q) (RB : SpinCFrameRegularity4 B g q)
    (x : M) (X : TangentSpace I x) :
    realDeterminantDifference g q A B RA RB x X =
      (determinantDifference A B x X).im := rfl

/-- Every active determinant chart has the same global smooth real difference. -/
theorem determinant_eq_reference_add_smoothImaginary (A B : SpinCConnectionForms4 C)
    (RA : SpinCFrameRegularity4 A g q) (RB : SpinCFrameRegularity4 B g q)
    (i : ι) (x : M) (hx : x ∈ C.baseSet i) :
    A.determinantForm i x = B.determinantForm i x +
      imaginaryOneForm (realDeterminantDifference g q A B RA RB) x := by
  exact determinant_eq_reference_add_imaginary A B i x hx

/-- The imaginary part recovers the unique real difference on every tangent fiber. -/
theorem realDeterminantDifference_eq_of_coefficients (A B : SpinCConnectionForms4 C)
    (RA : SpinCFrameRegularity4 A g q) (RB : SpinCFrameRegularity4 B g q)
    (β : SmoothRealOneForm (I := I) (M := M))
    (hβ : ∀ i, ∀ x ∈ C.baseSet i,
      A.determinantForm i x = B.determinantForm i x + imaginaryOneForm β x) :
    realDeterminantDifference g q A B RA RB = β := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro X
  rw [realDeterminantDifference_apply]
  change (A.determinantForm (C.indexAt x) x X - B.determinantForm (C.indexAt x) x X).im = β x X
  rw [hβ _ _ (C.mem_baseSet_at x)]
  simp

/-- Unitary determinant connections on the same original line differ by i times
one unique global smooth real one-form, without an exactness hypothesis. -/
theorem existsUnique_realDeterminantDifference (A B : SpinCConnectionForms4 C)
    (RA : SpinCFrameRegularity4 A g q) (RB : SpinCFrameRegularity4 B g q) :
    ∃! β : SmoothRealOneForm (I := I) (M := M),
      ∀ i, ∀ x ∈ C.baseSet i,
        A.determinantForm i x = B.determinantForm i x + imaginaryOneForm β x := by
  refine ⟨realDeterminantDifference g q A B RA RB,
    determinant_eq_reference_add_smoothImaginary g q A B RA RB, ?_⟩
  intro β hβ
  exact (realDeterminantDifference_eq_of_coefficients g q A B RA RB β hβ).symm

variable [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

/-- The proved index family exhausts every smooth unitary determinant connection
on this fixed genuine cocycle/coframe presentation, on all active charts. -/
theorem existsUnique_perturbedGeometricDeterminant (A : SpinCConnectionForms4 C)
    (RA : SpinCFrameRegularity4 A g q) :
    ∃! β : SmoothRealOneForm (I := I) (M := M),
      ∀ i, ∀ x ∈ C.baseSet i,
        A.determinantForm i x = (perturbedGeometricForms g q hm hq β).determinantForm i x := by
  exact existsUnique_realDeterminantDifference g q A
    (BundleDiracComposition4.geometricForms g q hm hq) RA
    (BundleDiracComposition4.geometricForms_regularity g q hm hq)

#check @determinantDifference
#print axioms determinantDifference
#check @determinantDifference_eq_on_active
#print axioms determinantDifference_eq_on_active
#check @determinantDifference_imaginary
#print axioms determinantDifference_imaginary
#check @determinant_eq_reference_add_imaginary
#print axioms determinant_eq_reference_add_imaginary
#check @realDeterminantDifference
#print axioms realDeterminantDifference
#check @realDeterminantDifference_apply
#print axioms realDeterminantDifference_apply
#check @determinant_eq_reference_add_smoothImaginary
#print axioms determinant_eq_reference_add_smoothImaginary
#check @realDeterminantDifference_eq_of_coefficients
#print axioms realDeterminantDifference_eq_of_coefficients
#check @existsUnique_realDeterminantDifference
#print axioms existsUnique_realDeterminantDifference
#check @existsUnique_perturbedGeometricDeterminant
#print axioms existsUnique_perturbedGeometricDeterminant
end IndexTheory.SpinCIndex.ProUnitaryDifferenceConsumer
