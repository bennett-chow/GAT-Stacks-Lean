import SpinCIndex.evidence.ProSuppliedConnectionConsumer
import DifferentialGeometry.Tensor.Exterior.Exact

/-! Exact change of the literal normalized curvature under a change of the
supplied unitary determinant connection. This reuses Pro's genuine curvature
variation; it neither identifies an integral first Chern class nor assumes
that every smooth two-form is closed. -/

noncomputable section
open Bundle DifferentialGeometry
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.Index.Spin4.VariationWeitzenbock4
open IndexTheory.Index.DeterminantCurvatureVariation4
open IndexTheory.Index.SmoothDPlus4
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ProSuppliedTransgressionConsumer
open ProUnitaryDifferenceConsumer ProSuppliedConnectionConsumer ProPublishedChernFormConsumer
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (A B : SpinCConnectionForms4 C)
  (RA : SpinCFrameRegularity4 A g q) (RB : SpinCFrameRegularity4 B g q)

omit [I.Boundaryless] in
private theorem suppliedPerturbation_difference :
    suppliedPerturbation g q hm hq A RA = suppliedPerturbation g q hm hq B RB +
      realDeterminantDifference g q A B RA RB := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro X
  change (A.determinantForm (C.indexAt x) x X -
    (BundleDiracComposition4.geometricForms g q hm hq).determinantForm (C.indexAt x) x X).im =
    (B.determinantForm (C.indexAt x) x X -
      (BundleDiracComposition4.geometricForms g q hm hq).determinantForm (C.indexAt x) x X).im +
      (A.determinantForm (C.indexAt x) x X - B.determinantForm (C.indexAt x) x X).im
  simp only [Complex.sub_im]
  ring

/-- The normalized curvatures differ by the exterior derivative of the actual
connection difference, with the physical Chern--Weil sign and factor. -/
theorem suppliedFirstChernForm_sub :
    suppliedFirstChernForm g q hm hq A RA - suppliedFirstChernForm g q hm hq B RB =
      (-(1 / (2 * Real.pi)) : ℝ) • realExterior (realDeterminantDifference g q A B RA RB) := by
  apply ContMDiffSection.ext
  intro x
  ext v
  simp only [DifferentialForm.sub_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, neg_mul, one_mul,
    suppliedFirstChernForm, actualFirstChernForm_apply]
  rw [suppliedPerturbation_difference g q hm hq A B RA RB]
  simp only [curvatureForm_eq, ContinuousAlternatingMap.add_apply, imaginaryExterior_apply,
    realExterior_add, DifferentialForm.add_apply, ContinuousAlternatingMap.add_apply,
    Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul,
    DifferentialForm.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

/-- Changing the supplied unitary connection changes its real normalized
curvature by an exact form; no integral Chern class is defined by this fact. -/
theorem suppliedFirstChernForm_sub_isExact :
    DifferentialForm.isExact
      (suppliedFirstChernForm g q hm hq A RA - suppliedFirstChernForm g q hm hq B RB) := by
  let β := realDeterminantDifference g q A B RA RB
  refine ⟨(-(1 / (2 * Real.pi)) : ℝ) • DifferentialForm.ofCotangent (fun x => β x) β.contMDiff, ?_⟩
  rw [DifferentialForm.exteriorDerivative_smul, suppliedFirstChernForm_sub g q hm hq A B RA RB]
  rfl

/-- Closedness for one supplied connection is equivalent to closedness for
any other on the same original line. Closedness itself is not assumed proved. -/
theorem suppliedFirstChernForm_isClosed_iff :
    DifferentialForm.isClosed (suppliedFirstChernForm g q hm hq A RA) ↔
      DifferentialForm.isClosed (suppliedFirstChernForm g q hm hq B RB) := by
  have h := DifferentialForm.exact_closed
    (suppliedFirstChernForm_sub_isExact g q hm hq A B RA RB)
  change (DifferentialForm.exteriorDerivativeLinearMap (IM := I) (M := M) 2)
    (suppliedFirstChernForm g q hm hq A RA - suppliedFirstChernForm g q hm hq B RB) = 0 at h
  rw [map_sub] at h
  change DifferentialForm.exteriorDerivative (suppliedFirstChernForm g q hm hq A RA) -
    DifferentialForm.exteriorDerivative (suppliedFirstChernForm g q hm hq B RB) = 0 at h
  unfold DifferentialForm.isClosed
  rw [sub_eq_zero.mp h]

#check @suppliedFirstChernForm_isClosed_iff
#print axioms suppliedFirstChernForm_isClosed_iff

#check @suppliedFirstChernForm_sub
#print axioms suppliedFirstChernForm_sub
#check @suppliedFirstChernForm_sub_isExact
#print axioms suppliedFirstChernForm_sub_isExact
end IndexTheory.SpinCIndex.ProSuppliedTransgressionConsumer
