import SpinCIndex.evidence.ProUnitaryDifferenceConsumer
import SpinCIndex.evidence.ProConnectionEqualityConsumer
import SpinCIndex.evidence.ProPublishedChernFormConsumer

/-! Preserve a supplied determinant connection and its genuine intrinsic curvature
while representing it in the proved A_beta family. Both original bounded H1
Dirac operators are identified when the supplied tangent coefficients are the
same Levi--Civita coefficients. No index theorem or characteristic pairing is
an input to these comparisons. -/

noncomputable section
open Bundle DifferentialGeometry Set
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.Index.Spin4.VariationWeitzenbock4
open IndexTheory.Index.DeterminantCurvatureVariation4
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer
open ProUnitaryDifferenceConsumer ProConnectionEqualityConsumer
open ProPublishedChernFormConsumer

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (A : SpinCConnectionForms4 C) (RA : SpinCFrameRegularity4 A g q)

/-- The actual smooth difference between the supplied and reference determinant connections. -/
def suppliedPerturbation : SmoothRealOneForm (I := I) (M := M) :=
  realDeterminantDifference g q A (BundleDiracComposition4.geometricForms g q hm hq)
    RA (BundleDiracComposition4.geometricForms_regularity g q hm hq)

/-- The supplied determinant coefficients are reproduced on every active chart. -/
theorem suppliedDeterminantForm_eq (i : ι) (x : M) (hx : x ∈ C.baseSet i) :
    A.determinantForm i x =
      (perturbedGeometricForms g q hm hq (suppliedPerturbation g q hm hq A RA)).determinantForm i x :=
  determinant_eq_reference_add_smoothImaginary g q A
    (BundleDiracComposition4.geometricForms g q hm hq) RA
    (BundleDiracComposition4.geometricForms_regularity g q hm hq) i x hx

/-- This is equality of the original line covariant operators, not only their curvatures. -/
theorem suppliedDeterminantCovariantDerivative_eq :
    A.determinantCovariantDerivative =
      (perturbedGeometricForms g q hm hq (suppliedPerturbation g q hm hq A RA)).determinantCovariantDerivative :=
  determinantCovariantDerivative_eq_of_coefficients A _ (suppliedDeterminantForm_eq g q hm hq A RA)

variable [I.Boundaryless]

/-- Intrinsic curvature of the supplied original line connection, independent
of the A_beta representation. Its smoothness instance is constructed from RA. -/
def suppliedCurvatureValue (x : M) (X Y : TangentSpace I x) : ℂ := by
  let : A.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞ :=
    determinantCovariantDerivative_contMDiff A g q RA
  exact show ℂ from riemannOp A.determinantCovariantDerivative x X Y
    (show C.determinantCore.Fiber x from (1 : ℂ))

/-- The normalized smooth real curvature form of the supplied original connection.
Its evaluation on the actual intrinsic Riemann operator is proved below. -/
def suppliedFirstChernForm : DifferentialForm I M 2 :=
  actualFirstChernForm g q hm hq (suppliedPerturbation g q hm hq A RA)

omit [I.Boundaryless] in
/-- Equality of actual intrinsic curvature values for the same line covariant operator. -/
theorem suppliedCurvatureValue_eq_constructed (x : M) (X Y : TangentSpace I x) :
    suppliedCurvatureValue g q A RA x X Y =
      curvatureValue g q hm hq (suppliedPerturbation g q hm hq A RA) x X Y := by
  let : A.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞ :=
    determinantCovariantDerivative_contMDiff A g q RA
  have hcurv :
      riemannOp A.determinantCovariantDerivative x X Y (show C.determinantCore.Fiber x from (1 : ℂ)) =
      riemannOp
        (perturbedGeometricForms g q hm hq (suppliedPerturbation g q hm hq A RA)).determinantCovariantDerivative
        x X Y (show C.determinantCore.Fiber x from (1 : ℂ)) := by
    change riemannOpFun A.determinantCovariantDerivative x X Y
      (show C.determinantCore.Fiber x from (1 : ℂ)) = riemannOpFun
      (perturbedGeometricForms g q hm hq (suppliedPerturbation g q hm hq A RA)).determinantCovariantDerivative
      x X Y (show C.determinantCore.Fiber x from (1 : ℂ))
    rw [suppliedDeterminantCovariantDerivative_eq g q hm hq A RA]
  exact congrArg (fun z : C.determinantCore.Fiber x => (show ℂ from z)) hcurv

/-- Literal normalization of the supplied connection's own intrinsic curvature. -/
theorem suppliedFirstChernForm_apply (x : M) (v : Fin 2 → TangentSpace I x) :
    suppliedFirstChernForm g q hm hq A RA x v =
      -(1 / (2 * Real.pi)) * (suppliedCurvatureValue g q A RA x (v 0) (v 1)).im := by
  rw [suppliedCurvatureValue_eq_constructed g q hm hq A RA]
  rfl

include hm hq in
/-- The actual curvature of the supplied unitary determinant connection is imaginary. -/
theorem suppliedCurvatureValue_imaginary (x : M) (X Y : TangentSpace I x) :
    star (suppliedCurvatureValue g q A RA x X Y) = -suppliedCurvatureValue g q A RA x X Y := by
  rw [suppliedCurvatureValue_eq_constructed g q hm hq A RA]
  exact actualDeterminantCurvature_imaginary g q hm hq (suppliedPerturbation g q hm hq A RA) x ![X,Y]

/-- Unsquared Chern--Weil sign and factor for the supplied connection itself. -/
theorem suppliedFirstChernForm_normalization (x : M) (v : Fin 2 → TangentSpace I x) :
    suppliedCurvatureValue g q A RA x (v 0) (v 1) =
      -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) *
        (suppliedFirstChernForm g q hm hq A RA x v : ℂ) := by
  rw [suppliedCurvatureValue_eq_constructed g q hm hq A RA]
  exact actualFirstChernForm_normalization g q hm hq (suppliedPerturbation g q hm hq A RA) x v

/-- Replacing auxiliary compatible coframes preserves the supplied connection's curvature form. -/
theorem suppliedFirstChernForm_eq_of_coframes
    (q' : ι → ∀ x : M, MetricTangentCoframe g x)
    (hm' : MatchesMetricCoframes (C := C) g q')
    (hq' : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q' i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    (RA' : SpinCFrameRegularity4 A g q') :
    suppliedFirstChernForm g q hm hq A RA = suppliedFirstChernForm g q' hm' hq' A RA' := by
  apply ContMDiffSection.ext
  intro x
  ext v
  rw [suppliedFirstChernForm_apply, suppliedFirstChernForm_apply]
  rfl

variable [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ k, tsupport (ρ k) ⊆ (chartAt H (a k)).source)
  (hb : ∀ k, tsupport (ρ k) ⊆ C.baseSet (C.indexAt (b k)))

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩
open HermitianSectionH1 H1Dirac4

/-- Equality of the supplied positive complex H1 operator with its A_beta representation. -/
theorem suppliedPositiveH1Dirac_eq
    (hLC : ∀ i, ∀ x ∈ C.baseSet i,
      A.tangentForm i x = (BundleDiracComposition4.geometricForms g q hm hq).tangentForm i x) :
    positiveH1Dirac C A g q hm RA ρ a b ha hb =
      positiveH1Dirac C (perturbedGeometricForms g q hm hq (suppliedPerturbation g q hm hq A RA))
        g q hm (perturbedGeometricForms_regularity g q hm hq (suppliedPerturbation g q hm hq A RA))
        ρ a b ha hb := by
  exact positiveH1Dirac_eq_of_coefficients g q hm ρ a b ha hb A _ RA _ hLC
    (suppliedDeterminantForm_eq g q hm hq A RA)

/-- Equality of the supplied negative complex H1 operator with the same A_beta representation. -/
theorem suppliedNegativeH1Dirac_eq
    (hLC : ∀ i, ∀ x ∈ C.baseSet i,
      A.tangentForm i x = (BundleDiracComposition4.geometricForms g q hm hq).tangentForm i x) :
    negativeH1Dirac C A g q hm RA ρ a b ha hb =
      negativeH1Dirac C (perturbedGeometricForms g q hm hq (suppliedPerturbation g q hm hq A RA))
        g q hm (perturbedGeometricForms_regularity g q hm hq (suppliedPerturbation g q hm hq A RA))
        ρ a b ha hb := by
  exact negativeH1Dirac_eq_of_coefficients g q hm ρ a b ha hb A _ RA _ hLC
    (suppliedDeterminantForm_eq g q hm hq A RA)

#check @suppliedPerturbation
#print axioms suppliedPerturbation
#check @suppliedDeterminantForm_eq
#print axioms suppliedDeterminantForm_eq
#check @suppliedDeterminantCovariantDerivative_eq
#print axioms suppliedDeterminantCovariantDerivative_eq
#check @suppliedCurvatureValue
#print axioms suppliedCurvatureValue
#check @suppliedFirstChernForm
#print axioms suppliedFirstChernForm
#check @suppliedCurvatureValue_eq_constructed
#print axioms suppliedCurvatureValue_eq_constructed
#check @suppliedCurvatureValue_imaginary
#print axioms suppliedCurvatureValue_imaginary
#check @suppliedFirstChernForm_normalization
#print axioms suppliedFirstChernForm_normalization
#check @suppliedFirstChernForm_eq_of_coframes
#print axioms suppliedFirstChernForm_eq_of_coframes
#check @suppliedFirstChernForm_apply
#print axioms suppliedFirstChernForm_apply
#check @suppliedPositiveH1Dirac_eq
#print axioms suppliedPositiveH1Dirac_eq
#check @suppliedNegativeH1Dirac_eq
#print axioms suppliedNegativeH1Dirac_eq
end IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer
