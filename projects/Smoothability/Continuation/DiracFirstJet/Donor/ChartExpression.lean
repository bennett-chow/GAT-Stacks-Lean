import Continuation.SpinCCompatibility.Donor.FrameRegularity4
import Continuation.SpinCCompatibility.Donor.DiracInverseChart
import Continuation.SpinCCompatibility.Donor.HermitianSectionChartL2

/-! Selected original chart coefficient definitions and identities. -/
noncomputable section
namespace IndexTheory.Index.Spin4.WeakChartTranspose4
open Bundle Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x, MetricTangentCoframe g x)

/-- The actual local negative Dirac differential expression in a base chart.
The direction vectors and zeroth-order coefficients come from the supplied
original coframe and connection; there are no independently chosen matrices. -/
def negativeChartExpression (a b : M) (ψ : E4 → negativeSpinors) (y : E4) : positiveSpinors :=
  ∑ r : Fin 4, chiralSymbolMinus (EuclideanSpace.single r 1)
    (fderiv ℝ ψ y
      (mfderiv I 𝓘(ℝ,E4) (extChartAt I a) ((extChartAt I a).symm y)
        (((q (C.indexAt b) ((extChartAt I a).symm y)).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single r 1))) +
      A.negativeForm (C.indexAt b) ((extChartAt I a).symm y)
        (((q (C.indexAt b) ((extChartAt I a).symm y)).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single r 1)) (ψ y))

/-- The actual local positive Dirac differential expression in a base chart.
The direction vectors and zeroth-order coefficients come from the supplied
original coframe and connection; there are no independently chosen matrices. -/
def positiveChartExpression (a b : M) (ψ : E4 → positiveSpinors) (y : E4) : negativeSpinors :=
  ∑ r : Fin 4, chiralSymbolPlus (EuclideanSpace.single r 1)
    (fderiv ℝ ψ y
      (mfderiv I 𝓘(ℝ,E4) (extChartAt I a) ((extChartAt I a).symm y)
        (((q (C.indexAt b) ((extChartAt I a).symm y)).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single r 1))) +
      A.positiveForm (C.indexAt b) ((extChartAt I a).symm y)
        (((q (C.indexAt b) ((extChartAt I a).symm y)).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single r 1)) (ψ y))


end IndexTheory.Index.Spin4.WeakChartTranspose4
