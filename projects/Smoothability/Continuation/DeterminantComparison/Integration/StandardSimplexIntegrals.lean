import Continuation.DeterminantThom.Calibration.StandardSimplex
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-! Original model simplex integration and face-pullback definitions. -/

noncomputable section
open MeasureTheory
namespace IndexTheory.DeRham

/-- The standard basis vectors of `ℝ^k`, as one family. -/
def stdBasis (k : ℕ) : Fin k → (Fin k → ℝ) :=
  fun m => Pi.single m 1

/-- The integral of a model `k`-form over the standard `k`-simplex: the form is
evaluated on the standard basis and integrated against Lebesgue measure. -/
def integralStd {k : ℕ} (η : (Fin k → ℝ) → (Fin k → ℝ) [⋀^Fin k]→L[ℝ] ℝ) : ℝ :=
  ∫ x in stdSimplexAff k, η x (stdBasis k)

/-- The pullback of a model `k`-form on `ℝ^{k+1}` along the `i`-th face map. -/
def facePullback {k : ℕ} (i : Fin (k + 2))
    (η : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) [⋀^Fin k]→L[ℝ] ℝ) :
    (Fin k → ℝ) → (Fin k → ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  fun y => (η (faceMap i y)).compContinuousLinearMap (fderiv ℝ (faceMap i) y)

end IndexTheory.DeRham
