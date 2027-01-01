import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-! # The standard affine simplex and its face maps

These are the shared definitions for integrating differential forms over smooth singular
simplices. The standard `k`-simplex is the affine simplex in `ℝ^k` with vertices
`0, e₀, …, e_{k-1}`. In barycentric coordinates `t₀ = 1 - ∑ xᵢ`, `t_{j+1} = x_j` this is
the usual topological simplex, and the face maps below insert a zero barycentric
coordinate, matching the face maps of the simplex category.

* `faceMap 0` parametrises the slanted face `∑ xᵢ = 1`, opposite the vertex `0`;
* `faceMap (j+1)` parametrises the coordinate face `x_j = 0`, opposite the vertex `e_j`.
-/

noncomputable section
open MeasureTheory

namespace IndexTheory.DeRham

/-- The standard affine `k`-simplex in `ℝ^k`, with vertices `0, e₀, …, e_{k-1}`. -/
def stdSimplexAff (k : ℕ) : Set (Fin k → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- Insert the value `1 - ∑ y` at coordinate `j`. -/
def slantCoord {k : ℕ} (j : Fin (k + 1)) (y : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.insertNth j (1 - ∑ m, y m) y

/-- Insert the value `0` at coordinate `j`. -/
def zeroCoord {k : ℕ} (j : Fin (k + 1)) (y : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.insertNth j 0 y

/-- The face maps of the standard simplex: `faceMap 0` is the slanted face and
`faceMap (j+1)` is the coordinate face `x_j = 0`. -/
def faceMap {k : ℕ} (i : Fin (k + 2)) : (Fin k → ℝ) → (Fin (k + 1) → ℝ) :=
  Fin.cases (slantCoord 0) (fun j => zeroCoord j) i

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

theorem faceMap_zero {k : ℕ} : faceMap (0 : Fin (k + 2)) = slantCoord 0 := rfl

theorem faceMap_succ {k : ℕ} (j : Fin (k + 1)) :
    faceMap (j.succ : Fin (k + 2)) = zeroCoord j := rfl

end IndexTheory.DeRham
