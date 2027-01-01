/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.TorusBlock

/-! # Comparing the two smooth volume calculations

Choose one spatial chart centered at each point. Use it also in the
product with the translated quotient chart. The two density formulas
then use the same spatial reference measure.
-/

open MeasureTheory AddCircle Real

namespace MeasureTheory

/-- Local coordinate choices for the smooth determinant formulas.
The functions representing charts may be extended arbitrarily beyond
a neighborhood of zero. The map into Y is used to record continuous
extensions to a compactification. -/
structure RegularMassChart (X Y : Type*) (n : ℕ) where
  /-- The map from the regular part into the ambient model. -/
  inclusion : X → Y
  /-- A local coordinate parametrization at each regular point. -/
  chart : X → (Fin n → ℂ) → X
  centered : ∀ x, chart x 0 = x
  /-- The matrix of the spatial background in those coordinates. -/
  background : X → Matrix (Fin n) (Fin n) ℂ

namespace RegularMassChart

variable {X Y : Type*} {n : ℕ} (C : RegularMassChart X Y n) {p : ℝ}

/-- The real coordinate vector along one complex coordinate. -/
noncomputable def realAxis (i : Fin n) : Fin n → ℂ := Pi.single i 1

/-- The imaginary coordinate vector along one complex coordinate. -/
noncomputable def imagAxis (i : Fin n) : Fin n → ℂ := Pi.single i Complex.I

/-- Spatial metric coefficients of a smooth potential at the center. -/
noncomputable def spatialMatrix (u : X → ℝ) (x : X) : Matrix (Fin n) (Fin n) ℂ :=
  C.background x + chartLevi (u ∘ C.chart x) realAxis imagAxis

/-- Local representative of a product potential at the chosen point. -/
def productLift (w : X × AddCircle p × AddCircle p → ℝ)
    (y : X × AddCircle p × AddCircle p) (z : (Fin n → ℂ) × ℝ × ℝ) : ℝ :=
  w (C.chart y.1 z.1, y.2 + squareQuotient p z.2)

/-- Product metric coefficients, using all second derivatives including
the mixed derivatives of the actual product potential. -/
noncomputable def productMatrix (M : ℝ) (w : X × AddCircle p × AddCircle p → ℝ)
    (y : X × AddCircle p × AddCircle p) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ :=
  (C.background y.1).adjoinFlat M + chartLevi (C.productLift w y)
    (productAxes realAxis (1, (0 : ℝ))) (productAxes imagAxis ((0 : ℝ), 1))

/-- On sums the product coefficients split at every point. -/
theorem productMatrix_sum (u : X → ℝ) (b : AddCircle p × AddCircle p → ℝ)
    (M : ℝ) (y : X × AddCircle p × AddCircle p) :
    C.productMatrix M (fun x => u x.1 + b x.2) y =
      (C.spatialMatrix u y.1).adjoinFlat (M + flatLevi b y.2) :=
  chartSum_block _ (u ∘ C.chart y.1) _ _ b y.2 M

/-- The normalized local coefficient for an arbitrary product chart. -/
noncomputable def density (M : ℝ) (w : X × AddCircle p × AddCircle p → ℝ)
    (y : X × AddCircle p × AddCircle p) : ℝ :=
  (C.productMatrix M w y).topCoefficient / ((n + 1 : ℝ) * M)

/-- Factorization of the normalized density requires no inverse of the
spatial metric. -/
theorem density_sum (u : X → ℝ) (b : AddCircle p × AddCircle p → ℝ)
    {M : ℝ} (hm : 0 < M) (y : X × AddCircle p × AddCircle p) :
    C.density M (fun x => u x.1 + b x.2) y =
      (C.spatialMatrix u y.1).topCoefficient * (1 + flatLevi b y.2 / M) :=
  chartSum_coefficient _ (u ∘ C.chart y.1) _ _ b y.2 hm

end RegularMassChart

end MeasureTheory
