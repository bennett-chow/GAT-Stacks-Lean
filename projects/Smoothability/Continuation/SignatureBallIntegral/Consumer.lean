import Continuation.SignatureBallIntegral.All

/-! A four-form supported in the positive affine test simplex has its ordinary coordinate period. -/
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm IndexTheory.DeRham
open MeasureTheory
open scoped Manifold ContDiff
local notation "E" => Fin 4 → ℝ

example (α : DifferentialForm 𝓘(ℝ, E) E 4)
    (hs : ∀ y, α y ≠ 0 → (∀ i, -1 ≤ y i) ∧ ∑ i, y i ≤ 1) :
    integralSimplex α (tauSimplex 4) = ∫ y, α y (stdBasis 4) :=
  integralSimplex_tau_of_support 4 α hs
