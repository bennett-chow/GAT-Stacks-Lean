import SpinCIndex.evidence.ProComplexConnectionConsumer
import IndexTheory.SpinCIndex.ConnectionColumnFrame

/-! The original positive and negative spinor connections in any supplied
smooth unitary coframe. The actual coefficient is minus the pinned coframe
form, and its complex linearity follows from the original connection rule.
These first-order identities do not construct the radial frame or identify
the second-order coordinate connection Laplacian. -/

noncomputable section
open Bundle DifferentialGeometry
open IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProComplexConnectionConsumer
open scoped Manifold ContDiff

namespace IndexTheory.SpinCIndex.ProColumnConnectionConsumer

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)

local instance : FiniteDimensional ℝ positiveSpinors :=
  FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors :=
  FiniteDimensional.trans ℝ ℂ negativeSpinors

/-- The original positive connection is partial plus its actual complex column
coefficient in the same unitary coframe. -/
theorem originalPositiveConnection_column_formula
    (q : ∀ x, C.positiveCore.Fiber x ≃ₗᵢ[ℂ] positiveSpinors) {x : M}
    (hq : ∀ w, ContMDiffAt I (I.prod 𝓘(ℝ, positiveSpinors)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) x)
    {σ : ∀ y, C.positiveCore.Fiber y}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, positiveSpinors))
      (fun y => (⟨y, σ y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) x)
    (X : TangentSpace I x) :
    q x (A.positiveCovariantDerivative σ x X) =
      mvfderiv I (fun y => q y (σ y)) x X +
      complexColumnConnectionForm (I := I) (F := positiveSpinors)
        (V := C.positiveCore.Fiber) A.positiveCovariantDerivative
        (by intro c σ y hσ; with_reducible exact originalPositiveConnection_complex_smul A c σ hσ)
        q hq X (q x (σ x)) := by
  with_reducible
    exact complexColumn_covariantDerivative (I := I) (F := positiveSpinors)
      (V := C.positiveCore.Fiber) A.positiveCovariantDerivative
      (by intro c σ y hσ; exact originalPositiveConnection_complex_smul A c σ hσ) q hq hσ X

/-- The same original coefficient on constant-frame sections, including its
sign and its original values. -/
theorem originalPositiveColumnConnection_apply
    (q : ∀ x, C.positiveCore.Fiber x ≃ₗᵢ[ℂ] positiveSpinors) {x : M}
    (hq : ∀ w, ContMDiffAt I (I.prod 𝓘(ℝ, positiveSpinors)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) x)
    (X : TangentSpace I x) (w : positiveSpinors) :
    complexColumnConnectionForm (I := I) (F := positiveSpinors)
        (V := C.positiveCore.Fiber) A.positiveCovariantDerivative
        (by intro c σ y hσ; with_reducible exact originalPositiveConnection_complex_smul A c σ hσ)
        q hq X w = q x (A.positiveCovariantDerivative (fun y => (q y).symm w) x X) := by
  with_reducible
    exact complexColumnConnectionForm_apply (I := I) (F := positiveSpinors)
      (V := C.positiveCore.Fiber) A.positiveCovariantDerivative
      (by intro c σ y hσ; exact originalPositiveConnection_complex_smul A c σ hσ) q hq X w

/-- The original negative connection has the same signed column formula. -/
theorem originalNegativeConnection_column_formula
    (q : ∀ x, C.negativeCore.Fiber x ≃ₗᵢ[ℂ] negativeSpinors) {x : M}
    (hq : ∀ w, ContMDiffAt I (I.prod 𝓘(ℝ, negativeSpinors)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) x)
    {σ : ∀ y, C.negativeCore.Fiber y}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, negativeSpinors))
      (fun y => (⟨y, σ y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) x)
    (X : TangentSpace I x) :
    q x (A.negativeCovariantDerivative σ x X) =
      mvfderiv I (fun y => q y (σ y)) x X +
      complexColumnConnectionForm (I := I) (F := negativeSpinors)
        (V := C.negativeCore.Fiber) A.negativeCovariantDerivative
        (by intro c σ y hσ; with_reducible exact originalNegativeConnection_complex_smul A c σ hσ)
        q hq X (q x (σ x)) := by
  with_reducible
    exact complexColumn_covariantDerivative (I := I) (F := negativeSpinors)
      (V := C.negativeCore.Fiber) A.negativeCovariantDerivative
      (by intro c σ y hσ; exact originalNegativeConnection_complex_smul A c σ hσ) q hq hσ X

/-- The same actual negative coefficient on constant-frame sections. -/
theorem originalNegativeColumnConnection_apply
    (q : ∀ x, C.negativeCore.Fiber x ≃ₗᵢ[ℂ] negativeSpinors) {x : M}
    (hq : ∀ w, ContMDiffAt I (I.prod 𝓘(ℝ, negativeSpinors)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) x)
    (X : TangentSpace I x) (w : negativeSpinors) :
    complexColumnConnectionForm (I := I) (F := negativeSpinors)
        (V := C.negativeCore.Fiber) A.negativeCovariantDerivative
        (by intro c σ y hσ; with_reducible exact originalNegativeConnection_complex_smul A c σ hσ)
        q hq X w = q x (A.negativeCovariantDerivative (fun y => (q y).symm w) x X) := by
  with_reducible
    exact complexColumnConnectionForm_apply (I := I) (F := negativeSpinors)
      (V := C.negativeCore.Fiber) A.negativeCovariantDerivative
      (by intro c σ y hσ; exact originalNegativeConnection_complex_smul A c σ hσ) q hq X w

#check @originalPositiveConnection_column_formula
#print axioms originalPositiveConnection_column_formula
#check @originalPositiveColumnConnection_apply
#print axioms originalPositiveColumnConnection_apply
#check @originalNegativeConnection_column_formula
#print axioms originalNegativeConnection_column_formula
#check @originalNegativeColumnConnection_apply
#print axioms originalNegativeColumnConnection_apply

end IndexTheory.SpinCIndex.ProColumnConnectionConsumer
