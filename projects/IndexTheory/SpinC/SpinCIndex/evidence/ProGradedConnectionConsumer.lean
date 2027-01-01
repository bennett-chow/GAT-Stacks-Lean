import SpinCIndex.evidence.ProGradedFrameConsumer
import SpinCIndex.evidence.ProColumnConnectionConsumer

/-! The original two chiral connection coefficients combine in the original
four-spinor model and commute with its SAME chirality. This derives the graded
commutator-trace cancellation used in the original Cartan equation. It does
not assume or prove a finite spin-curvature identification. -/

noncomputable section
open Bundle DifferentialGeometry
open IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProGradedFrameConsumer
open IndexTheory.SpinCIndex.ProComplexConnectionConsumer
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ProGradedConnectionConsumer

/-- Combine the actual two chiral endomorphisms through the original split. -/
def originalChiralBlockEnd (Ap : Module.End ℂ positiveSpinors)
    (Am : Module.End ℂ negativeSpinors) : Module.End ℂ SpinorFiber :=
  originalChiralSplit.symm.toLinearMap.comp
    ((Ap.prodMap Am).comp originalChiralSplit.toLinearMap)

private theorem split_positive (v : positiveSpinors) :
    originalChiralSplit (v : SpinorFiber) = (v, 0) := by
  have h : originalChiralSplit.symm (v, 0) = (v : SpinorFiber) := by
    change (v : SpinorFiber) + 0 = _
    exact add_zero _
  rw [← h]
  exact originalChiralSplit.apply_symm_apply _

private theorem split_negative (v : negativeSpinors) :
    originalChiralSplit (v : SpinorFiber) = (0, v) := by
  have h : originalChiralSplit.symm (0, v) = (v : SpinorFiber) := by
    change 0 + (v : SpinorFiber) = _
    exact zero_add _
  rw [← h]
  exact originalChiralSplit.apply_symm_apply _

private theorem split_block (Ap : Module.End ℂ positiveSpinors)
    (Am : Module.End ℂ negativeSpinors) (ψ : SpinorFiber) :
    originalChiralSplit (originalChiralBlockEnd Ap Am ψ) =
      (Ap (originalChiralSplit ψ).1, Am (originalChiralSplit ψ).2) := by
  exact originalChiralSplit.apply_symm_apply _

theorem originalChiralBlockEnd_positive (Ap : Module.End ℂ positiveSpinors)
    (Am : Module.End ℂ negativeSpinors) (v : positiveSpinors) :
    originalChiralBlockEnd Ap Am (v : SpinorFiber) = (Ap v : SpinorFiber) := by
  apply originalChiralSplit.injective
  rw [split_block, split_positive, split_positive]
  simp only [map_zero]

theorem originalChiralBlockEnd_negative (Ap : Module.End ℂ positiveSpinors)
    (Am : Module.End ℂ negativeSpinors) (v : negativeSpinors) :
    originalChiralBlockEnd Ap Am (v : SpinorFiber) = (Am v : SpinorFiber) := by
  apply originalChiralSplit.injective
  rw [split_block, split_negative, split_negative]
  simp only [map_zero]

/-- The original chirality commutes with the actual block endomorphism. -/
theorem originalChiralBlockEnd_chirality (Ap : Module.End ℂ positiveSpinors)
    (Am : Module.End ℂ negativeSpinors) : Commute fiberChirality (originalChiralBlockEnd Ap Am) := by
  apply LinearMap.ext
  intro ψ
  apply originalChiralSplit.injective
  change originalChiralSplit (fiberChirality (originalChiralBlockEnd Ap Am ψ)) =
    originalChiralSplit (originalChiralBlockEnd Ap Am (fiberChirality ψ))
  rw [originalChiralSplit_chirality, split_block, split_block, originalChiralSplit_chirality]
  simp only [map_neg]

/-- The original complex supertrace is the difference of the same two traces. -/
theorem originalChiralBlockEnd_supertrace (Ap : Module.End ℂ positiveSpinors)
    (Am : Module.End ℂ negativeSpinors) :
    fiberSupertrace (originalChiralBlockEnd Ap Am) =
      LinearMap.trace ℂ positiveSpinors Ap - LinearMap.trace ℂ negativeSpinors Am := by
  have hp : (positiveSpinorEquiv.toLinearMap.comp positiveProjection).comp
      ((originalChiralBlockEnd Ap Am).comp positiveSpinors.subtype) = Ap := by
    apply LinearMap.ext
    intro v
    change (originalChiralSplit (originalChiralBlockEnd Ap Am (v : SpinorFiber))).1 = Ap v
    rw [originalChiralBlockEnd_positive, split_positive]
  have hm : (negativeSpinorEquiv.toLinearMap.comp negativeProjection).comp
      ((originalChiralBlockEnd Ap Am).comp negativeSpinors.subtype) = Am := by
    apply LinearMap.ext
    intro v
    change (originalChiralSplit (originalChiralBlockEnd Ap Am (v : SpinorFiber))).2 = Am v
    rw [originalChiralBlockEnd_negative, split_negative]
  rw [ProChiralTraceConsumer.originalFiberSupertrace_chiral, hp, hm]

section OriginalConnection
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)
local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors

variable (qp : ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors)
  (qm : ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors) {x : M}
  (hp : ∀ ξ : positiveSpinors, ContMDiffAt I (I.prod 𝓘(ℝ, positiveSpinors)) 1
    (fun y => (⟨y, (qp y).symm ξ⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) x)
  (hm : ∀ ξ : negativeSpinors, ContMDiffAt I (I.prod 𝓘(ℝ, negativeSpinors)) 1
    (fun y => (⟨y, (qm y).symm ξ⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) x)

private def positiveColumnEnd (X : TangentSpace I x) : Module.End ℂ positiveSpinors :=
  (complexColumnConnectionForm (I := I) (F := positiveSpinors) (V := C.positiveCore.Fiber)
    A.positiveCovariantDerivative
    (by intro c σ y hσ; with_reducible exact originalPositiveConnection_complex_smul A c σ hσ)
    qp hp X).toLinearMap

private def negativeColumnEnd (X : TangentSpace I x) : Module.End ℂ negativeSpinors :=
  (complexColumnConnectionForm (I := I) (F := negativeSpinors) (V := C.negativeCore.Fiber)
    A.negativeCovariantDerivative
    (by intro c σ y hσ; with_reducible exact originalNegativeConnection_complex_smul A c σ hσ)
    qm hm X).toLinearMap

/-- The actual original connection column, assembled from its same chiral
coefficients in the original full-spinor model. -/
def originalColumnBlockEnd (X : TangentSpace I x) : Module.End ℂ SpinorFiber :=
  originalChiralBlockEnd (positiveColumnEnd A qp hp X) (negativeColumnEnd A qm hm X)

/-- On the original positive subspace this is exactly the original covariant
derivative of the actual constant-frame section. -/
theorem originalColumnBlockEnd_positive (X : TangentSpace I x) (ξ : positiveSpinors) :
    originalColumnBlockEnd A qp qm hp hm X (ξ : SpinorFiber) =
      (qp x (A.positiveCovariantDerivative (fun y => (qp y).symm ξ) x X) : SpinorFiber) := by
  rw [originalColumnBlockEnd, originalChiralBlockEnd_positive]
  congr 1
  exact ProColumnConnectionConsumer.originalPositiveColumnConnection_apply A qp hp X ξ

/-- The original negative coefficient is retained in the same way. -/
theorem originalColumnBlockEnd_negative (X : TangentSpace I x) (ξ : negativeSpinors) :
    originalColumnBlockEnd A qp qm hp hm X (ξ : SpinorFiber) =
      (qm x (A.negativeCovariantDerivative (fun y => (qm y).symm ξ) x X) : SpinorFiber) := by
  rw [originalColumnBlockEnd, originalChiralBlockEnd_negative]
  congr 1
  exact ProColumnConnectionConsumer.originalNegativeColumnConnection_apply A qm hm X ξ

/-- The SAME original grading commutes with the actual connection coefficient. -/
theorem originalColumnBlockEnd_chirality (X : TangentSpace I x) :
    Commute fiberChirality (originalColumnBlockEnd A qp qm hp hm X) :=
  originalChiralBlockEnd_chirality _ _

/-- The complex graded trace kills the commutator of actual original columns.
This uses their proved grading law, not a fieldwise zero-curvature hypothesis. -/
theorem originalColumnBlockEnd_commutator_supertrace (X Y : TangentSpace I x) :
    fiberSupertrace
      (originalColumnBlockEnd A qp qm hp hm X * originalColumnBlockEnd A qp qm hp hm Y -
        originalColumnBlockEnd A qp qm hp hm Y * originalColumnBlockEnd A qp qm hp hm X) = 0 :=
  trace_chirality_commutator_of_commute fiberChirality _ _
    (originalColumnBlockEnd_chirality A qp qm hp hm X)

end OriginalConnection

#check @originalChiralBlockEnd
#print axioms originalChiralBlockEnd
#check @originalChiralBlockEnd_positive
#print axioms originalChiralBlockEnd_positive
#check @originalChiralBlockEnd_negative
#print axioms originalChiralBlockEnd_negative
#check @originalChiralBlockEnd_chirality
#print axioms originalChiralBlockEnd_chirality
#check @originalChiralBlockEnd_supertrace
#print axioms originalChiralBlockEnd_supertrace

#check @originalColumnBlockEnd
#print axioms originalColumnBlockEnd
#check @originalColumnBlockEnd_positive
#print axioms originalColumnBlockEnd_positive
#check @originalColumnBlockEnd_negative
#print axioms originalColumnBlockEnd_negative
#check @originalColumnBlockEnd_chirality
#print axioms originalColumnBlockEnd_chirality
#check @originalColumnBlockEnd_commutator_supertrace
#print axioms originalColumnBlockEnd_commutator_supertrace

end IndexTheory.SpinCIndex.ProGradedConnectionConsumer
