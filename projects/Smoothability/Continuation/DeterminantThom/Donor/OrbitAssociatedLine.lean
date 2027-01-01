import Continuation.DeterminantThom.Donor.OrbitPrincipalFiber
import Continuation.DeterminantThom.Bundle.Associated.VectorBundle

/-! # Original equivariant-function associated lines over orbit fibers -/

noncomputable section
namespace IndexTheory.Index.OrbitAssociatedLine
open Set Topology Bundle
open OrbitPrincipalFiber
open IndexTheory.Donaldson.ComplexHopfAtlas (circleCharacter continuous_circleCharacter
  continuous_character_action)
variable {X : Type*} [TopologicalSpace X] [MulAction Circle X] [IsCancelSMul Circle X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

/-- The PC/GC associated-line carrier: equivariant complex functions on the
literal original orbit fiber. Weight +1 is dual Hopf, weight −1 tautological,
with the SAME character convention as the accepted ComplexHopfAtlas. -/
abbrev Line (n : ℤ) (q : QuotientBase (X := X)) :=
  Fiber q →ₑ[(circleCharacter n).toRepresentation] ℂ

def prebundle (n : ℤ) : VectorPrebundle ℂ ℂ (Line (X := X) n) :=
  (circleCharacter n).associatedVectorPrebundle (P := Fiber (X := X)) (continuous_circleCharacter n)

instance totalTopology (n : ℤ) : TopologicalSpace (TotalSpace ℂ (Line (X := X) n)) :=
  (prebundle (X := X) n).totalSpaceTopology

instance fiberBundle (n : ℤ) : FiberBundle ℂ (Line (X := X) n) :=
  (prebundle (X := X) n).toFiberBundle

instance vectorBundle (n : ℤ) : VectorBundle ℂ ℂ (Line (X := X) n) :=
  (prebundle (X := X) n).toVectorBundle

/-- Evaluation is an actual continuous complex-linear fiber equivalence. -/
def evaluation (n : ℤ) (q : QuotientBase (X := X)) (x : Fiber q) : Line n q ≃L[ℂ] ℂ :=
  (circleCharacter n).toRepresentation.evalContinuousLinearEquiv
    (fun z => (circleCharacter n z).continuous) x

omit [TopologicalSpace X] [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle
  (Fiber (X := X))] in
@[simp] theorem evaluation_apply (n : ℤ) (q : QuotientBase (X := X)) (x : Fiber q) (f : Line n q) :
    evaluation n q x f = f x := rfl

omit [TopologicalSpace X] [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle
  (Fiber (X := X))] in
theorem finrank_line (n : ℤ) (q : QuotientBase (X := X)) : Module.finrank ℂ (Line n q) = 1 := by
  rw [(evaluation n q ⟨q.out, Quotient.out_eq q⟩).toLinearEquiv.finrank_eq]
  exact Module.finrank_self ℂ

/-- Every actual principal chart yields a linear associated-line chart. -/
def trivialization (n : ℤ) (e : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [MemTrivializationAtlas e] : Bundle.Trivialization ℂ (π ℂ (Line (X := X) n)) :=
  (circleCharacter n).toRepresentation.associatedTrivialization (continuous_character_action n) e

instance trivialization_isLinear (n : ℤ)
    (e : Bundle.Trivialization Circle (π Circle (Fiber (X := X)))) [MemTrivializationAtlas e] :
    (trivialization n e).IsLinear ℂ := Representation.associatedTrivialization.isLinear _ _ _

/-- Exact coordinate changes retain the supplied integer weight `n`.
Section division is the genuine original fiber torsor operation. -/
theorem coordChange (n : ℤ)
    (e d : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [MemTrivializationAtlas e] [MemTrivializationAtlas d]
    (q : QuotientBase (X := X)) (hq : q ∈ e.baseSet ∩ d.baseSet) (a : ℂ) :
    (Bundle.Trivialization.coordChangeL ℂ (trivialization n e) (trivialization n d) q) a =
      ((d.principalSection q /ₛ e.principalSection q : Circle) : ℂ)^n*a :=
  Representation.associatedTrivialization_coordChangeL_apply
    (circleCharacter n).toRepresentation (continuous_character_action n) e d hq a

end IndexTheory.Index.OrbitAssociatedLine
