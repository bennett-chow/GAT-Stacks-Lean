import IndexTheory.Index.PhysicalPrincipalBundle
import IndexTheory.Index.CircleCoordinateLine
import IndexTheory.Index.OrbitAssociatedQuotientTopology

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.PhysicalWeightOneLine
open Set Topology Bundle
open OrbitPrincipalFiber OrbitAssociatedLine
variable {A E : Type*} [NormedAddCommGroup A]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  (S : Set (A × E)) (u : E) [act : MulAction Circle S] [ContinuousSMul Circle S]
  (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle u z x.val)
  (hn : ∀ x : S, u+x.val.2≠0)

/-- A genuine weight-one associated line, constructed on the original physical
orbit quotient from the shifted action and nonzero physical spinors alone. -/
def prebundle : VectorPrebundle ℂ ℂ (Line (X := S) 1) := by
  let : IsCancelSMul Circle S := PhysicalPrincipalBundle.freeAction S u ha hn
  let : FiberBundle Circle (Fiber (X := S)) := PhysicalPrincipalBundle.fiberBundle S u ha hn
  let : Bundle.IsPrincipalBundle (Fiber (X := S)) := PhysicalPrincipalBundle.principalBundle S u ha hn
  exact OrbitAssociatedLine.prebundle 1

@[instance_reducible] def totalTopology : TopologicalSpace (TotalSpace ℂ (Line (X := S) 1)) :=
  (prebundle S u ha hn).totalSpaceTopology

@[instance_reducible] def fiberBundle :
    let := totalTopology S u ha hn
    FiberBundle ℂ (Line (X := S) 1) := (prebundle S u ha hn).toFiberBundle

theorem vectorBundle :
    let := totalTopology S u ha hn
    let := fiberBundle S u ha hn
    VectorBundle ℂ ℂ (Line (X := S) 1) := (prebundle S u ha hn).toVectorBundle

/-- The total topology agrees with the actual diagonal quotient topology of
S×ℂ under the original shifted action and the weight-one complex character. -/
def quotientHomeomorph :
    let := totalTopology S u ha hn
    OrbitAssociatedQuotient.AssociatedQuotient (X := S) 1 ≃ₜ TotalSpace ℂ (Line (X := S) 1) := by
  let : IsCancelSMul Circle S := PhysicalPrincipalBundle.freeAction S u ha hn
  let : FiberBundle Circle (Fiber (X := S)) := PhysicalPrincipalBundle.fiberBundle S u ha hn
  let : Bundle.IsPrincipalBundle (Fiber (X := S)) := PhysicalPrincipalBundle.principalBundle S u ha hn
  exact OrbitAssociatedQuotientTopology.quotientHomeomorph 1

end IndexTheory.Index.PhysicalWeightOneLine
#lint- only unusedArguments simpNF synTaut
