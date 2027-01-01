import IndexTheory.Index.BundleLinearPullback
import IndexTheory.Index.OrbitLinePullbackHomeomorph
import IndexTheory.Index.LinearPullbackComposition

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitLinePullbackOverBase
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine BundleLinearHomeomorph
variable {X Y B : Type*} [MulAction Circle X] [MulAction Circle Y]
  [IsCancelSMul Circle X] [IsCancelSMul Circle Y]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  [FiberBundle Circle (Fiber (X := Y))] [Bundle.IsPrincipalBundle (Fiber (X := Y))]
  (j : Y → X) (hj : ∀ (z : Circle) y, j (z • y)=z • j y) (hc : Continuous j)
  (n : ℤ) (b : B → QuotientBase (X := Y)) (hb : Continuous b)

/-- Restriction of genuine equivariant functions, transported along the given
base map. This retains the actual whole line and its native iterated-pullback
topology; it does not select a new retained-region quotient identification. -/
def homeomorph : TotalSpace ℂ (b *ᵖ (Line (X := Y) n)) ≃ₜ
    TotalSpace ℂ ((OrbitLinePullback.baseMap j hj ∘ b) *ᵖ (Line (X := X) n)) :=
  (BundleLinearPullback.homeomorph _ _ (OrbitLinePullbackHomeomorph.homeomorph j hj hc n)
    (fun q => ⟨(OrbitLinePullback.fiberEquiv j hj n q).symm,fun _ => rfl⟩) b).trans
      (BundlePullbackComposition.flatten (Line (X := X) n)
        (OrbitLinePullback.baseMap j hj) b hb)

/-- The whole transported original line identification is complex-linear on
every actual fiber, along exactly the supplied base map. -/
theorem linear : LinearOnFibers _ _ (homeomorph j hj hc n b hb) :=
  BundleLinearHomeomorph.trans _ _
    (BundleLinearPullback.linear _ _ (OrbitLinePullbackHomeomorph.homeomorph j hj hc n)
      (fun q => ⟨(OrbitLinePullback.fiberEquiv j hj n q).symm,fun _ => rfl⟩) b)
    (LinearPullbackComposition.flatten_linear _ _ _ hb)

end IndexTheory.Index.OrbitLinePullbackOverBase
set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#check @IndexTheory.Index.OrbitLinePullbackOverBase.linear
#print axioms IndexTheory.Index.OrbitLinePullbackOverBase.linear
#lint- only unusedArguments simpNF synTaut
