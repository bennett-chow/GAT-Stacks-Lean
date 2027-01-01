import IndexTheory.Index.OrbitAssociatedLine
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineEquivariantSections
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  (n : ℤ) (f : X → ℂ) (hf : ∀ (z : Circle) x, f (z • x)=(z:ℂ)^n*f x)

/-- Restriction of an ACTUAL equivariant function to each literal orbit fiber
is a section of the original native integer-character line. -/
def sectionValue (q : QuotientBase (X := X)) : Line n q where
  toFun x := f x.val
  map_smul' z x := hf z x.val

/-- Continuity is proved in the native associated topology from the original
principal-chart section; no separate section continuity certificate is needed. -/
theorem continuous_sectionValue (hfc : Continuous f) :
    Continuous (fun q => (⟨q,sectionValue n f hf q⟩ : TotalSpace ℂ (Line (X := X) n))) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  rw [FiberBundle.continuousAt_section ℂ q]
  let e := trivializationAt Circle (Fiber (X := X)) q
  change ContinuousAt (fun b => f (e.principalSection b).val) q
  have hc : ContinuousOn (fun b => f (e.principalSection b).val) e.baseSet :=
    hfc.comp_continuousOn (totalHomeomorph.continuous.comp_continuousOn e.continuousOn_principalSection)
  exact hc.continuousAt (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt Circle (Fiber (X := X)) q))

omit [TopologicalSpace X] [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))] in
/-- Zero of the native section is equivalent to zero of the actual function
at ANY representative of the same orbit. -/
theorem sectionValue_eq_zero_iff (q : QuotientBase (X := X)) (x : Fiber q) :
    sectionValue n f hf q=0 ↔ f x.val=0 := by
  constructor
  · intro h
    exact congrArg (fun v : Line n q => v x) h
  · intro h
    apply (evaluation n q x).injective
    exact h.trans (map_zero (evaluation n q x)).symm

omit [TopologicalSpace X] [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))] in
/-- The zero set pulls back to precisely the original function's zero set. -/
theorem zeroSet_preimage_projection :
    projection ⁻¹' {q : QuotientBase (X := X) | sectionValue n f hf q=0} = {x | f x=0} := by
  ext x
  exact sectionValue_eq_zero_iff n f hf (projection x) ⟨x,rfl⟩

end IndexTheory.Index.OrbitLineEquivariantSections
#lint- only unusedArguments simpNF checkType synTaut
