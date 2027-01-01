import IndexTheory.Index.OrbitLineEquivariantSections
import IndexTheory.Index.RetainedPhysicalQuotient
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.PhysicalLinearFunctionalSections
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine
variable {P E : Type} [NormedAddCommGroup P] [NormedAddCommGroup E] [NormedSpace ℂ E]
  (S : Set (P × E)) (u : E) (ell : E →L[ℂ] ℂ)

/-- Evaluation on the actual affine spinor u+ψ. -/
def spinorFunctional (x : S) : ℂ := ell (u+x.val.2)

 theorem continuous_spinorFunctional : Continuous (spinorFunctional S u ell) :=
  ell.continuous.comp (continuous_const.add (continuous_snd.comp continuous_subtype_val))

omit [NormedAddCommGroup P] in
/-- The actual affine Circle action gives precisely weight PLUS ONE. -/
theorem spinorFunctional_equivariant [MulAction Circle S]
    (ha : ∀ (z : Circle) (x : S), (z • x).val = UniversalCircle4.shiftCircle u z x.val)
    (z : Circle) (x : S) :
    spinorFunctional S u ell (z • x) = (z:ℂ)^(1:ℤ)*spinorFunctional S u ell x := by
  unfold spinorFunctional
  rw [ha]
  change ell (u+((z:ℂ) • (u+x.val.2)-u)) = _
  have h : u+((z:ℂ) • (u+x.val.2)-u)=(z:ℂ) • (u+x.val.2) := by abel
  rw [h,map_smul]
  simp

variable [MulAction Circle S] [IsCancelSMul Circle S]
  [FiberBundle Circle (Fiber (X := S))] [Bundle.IsPrincipalBundle (Fiber (X := S))]
  (ha : ∀ (z : Circle) (x : S), (z • x).val = UniversalCircle4.shiftCircle u z x.val)

/-- A constructed section of the literal weight-one physical line. -/
def lineSection : ∀ q : QuotientBase (X := S),Line 1 q :=
  OrbitLineEquivariantSections.sectionValue 1 (spinorFunctional S u ell)
    (spinorFunctional_equivariant S u ell ha)

include ha in
 theorem continuous_lineSection :
    Continuous (fun q => (⟨q,lineSection S u ell ha q⟩ : TotalSpace ℂ (Line (X := S) 1))) :=
  OrbitLineEquivariantSections.continuous_sectionValue 1 (spinorFunctional S u ell)
    (spinorFunctional_equivariant S u ell ha) (continuous_spinorFunctional S u ell)

omit [NormedAddCommGroup P] [FiberBundle Circle (Fiber (X := S))] [Bundle.IsPrincipalBundle (Fiber (X := S))] in
/-- The quotient section vanishes exactly where the original spinor's chosen
complex linear functional vanishes. No zero-set identification is assumed. -/
theorem lineSection_eq_zero_iff (x : S) :
    lineSection S u ell ha (projection x)=0 ↔ ell (u+x.val.2)=0 :=
  OrbitLineEquivariantSections.sectionValue_eq_zero_iff 1 (spinorFunctional S u ell)
    (spinorFunctional_equivariant S u ell ha) (projection x) ⟨x,rfl⟩

end IndexTheory.Index.PhysicalLinearFunctionalSections
#lint- only unusedArguments simpNF checkType synTaut
