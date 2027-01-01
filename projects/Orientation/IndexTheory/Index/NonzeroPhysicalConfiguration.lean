import IndexTheory.Index.OrbitLinePullbackHomeomorph
import IndexTheory.Index.OrbitQuotientEmbedding
import IndexTheory.Index.RetainedPhysicalQuotient
import IndexTheory.Index.PhysicalWeightOneLine

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.NonzeroPhysicalConfiguration
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine
variable {A E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The complete original configuration set with nonzero physical spinor,
before any equation, parameter choice, regular-locus restriction or excision. -/
def configuration (u : E) : Set (A × E) := {x | u+x.2≠0}

theorem shift_physical (u : E) (z : Circle) (x : A × E) :
    u+(UniversalCircle4.shiftCircle u z x).2=(z:ℂ) • (u+x.2) := by
  dsimp [UniversalCircle4.shiftCircle]
  abel

theorem invariant (u : E) (z : Circle) (x : A × E) :
    UniversalCircle4.shiftCircle u z x ∈ configuration u ↔ x ∈ configuration u := by
  change u+(UniversalCircle4.shiftCircle u z x).2≠0 ↔ u+x.2≠0
  rw [shift_physical]
  simp only [ne_eq,smul_eq_zero,Circle.coe_ne_zero,false_or]

variable [NormedAddCommGroup A]

omit [NormedSpace ℂ E] in
/-- This is an actual invariant open set in the unchanged product topology. -/
theorem isOpen_configuration (u : E) : IsOpen (configuration (A := A) u) :=
  isOpen_ne.preimage (continuous_const.add continuous_snd)

abbrev action (u : E) : MulAction Circle (configuration (A := A) u) :=
  RetainedPhysicalQuotient.physicalAction (configuration u) u (invariant u)

omit [NormedAddCommGroup A] in
theorem action_formula (u : E) (z : Circle) (x : configuration (A := A) u) :
    let := action (A := A) u
    (z • x).val=UniversalCircle4.shiftCircle u z x.val := rfl

/-- The full nonzero configuration space carries its actual principal circle
bundle and weight-one associated line, without a Fredholm, regularity or
compactness premise. The topology is the original diagonal-quotient topology. -/
def ambientLine (u : E) :
    let := action (A := A) u
    VectorPrebundle ℂ ℂ (Line (X := configuration (A := A) u) 1) := by
  let := action (A := A) u
  let := RetainedPhysicalQuotient.continuous_actual_action (configuration (A := A) u) u
    (action u) (action_formula u)
  exact PhysicalWeightOneLine.prebundle (configuration u) u (action_formula u) (fun x => x.property)

/-- The ambient associated total space is exactly the original weight-one
diagonal quotient, with its constructed bundle topology. -/
def ambientQuotientHomeomorph (u : E) :
    let := action (A := A) u
    let := (ambientLine (A := A) u).totalSpaceTopology
    OrbitAssociatedQuotient.AssociatedQuotient (X := configuration (A := A) u) 1 ≃ₜ
      TotalSpace ℂ (Line (X := configuration (A := A) u) 1) := by
  let := action (A := A) u
  let := RetainedPhysicalQuotient.continuous_actual_action (configuration (A := A) u) u
    (action u) (action_formula u)
  exact PhysicalWeightOneLine.quotientHomeomorph (configuration u) u (action_formula u) (fun x => x.property)

end IndexTheory.Index.NonzeroPhysicalConfiguration
#lint- only unusedArguments simpNF synTaut
