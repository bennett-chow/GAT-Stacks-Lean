import IndexTheory.Index.PhysicalNonzeroOrbitLocus

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RegularAmbientQuotientMap
open Set Topology OrbitPrincipalFiber PhysicalNonzeroOrbitLocus
variable {P E : Type*} [NormedAddCommGroup P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  (S : Set (P × E)) (u : E)
  (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
  [MulAction Circle S]
  (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle u z x.val)

/-- Literal inclusion of a physically nonzero equation configuration into the
full physically nonzero configuration space. -/
def inclusion (x : nonzero S u) : NonzeroPhysicalConfiguration.configuration (A := P) u :=
  ⟨x.val,x.property.2⟩

/-- The original open equation-orbit locus maps to the full configuration
quotient by literal inclusion; no representative or new orbit topology is chosen. -/
def map :
    let := NonzeroPhysicalConfiguration.action (A := P) u
    imageLocus S u → QuotientBase (X := NonzeroPhysicalConfiguration.configuration (A := P) u) := by
  let := PhysicalNonzeroOrbitLocus.action S u hS
  let := NonzeroPhysicalConfiguration.action (A := P) u
  exact OrbitLinePullback.baseMap (inclusion S u) (fun _ _ => rfl) ∘
    (quotientHomeomorph S u hS ha).symm

/-- The quotient map evaluates on every original nonzero representative exactly
as the full configuration projection. -/
theorem map_projection (x : nonzero S u) :
    let := PhysicalNonzeroOrbitLocus.action S u hS
    let := NonzeroPhysicalConfiguration.action (A := P) u
    map S u hS ha (quotientHomeomorph S u hS ha (projection x))=
      projection (inclusion S u x) := by
  dsimp only [map,Function.comp_apply]
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- Inclusion is an actual embedding for the original quotient topologies. -/
theorem isEmbedding_map :
    let := NonzeroPhysicalConfiguration.action (A := P) u
    IsEmbedding (map S u hS ha) := by
  let := PhysicalNonzeroOrbitLocus.action S u hS
  let a := NonzeroPhysicalConfiguration.action (A := P) u
  let := a
  let := RetainedPhysicalQuotient.continuous_actual_action _ u a
    (NonzeroPhysicalConfiguration.action_formula u)
  have hj : IsEmbedding (inclusion S u) :=
    IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  exact (OrbitQuotientEmbedding.isEmbedding_baseMap (inclusion S u)
    (fun _ _ => rfl) hj).comp (quotientHomeomorph S u hS ha).symm.isEmbedding

end IndexTheory.Index.RegularAmbientQuotientMap
#lint- only unusedArguments simpNF synTaut
