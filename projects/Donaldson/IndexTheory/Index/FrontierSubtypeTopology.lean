import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.FrontierSubtypeTopology
open Set
variable {X : Type*} [TopologicalSpace X]

/-- The complete frontier inside a closed retained subtype has the literal
ambient-frontier topology. The map forgets only the redundant retained proof. -/
def homeomorph (S : Set X) (hS : IsClosed S) :
    {x : S // x.val ∈ frontier S} ≃ₜ frontier S := by
  have hsub : frontier S ⊆ S := by
    simpa only [hS.closure_eq] using (frontier_subset_closure : frontier S ⊆ closure S)
  refine {
    toFun := fun x => ⟨x.val.val,x.property⟩
    invFun := fun x => ⟨⟨x.val,hsub x.property⟩,x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  · exact (continuous_subtype_val.subtype_mk (fun x => hsub x.property)).subtype_mk _
end IndexTheory.Index.FrontierSubtypeTopology
#lint- only unusedArguments simpNF synTaut
