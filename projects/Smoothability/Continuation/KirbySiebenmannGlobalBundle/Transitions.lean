import Continuation.KirbySiebenmannGlobalBundle.Global

/-! Genuine whole-model transition homeomorphisms of the installed diagonal bundle atlas. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability.TopologicalMicrobundleChart
variable {B X E : Type*} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace E] [Zero E]
  {s : C(B, X)} {π : C(X, B)} (N : Opens X)

private theorem inverse_mem_of_filling (a b : TopologicalMicrobundleChart E s π)
    (ha : a.FillsOverBase N) (hb : b.FillsOverBase N) (U : Opens B)
    (hUa : U ≤ a.baseSet) (hUb : U ≤ b.baseSet) (z : U × E) :
    a.inverseOnBase U hUa z ∈ b.chart.source := by
  have hi : a.inverseOnBase U hUa z ∈ a.chart.source := a.inverseOnBase_mem_source U hUa z
  have hi' : a.inverseOnBase U hUa z ∈ (N : Set X) ∩ π ⁻¹' (a.baseSet : Set B) := ha ▸ hi
  change b.chart.source = _ at hb
  rw [hb]
  refine ⟨hi'.1, ?_⟩
  change π (a.inverseOnBase U hUa z) ∈ b.baseSet
  rw [a.projection_inverseOnBase]
  exact hUb z.1.property

/-- The actual transition of any two filling charts is a jointly invertible, zero-fixing
homeomorphism over the whole model product on every common open base. -/
def fullTransitionFamily (a b : TopologicalMicrobundleChart E s π)
    (ha : a.FillsOverBase N) (hb : b.FillsOverBase N) (U : Opens B)
    (hUa : U ≤ a.baseSet) (hUb : U ≤ b.baseSet) : TopologicalHomeomorphismFamily U E := by
  let T := a.transitionOn b U hUa hUb
  have hS : T.chart.source = univ := eq_univ_of_forall
    (fun z => inverse_mem_of_filling N a b ha hb U hUa hUb z)
  have hT : T.chart.target = univ := eq_univ_of_forall
    (fun z => inverse_mem_of_filling N b a hb ha U hUb hUa z)
  let H := T.chart.toHomeomorphOfSourceEqUnivTargetEqUniv hS hT
  exact ⟨H, fun _ => rfl, fun y => T.map_section y⟩

theorem fullTransitionFamily_apply (a b : TopologicalMicrobundleChart E s π)
    (ha : a.FillsOverBase N) (hb : b.FillsOverBase N) (U : Opens B)
    (hUa : U ≤ a.baseSet) (hUb : U ≤ b.baseSet) (y : U) (v : E) :
    (fullTransitionFamily N a b ha hb U hUa hUb).homeomorph (y, v) =
      (y, (b.chart (a.chart.symm (y.val, v))).2) := rfl

theorem fullTransitionFamily_self (a : TopologicalMicrobundleChart E s π)
    (ha : a.FillsOverBase N) (U : Opens B) (hUa : U ≤ a.baseSet) :
    fullTransitionFamily N a a ha ha U hUa hUa = 1 := by
  apply TopologicalHomeomorphismFamily.ext
  rintro ⟨y, v⟩
  have he : (a.chart (a.inverseOnBase U hUa (y, v))).2 = v :=
    congrArg (fun z : B × E => z.2) (a.chart_inverseOnBase U hUa (y, v))
  exact Prod.ext rfl he

/-- The transition cocycle holds on every vector in the whole model, including outside
the original germ ball. Group multiplication uses the actual composition order. -/
theorem fullTransitionFamily_cocycle (a b c : TopologicalMicrobundleChart E s π)
    (ha : a.FillsOverBase N) (hb : b.FillsOverBase N) (hc : c.FillsOverBase N) (U : Opens B)
    (hUa : U ≤ a.baseSet) (hUb : U ≤ b.baseSet) (hUc : U ≤ c.baseSet) :
    fullTransitionFamily N b c hb hc U hUb hUc * fullTransitionFamily N a b ha hb U hUa hUb =
      fullTransitionFamily N a c ha hc U hUa hUc := by
  apply TopologicalHomeomorphismFamily.ext
  rintro ⟨y, v⟩
  let x := a.inverseOnBase U hUa (y, v)
  have hmem : x ∈ b.chart.source := inverse_mem_of_filling N a b ha hb U hUa hUb (y, v)
  have hbase : π x = y.val := a.projection_inverseOnBase U hUa (y, v)
  have he := b.inverseOnBase_coordinates U hUb y x hmem hbase
  exact Prod.ext rfl (congrArg (fun w => (c.chart w).2) he)

end Smoothability.TopologicalMicrobundleChart
