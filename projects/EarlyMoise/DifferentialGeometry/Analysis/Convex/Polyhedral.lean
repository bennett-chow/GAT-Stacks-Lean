import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Topology.Algebra.Ring.Real

namespace DifferentialGeometry

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

def IsConvexPolyhedron (s : Set E) : Prop :=
  ∃ A : Set (E →ᴬ[ℝ] ℝ), A.Finite ∧ s = {x | ∀ a ∈ A, a x ≤ 0}

namespace IsConvexPolyhedron

theorem univ : IsConvexPolyhedron (Set.univ : Set E) := by
  refine ⟨∅, Set.finite_empty, ?_⟩
  simp

theorem halfSpace_le (a : E →ᴬ[ℝ] ℝ) (c : ℝ) :
    IsConvexPolyhedron {x | a x ≤ c} := by
  refine ⟨{a - ContinuousAffineMap.const ℝ E c}, Set.finite_singleton _, ?_⟩
  ext x
  simp [ContinuousAffineMap.sub_apply]

theorem empty : IsConvexPolyhedron (∅ : Set E) := by
  simpa only [ContinuousAffineMap.coe_const, Function.const_apply,
    not_le.mpr (zero_lt_one : (0 : ℝ) < 1), Set.ofPred_false]
    using halfSpace_le (ContinuousAffineMap.const ℝ E (1 : ℝ)) 0

theorem inter {s t : Set E} (hs : IsConvexPolyhedron s) (ht : IsConvexPolyhedron t) :
    IsConvexPolyhedron (s ∩ t) := by
  obtain ⟨A, hA, rfl⟩ := hs
  obtain ⟨B, hB, rfl⟩ := ht
  refine ⟨A ∪ B, hA.union hB, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, or_imp, forall_and]

theorem finite_biInter {ι : Type*} {I : Set ι} (hI : I.Finite) {s : ι → Set E}
    (hs : ∀ i ∈ I, IsConvexPolyhedron (s i)) :
    IsConvexPolyhedron (⋂ i ∈ I, s i) := by
  classical
  induction I, hI using Set.Finite.induction_on with
  | empty => simpa using (univ (E := E))
  | @insert i I hi hI ih =>
    rw [Set.biInter_insert]
    exact (hs i (Set.mem_insert i I)).inter (ih fun j hj => hs j (Set.mem_insert_of_mem i hj))

theorem iInter {ι : Type*} [Finite ι] {s : ι → Set E}
    (hs : ∀ i, IsConvexPolyhedron (s i)) : IsConvexPolyhedron (⋂ i, s i) := by
  simpa using finite_biInter (Set.toFinite (Set.univ : Set ι)) (fun i _ => hs i)

theorem preimage {s : Set F} (hs : IsConvexPolyhedron s) (f : E →ᴬ[ℝ] F) :
    IsConvexPolyhedron (f ⁻¹' s) := by
  obtain ⟨A, hA, rfl⟩ := hs
  refine ⟨(fun a => a.comp f) '' A, hA.image _, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.forall_mem_image,
    ContinuousAffineMap.comp_apply]

theorem isClosed {s : Set E} (hs : IsConvexPolyhedron s) : IsClosed s := by
  obtain ⟨A, _, rfl⟩ := hs
  have h : {x | ∀ a ∈ A, a x ≤ 0} = ⋂ a ∈ A, {x | a x ≤ 0} := by
    ext x
    simp
  rw [h]
  exact isClosed_biInter fun a _ => isClosed_le a.continuous continuous_const

theorem convex {s : Set E} (hs : IsConvexPolyhedron s) : Convex ℝ s := by
  obtain ⟨A, _, rfl⟩ := hs
  have h : {x | ∀ a ∈ A, a x ≤ 0} = ⋂ a ∈ A, {x | a x ≤ 0} := by
    ext x
    simp
  rw [h]
  exact convex_iInter fun a => convex_iInter fun _ =>
    (convex_Iic (0 : ℝ)).affine_preimage a.toAffineMap

end IsConvexPolyhedron

end DifferentialGeometry
