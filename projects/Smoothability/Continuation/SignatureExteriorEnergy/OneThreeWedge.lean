import Continuation.SignatureTwoFormCoordinates.Wedge
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-! The original one-by-three wedge in ordered coordinates. -/
noncomputable section
open scoped BigOperators
open ContinuousAlternatingMap

namespace IndexTheory
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem sum_perm_four {n : ℕ} (f : Equiv.Perm (Fin (n + 1)) → ℝ) :
    ∑ σ, f σ = ∑ i : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
      f (Equiv.Perm.decomposeFin.symm (i, τ)) := by
  rw [Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type]
  rfl

private theorem triple_swap_first (β : V [⋀^Fin 3]→L[ℝ] ℝ) (x y z : V) :
    β ![y,x,z] = -β ![x,y,z] := by
  have h := β.map_swap (v := ![x,y,z]) (i := (0 : Fin 3)) (j := 1) (by decide)
  have he : (![x,y,z] ∘ Equiv.swap 0 1) = ![y,x,z] := by
    funext i
    fin_cases i <;> rfl
  rwa [he] at h

private theorem triple_swap_last (β : V [⋀^Fin 3]→L[ℝ] ℝ) (x y z : V) :
    β ![x,z,y] = -β ![x,y,z] := by
  have h := β.map_swap (v := ![x,y,z]) (i := (1 : Fin 3)) (j := 2) (by decide)
  have he : (![x,y,z] ∘ Equiv.swap 1 2) = ![x,z,y] := by
    funext i
    fin_cases i <;> rfl
  rwa [he] at h

private theorem triple_permutations (β : V [⋀^Fin 3]→L[ℝ] ℝ) (x y z : V) :
    β ![y,x,z] = -β ![x,y,z] ∧ β ![x,z,y] = -β ![x,y,z] ∧
    β ![y,z,x] = β ![x,y,z] ∧ β ![z,x,y] = β ![x,y,z] ∧
    β ![z,y,x] = -β ![x,y,z] := by
  have h₁ := triple_swap_first β x y z
  have h₂ := triple_swap_last β x y z
  have h₃ : β ![y,z,x] = β ![x,y,z] := by
    rw [triple_swap_last β y x z, h₁, neg_neg]
  have h₄ : β ![z,x,y] = β ![x,y,z] := by
    rw [triple_swap_first β x z y, h₂, neg_neg]
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  rw [triple_swap_first β y z x, h₃]

private theorem tensorProduct_one_three
    (α : V [⋀^Fin 1]→L[ℝ] ℝ) (β : V [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin 4 → V) :
    tensorProductMap α β (ContinuousLinearMap.mul ℝ ℝ) v =
      α ![v 0] * β ![v 1,v 2,v 3] := by
  rw [tensorProductMap_apply, ContinuousLinearMap.mul_apply']
  congr 1
  · congr 1
    funext i
    fin_cases i
    rfl
  · congr 1
    funext i
    fin_cases i <;> rfl

private theorem decompose_apply_two {n : ℕ}
    (i : Fin (n + 3)) (τ : Equiv.Perm (Fin (n + 2))) :
    Equiv.Perm.decomposeFin.symm (i,τ) 2 = Equiv.swap 0 i (τ 1).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ τ i 1

private theorem decompose_apply_three {n : ℕ}
    (i : Fin (n + 4)) (τ : Equiv.Perm (Fin (n + 3))) :
    Equiv.Perm.decomposeFin.symm (i,τ) 3 = Equiv.swap 0 i (τ 2).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ τ i 2

/-- The coordinate formula for a one-form wedged with a three-form. -/
theorem wedge_one_three_apply (α : V [⋀^Fin 1]→L[ℝ] ℝ)
    (β : V [⋀^Fin 3]→L[ℝ] ℝ) (e : Fin 4 → V) :
    wedgeProduct α β (ContinuousLinearMap.mul ℝ ℝ) e =
      α ![e 0] * β ![e 1,e 2,e 3] - α ![e 1] * β ![e 0,e 2,e 3] +
      α ![e 2] * β ![e 0,e 1,e 3] - α ![e 3] * β ![e 0,e 1,e 2] := by
  rw [wedge_product_eq_alternatization, MultilinearMap.alternatization_apply]
  simp_rw [MultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.coe_coe,
    tensorProduct_one_three]
  simp only [sum_perm_four]
  simp [Fin.sum_univ_succ, Equiv.Perm.decomposeFin.symm_sign,
    Equiv.Perm.decomposeFin_symm_apply_zero, decompose_apply_two, decompose_apply_three,
    Equiv.swap_apply_def]
  obtain ⟨h00, h01, h02, h03, h04⟩ := triple_permutations β (e 0) (e 1) (e 2)
  obtain ⟨h10, h11, h12, h13, h14⟩ := triple_permutations β (e 0) (e 1) (e 3)
  obtain ⟨h20, h21, h22, h23, h24⟩ := triple_permutations β (e 0) (e 2) (e 3)
  obtain ⟨h30, h31, h32, h33, h34⟩ := triple_permutations β (e 1) (e 2) (e 3)
  simp only [h00, h01, h02, h03, h04, h10, h11, h12, h13, h14,
    h20, h21, h22, h23, h24, h30, h31, h32, h33, h34]
  norm_num [Nat.factorial]
  ring

end IndexTheory
