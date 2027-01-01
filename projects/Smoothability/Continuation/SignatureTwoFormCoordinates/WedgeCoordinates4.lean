import Continuation.SignatureTwoFormCoordinates.Wedge
import Continuation.SignatureCurvatureAlgebra.CurvatureTensor4
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-! Original six-coordinate formulas for actual continuous two-forms. -/

namespace IndexTheory

noncomputable section
open scoped BigOperators
open ContinuousAlternatingMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem sum_perm_succ {n : ℕ} (f : Equiv.Perm (Fin (n + 1)) → ℝ) :
    ∑ σ, f σ = ∑ i : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
      f (Equiv.Perm.decomposeFin.symm (i, τ)) := by
  rw [Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type]
  rfl

theorem twoForm_swap (α : V [⋀^Fin 2]→L[ℝ] ℝ) (v w : V) :
    α ![w, v] = -α ![v, w] := by
  have h := α.map_swap (v := ![v, w]) (i := (0 : Fin 2)) (j := 1) (by decide)
  have hv : (![v, w] ∘ Equiv.swap 0 1) = ![w, v] := by
    funext a
    fin_cases a <;> rfl
  rw [hv] at h
  exact h

private theorem tensorProductMap_apply_four
    (α β : V [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → V) :
    tensorProductMap α β (ContinuousLinearMap.mul ℝ ℝ) v =
      α ![v 0, v 1] * β ![v 2, v 3] := by
  rw [tensorProductMap_apply, ContinuousLinearMap.mul_apply']
  congr 1
  · congr 1
    funext i
    fin_cases i <;> rfl
  · congr 1
    funext i
    fin_cases i <;> rfl

private theorem decomposeFin_apply_two {n : ℕ}
    (i : Fin (n + 3)) (τ : Equiv.Perm (Fin (n + 2))) :
    Equiv.Perm.decomposeFin.symm (i, τ) 2 = Equiv.swap 0 i (τ 1).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ τ i 1

private theorem decomposeFin_apply_three {n : ℕ}
    (i : Fin (n + 4)) (τ : Equiv.Perm (Fin (n + 3))) :
    Equiv.Perm.decomposeFin.symm (i, τ) 3 = Equiv.swap 0 i (τ 2).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ τ i 2

theorem wedge_two_two_apply (α β : V [⋀^Fin 2]→L[ℝ] ℝ) (e : Fin 4 → V) :
    (wedgeProduct α β (ContinuousLinearMap.mul ℝ ℝ)) e =
      α ![e 0, e 1] * β ![e 2, e 3] - α ![e 0, e 2] * β ![e 1, e 3] +
      α ![e 0, e 3] * β ![e 1, e 2] + α ![e 1, e 2] * β ![e 0, e 3] -
      α ![e 1, e 3] * β ![e 0, e 2] + α ![e 2, e 3] * β ![e 0, e 1] := by
  rw [wedge_product_eq_alternatization, MultilinearMap.alternatization_apply]
  simp_rw [MultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.coe_coe,
    tensorProductMap_apply_four]
  simp only [sum_perm_succ]
  simp [Fin.sum_univ_succ, Equiv.Perm.decomposeFin.symm_sign,
    Equiv.Perm.decomposeFin_symm_apply_zero, decomposeFin_apply_two, decomposeFin_apply_three,
    Equiv.swap_apply_def]
  simp only [twoForm_swap α (e 0) (e 1), twoForm_swap α (e 0) (e 2),
    twoForm_swap α (e 0) (e 3), twoForm_swap α (e 1) (e 2),
    twoForm_swap α (e 1) (e 3), twoForm_swap α (e 2) (e 3),
    twoForm_swap β (e 0) (e 1), twoForm_swap β (e 0) (e 2),
    twoForm_swap β (e 0) (e 3), twoForm_swap β (e 1) (e 2),
    twoForm_swap β (e 1) (e 3), twoForm_swap β (e 2) (e 3)]
  ring

/-- Values of a two-form on the six increasingly ordered pairs of a four-frame. -/
def twoFormCoordinates (α : V [⋀^Fin 2]→L[ℝ] ℝ) (e : Fin 4 → V) : Fin 6 → ℝ :=
  fun p => α ![e (CurvatureCoordinates4.pairLeft p), e (CurvatureCoordinates4.pairRight p)]

theorem wedgeTop_twoFormCoordinates
    (α β : V [⋀^Fin 2]→L[ℝ] ℝ) (e : Fin 4 → V) :
    CurvatureCoordinates4.wedgeTop (twoFormCoordinates α e) (twoFormCoordinates β e) =
      (wedgeProduct α β (ContinuousLinearMap.mul ℝ ℝ)) e := by
  rw [wedge_two_two_apply]
  rfl

end
end IndexTheory
