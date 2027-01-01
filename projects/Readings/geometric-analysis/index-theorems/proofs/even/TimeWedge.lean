import DifferentialGeometry.Tensor.Alternating.Wedge
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-! Evaluation of a one-form wedged with a spatial form on a time-first frame. -/
noncomputable section
open ContinuousAlternatingMap
namespace IndexTheory.EvenRank
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

theorem time_wedge (α : V [⋀^Fin 1]→L[ℝ] ℝ) (β : V [⋀^Fin n]→L[ℝ] ℝ)
    (w : V) (v : Fin n → V) (hv : ∀ i, α (fun _ => v i) = 0) :
    domDomCongr Fin.finAddCongr (wedgeProduct α β (ContinuousLinearMap.mul ℝ ℝ))
      (Fin.cons w v) = α (fun _ => w) * β v := by
  let e : Fin (n+1) ≃ Fin (1+n) := Fin.finAddCongr
  let f : Equiv.Perm (Fin (n+1)) → ℝ := fun σ =>
    Equiv.Perm.sign σ • (α (fun _ => (Fin.cons w v : Fin (n+1) → V) (σ 0)) * β (fun i => (Fin.cons w v : Fin (n+1) → V) (σ i.succ)))
  have hs : (∑ σ, f σ) = (n.factorial : ℝ) * (α (fun _ => w) * β v) := by
    rw [Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : Fin (n+1))]
    · have hf (τ : Equiv.Perm (Fin n)) :
          f (Equiv.Perm.decomposeFin.symm (0,τ)) = α (fun _ => w) * β v := by
        have hb : β (fun i => v (τ i)) = Equiv.Perm.sign τ • β v := β.map_perm v τ
        simp only [f, Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
          Equiv.swap_self, Equiv.refl_apply, Fin.cons_zero, Fin.cons_succ, hb,
          Equiv.Perm.decomposeFin.symm_sign]
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h|h <;> simp [h]
      change ∑ τ, f (Equiv.Perm.decomposeFin.symm (0,τ)) = _
      simp [hf, Fintype.card_perm]
    · intro i _ hi
      refine Finset.sum_eq_zero fun τ _ => ?_
      change f (Equiv.Perm.decomposeFin.symm (i,τ)) = 0
      obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
      simp [f, Equiv.Perm.decomposeFin_symm_apply_zero, hv]
    · simp
  rw [domDomCongr_apply, wedge_product_eq_alternatization, MultilinearMap.alternatization_apply]
  let z : Fin (1+n) → V := (Fin.cons w v : Fin (n+1) → V) ∘ ⇑(Fin.finAddCongr (m := 1) (n := n))
  have ha : ∀ σ : Equiv.Perm (Fin (n+1)),
      Equiv.Perm.sign (e.permCongr σ) •
        tensorProductMap α β (ContinuousLinearMap.mul ℝ ℝ) (z ∘ (e.permCongr σ)) = f σ := by
    intro σ
    rw [Equiv.Perm.sign_permCongr, tensorProductMap_apply, ContinuousLinearMap.mul_apply']
    have hl : z ∘ (e.permCongr σ) ∘ Fin.castAdd n = (fun _ : Fin 1 => (Fin.cons w v : Fin (n+1) → V) (σ 0)) := by
      funext i
      fin_cases i
      rfl
    have hr : z ∘ (e.permCongr σ) ∘ Fin.natAdd 1 = (fun i => (Fin.cons w v : Fin (n+1) → V) (σ i.succ)) := by
      funext i
      have hj : e.symm (Fin.natAdd 1 i) = i.succ := by ext; exact Nat.add_comm 1 i.val
      change (Fin.cons w v : Fin (n+1) → V) (e.symm (e (σ (e.symm (Fin.natAdd 1 i))))) = _
      rw [hj, e.symm_apply_apply]
    rw [Function.comp_assoc, hl, Function.comp_assoc, hr]
  rw [← Equiv.sum_comp e.permCongr]
  change ((↑(Nat.factorial 1 * n.factorial) : ℝ))⁻¹ •
    (∑ σ, Equiv.Perm.sign (e.permCongr σ) •
      tensorProductMap α β (ContinuousLinearMap.mul ℝ ℝ) (z ∘ (e.permCongr σ))) = _
  simp only [ha, hs, Nat.factorial_one, one_mul, smul_eq_mul]
  exact inv_mul_cancel_left₀ (by positivity) _
end IndexTheory.EvenRank
