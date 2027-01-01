/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ChernTransgression.ExteriorCalculus
import Mathlib.GroupTheory.Perm.Fin

/-! The native exterior product of scalar forms in the degrees needed by Cartan's
second structure equation and its hypersurface boundary term. -/
noncomputable section
open ContinuousAlternatingMap
namespace DifferentialGeometry.FourManifold.Chern

private theorem sum_perms_succ {n : ℕ} (f : Equiv.Perm (Fin (n + 1)) → ℝ) :
    ∑ σ, f σ = ∑ i, ∑ τ, f (Equiv.Perm.decomposeFin.symm (i,τ)) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm f, Fintype.sum_prod_type]

private theorem sum_perms_two (f : Equiv.Perm (Fin 2) → ℝ) :
    ∑ σ, f σ = f 1 + f (Equiv.swap 0 1) := by
  rw [sum_perms_succ]
  simp [Fin.sum_univ_two, show (default : Equiv.Perm (Fin 1)) = 1 from Subsingleton.elim ..]
  rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The exterior product on an ordered pair of actual vectors. -/
theorem wedge_one_one (A B : V [⋀^Fin 1]→L[ℝ] ℝ) (u v : V) :
    wedgeProduct A B (ContinuousLinearMap.mul ℝ ℝ) ![u,v] =
      A (fun _ => u) * B (fun _ => v) - A (fun _ => v) * B (fun _ => u) := by
  have h := factorial_nsmul_wedge_product_eq_alternatization A B (ContinuousLinearMap.mul ℝ ℝ)
    ![u,v]
  rw [MultilinearMap.alternatization_apply, sum_perms_two] at h
  simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide),
    MultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.coe_coe,
    tensorProductMap_apply, ContinuousLinearMap.mul_apply', Nat.factorial_one, mul_one] at h
  have e₁ : (fun i => ![u,v] ((1 : Equiv.Perm (Fin 2)) i)) ∘ Fin.castAdd 1 =
      (fun _ : Fin 1 => u) := by
    funext a; fin_cases a; rfl
  have e₂ : (fun i => ![u,v] ((1 : Equiv.Perm (Fin 2)) i)) ∘ Fin.natAdd 1 =
      (fun _ : Fin 1 => v) := by
    funext a; fin_cases a; rfl
  have e₃ : (fun i => ![u,v] (Equiv.swap 0 1 i)) ∘ Fin.castAdd 1 =
      (fun _ : Fin 1 => v) := by
    funext a; fin_cases a; simp
  have e₄ : (fun i => ![u,v] (Equiv.swap 0 1 i)) ∘ Fin.natAdd 1 =
      (fun _ : Fin 1 => u) := by
    funext a; fin_cases a; simp
  simp only [e₁, e₂, e₃, e₄] at h
  simpa [sub_eq_add_neg, Units.smul_def] using h

private theorem signed_triple (A : Fin 3 → ℝ) (B : Fin 3 → Fin 3 → ℝ)
    (hs : ∀ i j, B i j = -B j i) :
    (∑ σ : Equiv.Perm (Fin 3), σ.sign • (A (σ 0) * B (σ 1) (σ 2))) =
      2 * (A 0 * B 1 2 + A 1 * B 2 0 + A 2 * B 0 1) := by
  rw [sum_perms_succ]
  simp only [Fin.sum_univ_three, sum_perms_two]
  have he (p : Fin 3) (σ : Equiv.Perm (Fin 2)) :
      Equiv.Perm.decomposeFin.symm (p,σ) (2 : Fin 3) = Equiv.swap 0 p (σ 1).succ :=
    Equiv.Perm.decomposeFin_symm_apply_succ σ p (1 : Fin 2)
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_one,
    he, Equiv.Perm.decomposeFin.symm_sign, Equiv.Perm.sign_one,
    Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide), Units.smul_def]
  norm_num [Equiv.swap_apply_def]
  rw [hs 2 1,hs 0 2,hs 1 0]
  ring

/-- The native wedge of a one-form and a two-form on an ordered tangent triple. -/
theorem wedge_one_two (A : V [⋀^Fin 1]→L[ℝ] ℝ) (B : V [⋀^Fin 2]→L[ℝ] ℝ) (z : Fin 3 → V) :
    wedgeProduct A B (ContinuousLinearMap.mul ℝ ℝ) z =
      A (fun _ => z 0) * B ![z 1,z 2] + A (fun _ => z 1) * B ![z 2,z 0] +
        A (fun _ => z 2) * B ![z 0,z 1] := by
  let a (i : Fin 3) := A (fun _ => z i)
  let b (i j : Fin 3) := B ![z i,z j]
  have hb (i j) : b i j = -b j i := by
    have h := B.toAlternatingMap.map_swap ![z j,z i] (show (0 : Fin 2) ≠ 1 by decide)
    have hh : ![z j,z i] ∘ Equiv.swap (0 : Fin 2) 1 = ![z i,z j] := by
      funext k; fin_cases k <;> simp
    rw [hh] at h
    exact h
  have he (σ : Equiv.Perm (Fin 3)) :
      ((tensorProductMap A B (ContinuousLinearMap.mul ℝ ℝ)).toMultilinearMap.domDomCongr σ) z =
        a (σ 0) * b (σ 1) (σ 2) := by
    rw [MultilinearMap.domDomCongr_apply]
    change tensorProductMap A B _ (z ∘ σ) = _
    rw [tensorProductMap_apply]
    change A _ * B _ = A _ * B _
    congr 1 <;> congr 1 <;> funext k <;> fin_cases k <;> rfl
  have h := factorial_nsmul_wedge_product_eq_alternatization A B (ContinuousLinearMap.mul ℝ ℝ) z
  rw [MultilinearMap.alternatization_apply] at h
  simp only [he] at h
  rw [signed_triple a b hb] at h
  norm_num [Nat.factorial,a,b] at h
  linarith

end DifferentialGeometry.FourManifold.Chern
