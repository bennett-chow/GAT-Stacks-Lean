/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.GaussBonnet.Pfaffian
import DifferentialGeometry.Tensor.Alternating.Wedge
import Mathlib.GroupTheory.Perm.Fin

/-! Evaluation of the actual exterior product of two two-forms on a four-frame. -/
noncomputable section
open ContinuousAlternatingMap
namespace DifferentialGeometry.FourManifold

private def signedSum {n : ℕ} (f : (Fin n → Fin n) → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), σ.sign • f σ

private theorem signed_sum_successor {n : ℕ} (f : (Fin (n + 1) → Fin (n + 1)) → ℝ) :
    signedSum f =
      ∑ i : Fin (n + 1), (if i = 0 then (1 : ℝ) else -1) *
        signedSum (fun τ : Fin n → Fin n =>
          f (Fin.cons i (fun j => Equiv.swap 0 i (τ j).succ))) := by
  unfold signedSum
  classical
  have he (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
      ⇑(Equiv.Perm.decomposeFin.symm (i,τ)) =
        Fin.cons i (fun j => Equiv.swap 0 i (τ j).succ) := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a <;> simp
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm
    (fun σ : Equiv.Perm (Fin (n + 1)) => σ.sign • f σ), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.Perm.decomposeFin.symm_sign, he, mul_smul, Finset.mul_sum]
  by_cases h : i = 0 <;> simp [h]

private theorem signed_sum_one (f : (Fin 1 → Fin 1) → ℝ) :
    signedSum f = f id := by
  unfold signedSum
  rw [Fintype.sum_unique, show (default : Equiv.Perm (Fin 1)) = 1 from Subsingleton.elim ..]
  simp

private theorem cons_2_1 (a : Fin 2) (f : Fin 1 → Fin 2) :
    Fin.cons (α := fun _ : Fin 2 => Fin 2) a f 1 = f 0 := rfl

private theorem cons_3_1 (a : Fin 3) (f : Fin 2 → Fin 3) :
    Fin.cons (α := fun _ : Fin 3 => Fin 3) a f 1 = f 0 := rfl

private theorem cons_3_2 (a : Fin 3) (f : Fin 2 → Fin 3) :
    Fin.cons (α := fun _ : Fin 3 => Fin 3) a f 2 = f 1 := rfl

private theorem cons_4_1 (a : Fin 4) (f : Fin 3 → Fin 4) :
    Fin.cons (α := fun _ : Fin 4 => Fin 4) a f 1 = f 0 := rfl

private theorem cons_4_2 (a : Fin 4) (f : Fin 3 → Fin 4) :
    Fin.cons (α := fun _ : Fin 4 => Fin 4) a f 2 = f 1 := rfl

private theorem cons_4_3 (a : Fin 4) (f : Fin 3 → Fin 4) :
    Fin.cons (α := fun _ : Fin 4 => Fin 4) a f 3 = f 2 := rfl

private theorem signed_sum_pairs (A B : Fin 4 → Fin 4 → ℝ)
    (hA : ∀ i j, A i j = -A j i) (hB : ∀ i j, B i j = -B j i) :
    (∑ σ : Equiv.Perm (Fin 4), σ.sign • (A (σ 0) (σ 1) * B (σ 2) (σ 3))) =
      4 * wedgeTwoOnFourFrame A B := by
  change signedSum (fun t : Fin 4 → Fin 4 => A (t 0) (t 1) * B (t 2) (t 3)) = _
  rw [signed_sum_successor (n := 3)]
  simp_rw [signed_sum_successor (n := 2), signed_sum_successor (n := 1), signed_sum_one]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  norm_num [cons_4_1, cons_4_2, cons_4_3, cons_3_1, cons_3_2, cons_2_1,
    Equiv.swap_apply_def, wedgeTwoOnFourFrame]
  rw [hA 1 0,hA 2 0,hA 3 0,hA 2 1,hA 3 1,hA 3 2,
    hB 1 0,hB 2 0,hB 3 0,hB 2 1,hB 3 1,hB 3 2]
  ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The coefficients of a two-form on a tuple of vectors. -/
def frameTwoForm (A : V [⋀^Fin 2]→L[ℝ] ℝ) (b : Fin 4 → V) (i j : Fin 4) : ℝ :=
  A ![b i,b j]

theorem frameTwoForm_skew (A : V [⋀^Fin 2]→L[ℝ] ℝ) (b : Fin 4 → V) (i j : Fin 4) :
    frameTwoForm A b i j = -frameTwoForm A b j i := by
  have h := A.toAlternatingMap.map_swap ![b j,b i] (show (0 : Fin 2) ≠ 1 by decide)
  have e : ![b j,b i] ∘ Equiv.swap (0 : Fin 2) 1 = ![b i,b j] := by
    funext a; fin_cases a <;> simp
  rw [e] at h
  exact h

/-- The six increasing shuffles compute the native continuous exterior product. -/
theorem wedge_two_apply_four_frame (A B : V [⋀^Fin 2]→L[ℝ] ℝ) (b : Fin 4 → V) :
    wedgeProduct A B (ContinuousLinearMap.mul ℝ ℝ) b =
      wedgeTwoOnFourFrame (frameTwoForm A b) (frameTwoForm B b) := by
  have h := factorial_nsmul_wedge_product_eq_alternatization A B (ContinuousLinearMap.mul ℝ ℝ) b
  rw [MultilinearMap.alternatization_apply] at h
  have hh (σ : Equiv.Perm (Fin 4)) :
      ((tensorProductMap A B (ContinuousLinearMap.mul ℝ ℝ)).toMultilinearMap.domDomCongr σ) b =
        frameTwoForm A b (σ 0) (σ 1) * frameTwoForm B b (σ 2) (σ 3) := by
    rw [MultilinearMap.domDomCongr_apply]
    change tensorProductMap A B _ (b ∘ σ) = _
    rw [tensorProductMap_apply]
    change A _ * B _ = A _ * B _
    congr 1 <;> congr 1 <;> funext a <;> fin_cases a <;> rfl
  simp only [hh] at h
  rw [signed_sum_pairs _ _ (frameTwoForm_skew A b) (frameTwoForm_skew B b)] at h
  norm_num [Nat.factorial] at h
  linarith

end DifferentialGeometry.FourManifold
