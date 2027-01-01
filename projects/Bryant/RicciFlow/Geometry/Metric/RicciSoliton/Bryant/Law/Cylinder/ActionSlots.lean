/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! # Slot permutation in the curvature action

The four contracted indices in a metric double trace appear in equal pairs.
This permutation sends them to the curvature and differentiated-tensor factors
and moves the original covariant slot acted on by curvature into its place. -/

namespace BryantLaw
/-- The permutation encoding the curvature action at the slot `q`. -/
def actionPermutation {k : ℕ} (q : Fin k) : Fin (4 + (k + 1)) ≃ Fin (((k + 1) + 2) + 2) :=
  let n := k + 5
  let a (m : ℕ) (hm : m < n) : Fin n := ⟨m,hm⟩
  let t := a (5 + q.val) (by dsimp [n]; omega)
  (finCongr (by omega)).trans <|
    ((Equiv.swap (a 1 (by dsimp [n]; omega)) (a 4 (by dsimp [n]; omega))).trans
      (Equiv.swap (a 2 (by dsimp [n]; omega)) (a 3 (by dsimp [n]; omega)))).trans
        (Equiv.swap (a 3 (by dsimp [n]; omega)) t)

private theorem perm_value {k : ℕ} (q : Fin k) (m : Fin (4 + (k + 1))) :
    (actionPermutation q m).val = if m.val = 1 then 4 else if m.val = 4 then 1
      else if m.val = 2 then 5 + q.val else if m.val = 3 then 2
      else if m.val = 5 + q.val then 3 else m.val := by
  dsimp only [actionPermutation,Equiv.trans_apply]
  simp only [Equiv.swap_apply_def,Fin.ext_iff]
  split_ifs <;> simp_all <;> omega

/-- Read back both factors of the double contraction. The pairing convention
here lists the twice-repeated inner index first. -/
theorem actionPermutation_slots {k : ℕ} {V : Type*} (q : Fin k)
    (i j v : V) (vs : Fin k → V) :
    let S : Fin (((k + 1) + 2) + 2) → V :=
      Fin.cons j (Fin.cons j (Fin.cons i (Fin.cons i (Fin.cons v vs))))
    let W := S ∘ actionPermutation q
    (W ∘ Fin.castAdd (k + 1) = ![j,v,vs q,i]) ∧
      (W ∘ Fin.natAdd 4 = Fin.cons j (Function.update vs q i)) := by
  let S : Fin (((k + 1) + 2) + 2) → V :=
    Fin.cons j (Fin.cons j (Fin.cons i (Fin.cons i (Fin.cons v vs))))
  dsimp only
  constructor
  · funext a
    fin_cases a
    · have h : actionPermutation q (Fin.castAdd (k + 1) 0) = 0 := by
        apply Fin.ext
        simp [perm_value]
        omega
      change S (actionPermutation q (Fin.castAdd (k + 1) (0 : Fin 4))) = j
      rw [h]
      rfl
    · have h : actionPermutation q (Fin.castAdd (k + 1) 1) =
          (0 : Fin (k + 1)).succ.succ.succ.succ := by
        apply Fin.ext
        simp [perm_value,Fin.val_succ]
      change S (actionPermutation q (Fin.castAdd (k + 1) (1 : Fin 4))) = v
      rw [h]
      rfl
    · have h : actionPermutation q (Fin.castAdd (k + 1) 2) = q.succ.succ.succ.succ.succ := by
        apply Fin.ext
        simp [perm_value,Fin.val_succ]
        omega
      change S (actionPermutation q (Fin.castAdd (k + 1) (2 : Fin 4))) = vs q
      rw [h]
      rfl
    · have h : actionPermutation q (Fin.castAdd (k + 1) 3) = (0 : Fin (k + 3)).succ.succ := by
        apply Fin.ext
        simp [perm_value, Nat.mod_eq_of_lt (show 2 < k + 1 + 2 + 2 by omega)]
      change S (actionPermutation q (Fin.castAdd (k + 1) (3 : Fin 4))) = i
      rw [h]
      rfl
  · funext a
    cases a using Fin.cases with
    | zero =>
      have h : actionPermutation q (Fin.natAdd 4 (0 : Fin (k + 1))) = (0 : Fin (k + 4)).succ := by
        apply Fin.ext
        simp [perm_value]
      simp only [Function.comp_apply,h,Fin.cons_succ,Fin.cons_zero]
    | succ a =>
      by_cases h : a = q
      · subst a
        have hh : actionPermutation q (Fin.natAdd 4 q.succ) = (0 : Fin (k + 2)).succ.succ.succ := by
          apply Fin.ext
          rw [perm_value]
          simp only [Fin.val_natAdd,Fin.val_succ,Fin.val_zero]
          split_ifs <;> omega
        simp only [Function.comp_apply,hh,Fin.cons_succ,Fin.cons_zero,Function.update_self]
      · have hh : actionPermutation q (Fin.natAdd 4 a.succ) = a.succ.succ.succ.succ.succ := by
          apply Fin.ext
          rw [perm_value]
          simp only [Fin.val_natAdd,Fin.val_succ]
          have hn := Fin.val_ne_of_ne h
          split_ifs <;> omega
        simp [Function.comp_def,hh,Function.update_of_ne h]

end BryantLaw
