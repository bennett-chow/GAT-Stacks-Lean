/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Tactic

/-! Subtracting a combination of the other vectors preserves the actual exterior product. -/
noncomputable section
open Finset
namespace AlternatingMap
variable {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]

/-- A shear in the distinguished slot preserves an alternating map exactly,
even when the remaining frame is degenerate or empty. -/
theorem map_cons_sub_sum_smul {n : ℕ} (f : E [⋀^Fin (n + 1)]→ₗ[R] F)
    (u : Fin n → E) (w : E) (c : Fin n → R) :
    f (Fin.cons (w - ∑ b, c b • u b) u) = f (Fin.cons w u) := by
  classical
  have hs : f (Function.update (Fin.cons w u) 0 (∑ b, c b • u b)) = 0 := by
    rw [f.map_update_sum]
    apply Finset.sum_eq_zero
    intro b _
    rw [f.map_update_smul]
    have hz := f.map_update_self (Fin.cons w u)
      (i := 0) (j := b.succ) (Fin.succ_ne_zero b).symm
    simpa only [Fin.cons_succ, smul_zero] using congrArg (fun z => c b • z) hz
  rw [← Fin.update_cons_zero (α := fun _ : Fin (n + 1) => E) w u (w - ∑ b, c b • u b),
    f.map_update_sub, Fin.update_cons_zero, hs, sub_zero]
end AlternatingMap

namespace exteriorPower
variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]

/-- The canonical exterior product is exactly unchanged by subtracting a
linear combination of the remaining frame from the distinguished vector. -/
theorem ιMulti_cons_sub_sum_smul {n : ℕ} (u : Fin n → E) (w : E) (c : Fin n → R) :
    ιMulti R (n + 1) (Fin.cons (w - ∑ b, c b • u b) u) =
      ιMulti R (n + 1) (Fin.cons w u) :=
  (ιMulti R (n + 1)).map_cons_sub_sum_smul u w c
end exteriorPower
