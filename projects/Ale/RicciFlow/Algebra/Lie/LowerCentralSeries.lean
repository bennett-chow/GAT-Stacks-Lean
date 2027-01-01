/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Algebra.Lie.Nilpotent

/-! # Brackets in the lower central series

These filtration bounds apply to a Lie algebra acting on a Lie module over any
commutative ring. In the adjoint case they provide the lower central filtration
bracket bound used for rescaling nilpotent Lie algebras.
-/

namespace LieModule

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Bracketing filtration degrees `i` and `j` lands in degree `i + j + 1`.
The lower central series starts at degree zero with the whole algebra or module. -/
theorem lie_lowerCentralSeries_le (i j : ℕ) :
    ⁅lowerCentralSeries R L L i, lowerCentralSeries R L M j⁆ ≤
      lowerCentralSeries R L M (i + j + 1) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [lowerCentralSeries_succ]
    apply (LieSubmodule.lie_le_iff _ _ _).mpr
    intro x hx y hy
    rw [← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨a, ha, b, hb, rfl⟩
      rw [lie_lie]
      apply (lowerCentralSeries R L M (i + 1 + j + 1)).sub_mem
      · have hb_y := ih j (LieSubmodule.lie_mem_lie hb hy)
        have hh := LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (R := R) (L := L) a) hb_y
        simpa [← lowerCentralSeries_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hh
      · have ha_y : ⁅a, y⁆ ∈ lowerCentralSeries R L M (j + 1) := by
          rw [lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (R := R) (L := L) a) hy
        have hh := ih (j + 1) (LieSubmodule.lie_mem_lie hb ha_y)
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hh
    | zero => simp
    | add x z hx hz ihx ihz =>
      simpa [add_lie] using (lowerCentralSeries R L M (i + 1 + j + 1)).add_mem ihx ihz
    | smul a z hz ihz =>
      simpa [smul_lie] using (lowerCentralSeries R L M (i + 1 + j + 1)).smul_mem a ihz

/-- The elementwise form of `lie_lowerCentralSeries_le`. -/
theorem lie_mem_lowerCentralSeries {i j : ℕ} {x : L} {m : M}
    (hx : x ∈ lowerCentralSeries R L L i)
    (hm : m ∈ lowerCentralSeries R L M j) :
    ⁅x, m⁆ ∈ lowerCentralSeries R L M (i + j + 1) :=
  lie_lowerCentralSeries_le i j (LieSubmodule.lie_mem_lie hx hm)

end LieModule
