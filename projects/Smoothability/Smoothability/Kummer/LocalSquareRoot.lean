/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Holomorphic square roots locally at every nonzero complex number -/

public section
noncomputable section

open Set Topology
open scoped ContDiff

namespace Smoothability.Kummer

theorem complex_sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  exact Complex.cpow_nat_inv_pow z (by decide : (2 : ℕ) ≠ 0)

/-- Rescaling the principal branch to a neighbourhood of one gives a square
root smooth at any specified nonzero point, with an exact square equation. -/
theorem exists_holomorphic_squareRoot_at (s : ℂ) (hs : s ≠ 0) :
    ∃ f : ℂ → ℂ, ContDiffAt ℂ ∞ f s ∧ ∀ z, f z ^ 2 = z := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq s (by decide : 0 < 2)
  let f : ℂ → ℂ := fun z => a * Complex.sqrt (z / s)
  have hroot : ContDiffAt ℂ ∞ Complex.sqrt 1 :=
    (Complex.differentiableOn_sqrt.contDiffOn Complex.isOpen_slitPlane).contDiffAt
      (Complex.isOpen_slitPlane.mem_nhds (by simp))
  have hroot' : ContDiffAt ℂ ∞ Complex.sqrt (s / s) := by
    rw [div_self hs]
    exact hroot
  have hdiv : ContDiffAt ℂ ∞ (fun z : ℂ => z / s) s :=
    contDiffAt_id.div contDiffAt_const hs
  have hcomp : ContDiffAt ℂ ∞ (fun z : ℂ => Complex.sqrt (z / s)) s :=
    hroot'.comp s (f := fun z : ℂ => z / s) hdiv
  refine ⟨f, contDiffAt_const.mul hcomp, ?_⟩
  intro z
  change (a * Complex.sqrt (z / s)) ^ 2 = z
  rw [mul_pow, ha, complex_sqrt_sq]
  exact mul_div_cancel₀ z hs

end Smoothability.Kummer
