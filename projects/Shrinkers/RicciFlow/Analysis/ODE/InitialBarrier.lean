/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact scalar inhomogeneous initial barrier -/
noncomputable section
open Set
namespace RicciFlow.Analysis.ODE

/-- The solution of `v' = C * v + D` with zero initial value, including `C = 0`. -/
def initialBarrier (C D a t : ℝ) : ℝ :=
  if C = 0 then D * (t - a) else D / C * (Real.exp (C * (t - a)) - 1)

/-- The scalar barrier starts at zero. -/
theorem initialBarrier_initial (C D a : ℝ) : initialBarrier C D a a = 0 := by
  simp [initialBarrier]

/-- The exact inhomogeneous scalar ODE holds for every real time. -/
theorem initialBarrier_hasDerivAt (C D a t : ℝ) :
    HasDerivAt (initialBarrier C D a) (C * initialBarrier C D a t + D) t := by
  by_cases hC : C = 0
  · subst C
    change HasDerivAt (fun r => initialBarrier 0 D a r) _ t
    simp only [initialBarrier, ite_true, zero_mul, zero_add]
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id t).sub_const a).const_mul D
  · have hd := ((((hasDerivAt_id t).sub_const a).const_mul C).exp.sub_const 1).const_mul (D / C)
    convert hd using 1
    · funext r
      simp only [initialBarrier, hC, ite_false, id_eq]
    · simp only [initialBarrier, hC, ite_false, mul_one, id_eq]
      field_simp
      ring

/-- Nonnegative forcing and rate give a nonnegative barrier after the initial time. -/
theorem initialBarrier_nonneg {C D a t : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hat : a ≤ t) :
    0 ≤ initialBarrier C D a t := by
  unfold initialBarrier
  split_ifs with hz
  · exact mul_nonneg hD (sub_nonneg.mpr hat)
  · exact mul_nonneg (div_nonneg hD hC)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hC (sub_nonneg.mpr hat))))

end RicciFlow.Analysis.ODE
