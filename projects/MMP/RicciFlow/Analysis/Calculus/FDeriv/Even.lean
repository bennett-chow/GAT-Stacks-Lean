/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! # Derivatives of even functions at the origin -/

open Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function even on a neighborhood of the origin has zero derivative there.
This includes the totalized derivative in the nondifferentiable case. -/
theorem fderiv_zero_of_eventually_even {f : E → F}
    (heven : ∀ᶠ x in 𝓝 (0 : E), f (-x) = f x) : fderiv ℝ f 0 = 0 := by
  by_cases hf : DifferentiableAt ℝ f 0
  · have hf' : HasFDerivAt f (fderiv ℝ f 0) (-(0 : E)) := by
      simpa using hf.hasFDerivAt
    have hh := hf'.comp (0 : E) (hasFDerivAt_id (0 : E)).neg
    have heq : fderiv ℝ (f ∘ Neg.neg) 0 = fderiv ℝ f 0 :=
      Filter.EventuallyEq.fderiv_eq heven
    rw [hh.fderiv] at heq
    ext v
    have hv := congrArg (fun L : E →L[ℝ] F => L v) heq
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg] at hv
    change fderiv ℝ f 0 v = 0
    have hz : (2 : ℝ) • fderiv ℝ f 0 v = 0 := by
      rw [two_smul]
      exact neg_eq_iff_add_eq_zero.mp hv
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  · exact fderiv_zero_of_not_differentiableAt hf

/-- A differentiable function even near the origin has an actual zero Fréchet
derivative there; this assertion does not rely on totalization. -/
theorem hasFDerivAt_zero_of_eventually_even {f : E → F}
    (hf : DifferentiableAt ℝ f 0)
    (heven : ∀ᶠ x in 𝓝 (0 : E), f (-x) = f x) : HasFDerivAt f (0 : E →L[ℝ] F) 0 := by
  simpa only [fderiv_zero_of_eventually_even heven] using hf.hasFDerivAt
