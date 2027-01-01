/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Repeated integration by parts with one-sided endpoint derivatives
-/

namespace intervalIntegral

theorem integral_iteratedDerivWithin_mul_of_zero_jets
    {n : ℕ} {a b : ℝ} {A f : ℝ → ℝ} (hab : a < b)
    (hA : ContDiffOn ℝ n A (Set.Icc a b))
    (hf : ContDiffOn ℝ n f (Set.Icc a b))
    (ha : ∀ j < n, iteratedDerivWithin j A (Set.Icc a b) a = 0)
    (hb : ∀ j < n, iteratedDerivWithin j A (Set.Icc a b) b = 0) :
    (∫ x in a..b, iteratedDerivWithin n A (Set.Icc a b) x * f x) =
      (-1 : ℝ) ^ n *
        ∫ x in a..b, A x * iteratedDerivWithin n f (Set.Icc a b) x := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hs := uniqueDiffOn_Icc hab
    have hAc := hA.continuousOn_iteratedDerivWithin (m := n + 1) le_rfl hs
    have hfc := hf.continuousOn_derivWithin hs (by simp)
    have hAd : ∀ x ∈ Set.uIcc a b,
        HasDerivWithinAt (iteratedDerivWithin n A (Set.Icc a b))
          (iteratedDerivWithin (n + 1) A (Set.Icc a b) x) (Set.uIcc a b) x := by
      intro x hx
      rw [Set.uIcc_of_le hab.le] at hx ⊢
      rw [iteratedDerivWithin_succ]
      exact (hA.differentiableOn_iteratedDerivWithin
        (Nat.cast_lt.mpr n.lt_succ_self) hs x hx).hasDerivWithinAt
    have hfd : ∀ x ∈ Set.uIcc a b,
        HasDerivWithinAt f (derivWithin f (Set.Icc a b) x) (Set.uIcc a b) x := by
      intro x hx
      rw [Set.uIcc_of_le hab.le] at hx ⊢
      exact (hf.differentiableOn (by simp) x hx).hasDerivWithinAt
    have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      hfd hAd
      (hfc.intervalIntegrable_of_Icc hab.le)
      (hAc.intervalIntegrable_of_Icc hab.le)
    have hfn : ContDiffOn ℝ n (derivWithin f (Set.Icc a b)) (Set.Icc a b) :=
      hf.derivWithin hs (by simp)
    have shifted := ih hA.of_succ hfn
      (fun j hj => ha j (hj.trans n.lt_succ_self))
      (fun j hj => hb j (hj.trans n.lt_succ_self))
    simp only [ha n n.lt_succ_self, hb n n.lt_succ_self, mul_zero,
      sub_self, zero_sub] at parts
    have parts' : (∫ x in a..b, iteratedDerivWithin (n + 1) A (Set.Icc a b) x * f x) =
        -(∫ x in a..b, iteratedDerivWithin n A (Set.Icc a b) x *
          derivWithin f (Set.Icc a b) x) := by
      simpa only [mul_comm] using parts
    rw [parts', shifted, iteratedDerivWithin_succ', pow_succ]
    ring

theorem integral_iteratedDerivWithin_mul_endpoint
    {n : ℕ} {a b : ℝ} {A f : ℝ → ℝ} (hab : a < b)
    (hA : ContDiffOn ℝ (n + 1 : ℕ) A (Set.Icc a b))
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Set.Icc a b))
    (ha : ∀ j < n, iteratedDerivWithin j A (Set.Icc a b) a = 0)
    (hb : ∀ j < n + 1, iteratedDerivWithin j A (Set.Icc a b) b = 0) :
    (∫ x in a..b, iteratedDerivWithin (n + 1) A (Set.Icc a b) x * f x) =
      -(iteratedDerivWithin n A (Set.Icc a b) a * f a) +
      (-1 : ℝ) ^ (n + 1) *
        ∫ x in a..b, A x * iteratedDerivWithin (n + 1) f (Set.Icc a b) x := by
  have hs := uniqueDiffOn_Icc hab
  have hAc := hA.continuousOn_iteratedDerivWithin (m := n + 1) le_rfl hs
  have hfc := hf.continuousOn_derivWithin hs (by simp)
  have hAd : ∀ x ∈ Set.uIcc a b,
      HasDerivWithinAt (iteratedDerivWithin n A (Set.Icc a b))
        (iteratedDerivWithin (n + 1) A (Set.Icc a b) x) (Set.uIcc a b) x := by
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx ⊢
    rw [iteratedDerivWithin_succ]
    exact (hA.differentiableOn_iteratedDerivWithin
      (Nat.cast_lt.mpr n.lt_succ_self) hs x hx).hasDerivWithinAt
  have hfd : ∀ x ∈ Set.uIcc a b,
      HasDerivWithinAt f (derivWithin f (Set.Icc a b) x) (Set.uIcc a b) x := by
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx ⊢
    exact (hf.differentiableOn (by simp) x hx).hasDerivWithinAt
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    hfd hAd (hfc.intervalIntegrable_of_Icc hab.le) (hAc.intervalIntegrable_of_Icc hab.le)
  have shifted := integral_iteratedDerivWithin_mul_of_zero_jets hab hA.of_succ
    (hf.derivWithin hs (by simp) : ContDiffOn ℝ n (derivWithin f (Set.Icc a b)) _)
    ha (fun j hj => hb j (hj.trans n.lt_succ_self))
  simp only [hb n n.lt_succ_self, mul_zero, zero_sub] at parts
  have parts' : (∫ x in a..b, iteratedDerivWithin (n + 1) A (Set.Icc a b) x * f x) =
      -(iteratedDerivWithin n A (Set.Icc a b) a * f a) -
      (∫ x in a..b, iteratedDerivWithin n A (Set.Icc a b) x *
        derivWithin f (Set.Icc a b) x) := by
    simpa only [mul_comm] using parts
  rw [parts', shifted, iteratedDerivWithin_succ', pow_succ]
  ring

end intervalIntegral
