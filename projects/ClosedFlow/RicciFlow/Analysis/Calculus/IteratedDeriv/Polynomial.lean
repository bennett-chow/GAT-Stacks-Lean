/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Iterated within derivatives of polynomial evaluation
-/

open Polynomial

theorem Polynomial.iteratedDerivWithin_eval
    {n : ℕ} {s : Set ℝ} {x : ℝ} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (p : Polynomial ℝ) :
    iteratedDerivWithin n (fun y => p.eval y) s x = (derivative^[n] p).eval x := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [iteratedDerivWithin_succ']
    calc
      iteratedDerivWithin n (derivWithin (fun y => p.eval y) s) s x =
          iteratedDerivWithin n (fun y => p.derivative.eval y) s x :=
        iteratedDerivWithin_congr (fun y hy => p.derivWithin (hs y hy)) hx
      _ = (derivative^[n] p.derivative).eval x := ih p.derivative
      _ = (derivative^[n + 1] p).eval x := by rw [Function.iterate_succ_apply]
