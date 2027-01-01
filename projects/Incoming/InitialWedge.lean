/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of initial currents with coefficient tests.
-/
import RicciFlow.LinearAlgebra.CompatibleTwoFormVolume

/-! # A complementary test for an ordered coefficient of a two-form

Contract a top form first by v and then by w. Wedging the result on
the left by α extracts α(v,w), with no factorial or change of sign.
The calculation uses the contraction rule on two forms of degree
one greater than the dimension.
-/

noncomputable section
open ContinuousAlternatingMap

namespace MMPCheck

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem initial_cast_cast {i j k : ℕ} (a : i = j) (b : j = k)
    (ω₀ : F [⋀^Fin i]→L[ℝ] ℝ) :
    domDomCongr (finCongr b) (domDomCongr (finCongr a) ω₀) =
      domDomCongr (finCongr (a.trans b)) ω₀ := by
  subst a
  subst b
  rfl

private theorem initial_cast_zero {i j : ℕ} (a : i = j) :
    domDomCongr (finCongr a) (0 : F [⋀^Fin i]→L[ℝ] ℝ) = 0 := by
  subst a
  rfl

variable [FiniteDimensional ℝ F]

private theorem initial_over_degree {k : ℕ} (h : Module.finrank ℝ F = k)
    (ω₀ : F [⋀^Fin (k + 1)]→L[ℝ] ℝ) (x : F) : curryFin ω₀ x = 0 := by
  ext y
  refine ω₀.toAlternatingMap.map_linearDependent (Fin.cons x y) ?_
  intro hi
  have hc := hi.fintype_card_le_finrank
  rw [Fintype.card_fin, h] at hc
  omega

/-- The ordered coefficient α(v,w) is the density of the wedge with the
double contraction of the volume form in the same order. -/
theorem initial_wedge {n : ℕ} (hd : Module.finrank ℝ F = n + 2)
    (α : F [⋀^Fin 2]→L[ℝ] ℝ) (vol : F [⋀^Fin (n + 2)]→L[ℝ] ℝ) (v w : F) :
    domDomCongr (finCongr (Nat.add_comm 2 n))
      (wedgeProduct α (curryFin (curryFin vol v) w) (ContinuousLinearMap.mul ℝ ℝ)) =
      α ![v, w] • vol := by
  have h₁ := curryFin_wedgeProduct (m := 1) (n := n) α (curryFin vol v) w
  have h₂ := curryFin_wedgeProduct (m := 0) (n := n + 1) (curryFin α w) vol v
  rw [initial_over_degree (show Module.finrank ℝ F = 1 + (n + 1) by omega)] at h₁
  rw [initial_over_degree (show Module.finrank ℝ F = 0 + (n + 2) by omega)] at h₂
  have hL := congrArg (domDomCongr (finCongr (show 1 + (n + 1) = n + 2 by omega))) h₁
  have hR := congrArg (domDomCongr (finCongr (Nat.zero_add (n + 2)))) h₂
  simp only [domDomCongr_add, domDomCongr_smul, initial_cast_cast, initial_cast_zero] at hL hR
  have he : curryFin (curryFin α w) v Fin.elim0 = -α ![v, w] := by
    rw [curryFin_apply, curryFin_apply]
    have hs : Fin.cons w (Fin.cons v (Fin.elim0 : Fin 0 → F)) = ![w, v] := by
      funext i
      fin_cases i <;> rfl
    rw [hs]
    exact α.twoFormBilin_skew w v
  rw [zeroForm_wedgeProduct, he, neg_smul, pow_one, neg_one_smul, ← sub_eq_add_neg] at hR
  rw [neg_one_sq, one_smul, ← sub_eq_zero.mp hR.symm, add_comm (-(α ![v, w] • vol))] at hL
  simpa only [neg_neg] using add_eq_zero_iff_eq_neg.mp hL.symm

end MMPCheck
end
