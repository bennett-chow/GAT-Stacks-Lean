/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Matrix.RelativeLogDet
import Mathlib.Tactic.Positivity

/-! # Uniform trace control at implicit steps

The first bound costs one inverse mesh width. Positive damping improves this
to the inverse elapsed time. The contact points may move at every step.
-/

namespace Real

/-- A discrete maximum estimate with no condition on the value before step one.
The step inequality is implicit in the new value. -/
theorem exp_bound_of_implicit_damping {q : ℕ → ℝ} {N : ℕ} {h c C K : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hC : 0 ≤ C) (hK : 2 + N * h * C ≤ K)
    (first : h * c * exp (q 1) ≤ K)
    (step : ∀ k : ℕ, 1 ≤ k → k < N →
      q (k + 1) - q k ≤ h * (C - c * exp (q (k + 1)))) :
    ∀ k : ℕ, 1 ≤ k → k ≤ N → k * h * c * exp (q k) ≤ K := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simpa using fun _ : 1 ≤ N => first
  | succ k hk ih =>
    intro hkN
    have prev := ih (by omega)
    have recu := step k hk hkN
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have budget : 2 + ((k : ℝ) + 1) * h * C ≤ K := by
      have h' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hkN
      exact le_trans (by gcongr) hK
    push_cast
    by_contra! bad
    have gap : 2 < ((k : ℝ) + 1) * (q k - q (k + 1)) := by
      have r := mul_le_mul_of_nonneg_left recu (show 0 ≤ (k : ℝ) + 1 by positivity)
      linarith only [bad, budget, r]
    have pos : 0 < q k - q (k + 1) := by
      by_contra! hn
      linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (k : ℝ) + 1 by positivity) hn]
    have slope : 1 < (k : ℝ) * (q k - q (k + 1)) := by
      nlinarith only [gap, mul_nonneg (sub_nonneg.mpr hk') pos.le]
    have ratio : (k : ℝ) + 1 < k * exp (q k - q (k + 1)) := by
      linarith only [slope, mul_le_mul_of_nonneg_left
        (add_one_le_exp (q k - q (k + 1))) (Nat.cast_nonneg (α := ℝ) k)]
    rw [exp_sub, ← mul_div_assoc, lt_div_iff₀ (exp_pos _)] at ratio
    linarith only [bad, prev, mul_lt_mul_of_pos_right ratio (mul_pos hh hc)]

end Real

open scoped ComplexOrder

namespace Matrix.PosDef

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The backward product rule and the relative matrix estimate. Here `P` is
the previous form, `G` the new one, `b` the speed and `T` the terminal trace.
The spatial Laplacian and the speed identity are inputs. -/
theorem backward_potential_bound {P G : Matrix n n ℂ} (hP : P.PosDef) (hG : G.PosDef)
    {u u₀ b b₀ V V₀ L T h j : ℝ} (hh : 0 < h) (hj : 1 ≤ j)
    (hu : u - u₀ = h * b) (hb : b - b₀ = -2 * Real.log (P.det / G.det).re)
    (hV : V = u + j * h * b) (hV₀ : V₀ = u₀ + (j + 1) * h * b₀)
    (hL : L = 2 * Fintype.card n - 2 * T +
      2 * j * ((Fintype.card n : ℝ) - (G⁻¹ * P).trace.re)) :
    h * (2 * T - 4 * Fintype.card n) ≤ V - V₀ - h * L := by
  have hj' : 0 < j := by linarith
  have loss := hP.weighted_log_det_ratio hG hj'
  have small : (Fintype.card n : ℝ) / j ≤ Fintype.card n :=
    div_le_self (by positivity) hj
  have eq : V - V₀ = (j + 1) * h * (b - b₀) := by
    rw [hV, hV₀]
    linarith only [hu]
  rw [eq, hb, hL]
  linarith only [mul_le_mul_of_nonneg_left loss hh.le, mul_le_mul_of_nonneg_left small hh.le]

end Matrix.PosDef

namespace Real

/-- At an approximate maximum of the corrected log trace, the quotient
gives both a first-step estimate and a recurrence. The two errors in `near`
allow the maximum to be approached by a pole perturbation. -/
theorem implicit_trace_contact {q q₀ z z₀ V V₀ L D T h A b C M N : ℝ}
    (hh : 0 < h) (hA : 0 ≤ A) (hcoeff : C < 2 * A * b)
    (hz : 0 < z) (hz₀ : 0 < z₀) (hv : |V| ≤ M) (hv₀ : -M ≤ V₀)
    (near : q ≤ log z - A * V + min h 1) (prev : log z₀ - A * V₀ ≤ q₀)
    (trace : b * z ≤ T) (lap : z / z₀ - 1 - h * C * z ≤ h * D)
    (pot : h * (2 * T - 4 * N) ≤ V - V₀ - h * L) (contact : D - A * L ≤ 1) :
    let c := (2 * A * b - C) * exp (-A * M - 1)
    h * c * exp q ≤ 1 + 2 * A * M + h * (4 * A * N + 1) ∧
    q - q₀ ≤ h * (4 * A * N + 2 - c * exp q) := by
  dsimp only
  have lower : exp (-A * M - 1) * exp q ≤ z := by
    rw [← exp_add, ← exp_log hz, exp_le_exp]
    linarith only [near, min_le_right h (1 : ℝ), mul_le_mul_of_nonneg_left (abs_le.mp hv).1 hA]
  have damp := mul_le_mul_of_nonneg_left lower (sub_nonneg.mpr hcoeff.le)
  have comp : z / z₀ - 1 - A * (V - V₀) +
      h * ((2 * A * b - C) * exp (-A * M - 1) * exp q) ≤ h * (4 * A * N + 1) := by
    linarith only [lap, mul_le_mul_of_nonneg_left damp hh.le,
      mul_le_mul_of_nonneg_left pot hA, mul_le_mul_of_nonneg_left contact hh.le,
      mul_le_mul_of_nonneg_left trace (mul_nonneg hh.le hA)]
  constructor
  · linarith only [comp, div_pos hz hz₀, mul_le_mul_of_nonneg_left (abs_le.mp hv).2 hA,
      mul_le_mul_of_nonneg_left hv₀ hA]
  · have tangent := log_le_sub_one_of_pos (div_pos hz hz₀)
    rw [log_div hz.ne' hz₀.ne'] at tangent
    linarith only [comp, tangent, near, min_le_left h (1 : ℝ), prev]

end Real

namespace Real

/-- End-to-end discrete estimate starting with raw contact data. The index
`k` counts elapsed steps, `j` counts remaining steps. A point where the
supremum is approached can be chosen afresh at every step. No trace bound is
required at step zero. -/
theorem implicit_trace_bound {n : Type*} [Fintype n] [DecidableEq n]
    {q : ℕ → ℝ} {N : ℕ} {A b C M h S : ℝ}
    (hh : 0 < h) (hA : 0 ≤ A) (hcoeff : C < 2 * A * b)
    (hM : 0 ≤ M) (hS : N * h ≤ S)
    (contacts : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      ∃ (P G : Matrix n n ℂ) (j u u₀ v v₀ V V₀ L T z z₀ D : ℝ),
        P.PosDef ∧ G.PosDef ∧ 1 ≤ j ∧
        u - u₀ = h * v ∧ v - v₀ = -2 * log (P.det / G.det).re ∧
        V = u + j * h * v ∧ V₀ = u₀ + (j + 1) * h * v₀ ∧
        L = 2 * Fintype.card n - 2 * T +
          2 * j * ((Fintype.card n : ℝ) - (G⁻¹ * P).trace.re) ∧
        0 < z ∧ 0 < z₀ ∧ |V| ≤ M ∧ -M ≤ V₀ ∧
        q k ≤ log z - A * V + min h 1 ∧ log z₀ - A * V₀ ≤ q (k - 1) ∧
        b * z ≤ T ∧ z / z₀ - 1 - h * C * z ≤ h * D ∧ D - A * L ≤ 1)
    (k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    k * h * ((2 * A * b - C) * exp (-A * M - 1)) * exp (q k) ≤
      2 + 2 * A * M + S * (4 * A * Fintype.card n + 2) := by
  let c := (2 * A * b - C) * exp (-A * M - 1)
  let R : ℝ := 4 * A * Fintype.card n + 2
  have hR : 0 ≤ R := by unfold R; positivity
  have hc : 0 < c := mul_pos (sub_pos.mpr hcoeff) (exp_pos _)
  have bound (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) :
      h * c * exp (q i) ≤ 1 + 2 * A * M + h * (4 * A * Fintype.card n + 1) ∧
      q i - q (i - 1) ≤ h * (R - c * exp (q i)) := by
    obtain ⟨P, G, j, u, u₀, v, v₀, V, V₀, L, T, z, z₀, D, hP, hG, hj, hu, hv,
      hV, hV₀, hL, hz, hz₀, hM', hM₀, near, prev, trace, lap, contact⟩ := contacts i hi hiN
    exact implicit_trace_contact hh hA hcoeff hz hz₀ hM' hM₀ near prev trace lap
      (hP.backward_potential_bound hG hh hj hu hv hV hV₀ hL) contact
  have hNS := mul_le_mul_of_nonneg_right hS hR
  refine exp_bound_of_implicit_damping (N := N) hh hc hR ?_ ?_ ?_ k hk hkN
  · unfold R at hNS ⊢
    linarith only [hNS, mul_nonneg hA hM]
  · have one : (1 : ℝ) ≤ N := by exact_mod_cast hk.trans hkN
    have hHS : h ≤ S := le_trans (le_mul_of_one_le_left hh.le one) hS
    have ok := mul_le_mul_of_nonneg_right hHS hR
    unfold R at ok
    linarith only [ok, hh, (bound 1 le_rfl (hk.trans hkN)).1]
  · intro i hi hiN
    exact (bound (i + 1) (by omega) hiN).2

end Real
