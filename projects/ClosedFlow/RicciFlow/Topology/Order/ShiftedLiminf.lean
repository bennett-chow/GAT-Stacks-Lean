/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Shifted nonnegative and real lower limits

Finite shifts are removed using actual lower cuts; positive divergence is retained.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped ENNReal Topology

namespace Filter
/-- Convert a lower bound for nonnegative shifted masses to actual real lower cuts. -/
theorem eventually_lt_of_ofReal_add_le_liminf {a C : ℝ} {b : ℕ → ℝ}
    (hb : ∀ n, 0 ≤ b n + C)
    (hlim : ENNReal.ofReal (a + C) ≤
      liminf (fun n => ENNReal.ofReal (b n + C)) atTop)
    {r : ℝ} (hr : r < a) : ∀ᶠ n in atTop, r < b n := by
  by_cases hrc : 0 ≤ r + C
  · have hac : 0 < a + C := by linarith
    have hh : ENNReal.ofReal (r + C) < ENNReal.ofReal (a + C) :=
      (ENNReal.ofReal_lt_ofReal_iff hac).mpr (by linarith)
    filter_upwards [eventually_lt_of_lt_liminf (hh.trans_le hlim)] with n hn
    have hn' : r + C < b n + C := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hrc).mp hn
    linarith
  · exact Eventually.of_forall fun n => by linarith [hb n]

/-- Extended-real liminf preserves divergent positive entropy tails. -/
theorem ereal_le_liminf_of_ofReal_add_le_liminf {a C : ℝ} {b : ℕ → ℝ}
    (hb : ∀ n, 0 ≤ b n + C)
    (hlim : ENNReal.ofReal (a + C) ≤
      liminf (fun n => ENNReal.ofReal (b n + C)) atTop) :
    (a : EReal) ≤ liminf (fun n => (b n : EReal)) atTop := by
  apply (le_liminf_iff).mpr
  intro y hy
  induction y using EReal.rec with
  | bot => exact Eventually.of_forall fun n => EReal.bot_lt_coe _
  | top => exact (not_top_lt hy).elim
  | coe r =>
    exact (eventually_lt_of_ofReal_add_le_liminf hb hlim
      (EReal.coe_lt_coe_iff.mp hy)).mono fun n hn => EReal.coe_lt_coe_iff.mpr hn

/-- A finite upper bound meeting the lower limit forces convergence. -/
theorem tendsto_of_ofReal_add_le_liminf_of_le {a C : ℝ} {b : ℕ → ℝ}
    (hb : ∀ n, 0 ≤ b n + C)
    (hlim : ENNReal.ofReal (a + C) ≤
      liminf (fun n => ENNReal.ofReal (b n + C)) atTop)
    (hu : ∀ n, b n ≤ a) : Tendsto b atTop (𝓝 a) := by
  apply tendsto_order.mpr
  exact ⟨fun r hr => eventually_lt_of_ofReal_add_le_liminf hb hlim hr,
    fun r hr => Eventually.of_forall fun n => (hu n).trans_lt hr⟩
/-- A finite upper bound meeting an extended-real lower limit forces real convergence. -/
theorem tendsto_of_ereal_le_liminf_of_le {a : ℝ} {b : ℕ → ℝ}
    (hlim : (a : EReal) ≤ liminf (fun n => (b n : EReal)) atTop)
    (hu : ∀ n, b n ≤ a) : Tendsto b atTop (𝓝 a) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have h := ((le_liminf_iff).mp hlim) (r : EReal) (EReal.coe_lt_coe_iff.mpr hr)
    exact h.mono fun n hn => EReal.coe_lt_coe_iff.mp hn
  · exact fun r hr => Eventually.of_forall fun n => (hu n).trans_lt hr
/-- Removing a finite shift also preserves an infinite lower limit. -/
theorem ereal_sub_le_liminf_of_le_shifted_liminf {A : ℝ≥0∞} {C : ℝ} {b : ℕ → ℝ}
    (hb : ∀ n, 0 ≤ b n + C)
    (hlim : A ≤ liminf (fun n => ENNReal.ofReal (b n + C)) atTop) :
    (A : EReal) - (C : EReal) ≤ liminf (fun n => (b n : EReal)) atTop := by
  by_cases hA : A = ⊤
  · subst A
    have hh (a : ℝ) : (a : EReal) ≤ liminf (fun n => (b n : EReal)) atTop :=
      ereal_le_liminf_of_ofReal_add_le_liminf hb (le_top.trans hlim)
    have htop : liminf (fun n => (b n : EReal)) atTop = ⊤ :=
      (EReal.eq_top_iff_forall_lt _).mpr fun y =>
        (EReal.coe_lt_coe_iff.mpr (show y < y + 1 by linarith)).trans_le (hh (y + 1))
    simp [htop]
  · rw [← EReal.coe_ennreal_toReal hA, ← EReal.coe_sub]
    apply ereal_le_liminf_of_ofReal_add_le_liminf hb
    simpa only [sub_add_cancel, ENNReal.ofReal_toReal hA] using hlim
end Filter
