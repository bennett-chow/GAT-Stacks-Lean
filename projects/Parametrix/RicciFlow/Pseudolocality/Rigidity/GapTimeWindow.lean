/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The transferred gap time lies in the original selected backward window -/
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace RicciFlow.Pseudolocality.Rigidity

/-- Exact time conversion from an admissible rescaled backward time to the
original selected window, retaining a strictly positive original time. -/
theorem gap_time_mem_selected_window {T Q c alpha tau : ℝ}
    (hQ : 0 < Q) (hc : 0 < c) (halpha : 0 < alpha) (hlarge : alpha < Q * T)
    (htau : 0 < tau) (hwindow : tau * (Q / c) ≤ alpha / 2) :
    T - tau / c ∈ Icc (T - alpha / (2 * Q)) T ∧
      T - tau / c ∈ Ioo 0 T := by
  have hlag : tau / c ≤ alpha / (2 * Q) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have heq : tau / c * (2 * Q) = 2 * (tau * (Q / c)) := by ring
    rw [heq]
    linarith
  have hstart : 0 < T - alpha / (2 * Q) := by
    have hd : alpha / (2 * Q) < T := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  have hlagpos : 0 < tau / c := div_pos htau hc
  constructor <;> constructor <;> linarith

/-- The same fixed positive gap time is admissible eventually in either
selected scaling alternative: curvature scale, or curvature-to-scale ratio
tending to zero. No ancient time window is introduced. -/
theorem eventually_gap_time_mem_selected_window
    (T Q c : ℕ → ℝ) {alpha tau : ℝ} (halpha : 0 < alpha) (htau : 0 < tau)
    (hQ : ∀ i, 0 < Q i) (hc : ∀ i, 0 < c i)
    (hlarge : ∀ i, alpha < Q i * T i)
    (hbranch : ((∀ i, c i = Q i) ∧ tau ≤ alpha / 2) ∨
      Tendsto (fun i => Q i / c i) atTop (𝓝 0)) :
    ∀ᶠ i in atTop,
      T i - tau / c i ∈ Icc (T i - alpha / (2 * Q i)) (T i) ∧
      T i - tau / c i ∈ Ioo 0 (T i) := by
  have hwindow : ∀ᶠ i in atTop, tau * (Q i / c i) ≤ alpha / 2 := by
    rcases hbranch with ⟨heq, htauBound⟩ | hratio
    · exact Eventually.of_forall fun i => by
        rw [heq i, div_self (hQ i).ne', mul_one]
        exact htauBound
    · have hlim : Tendsto (fun i => tau * (Q i / c i)) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hratio
      exact (hlim.eventually (gt_mem_nhds (half_pos halpha))).mono fun _ h => h.le
  exact hwindow.mono fun i hi => gap_time_mem_selected_window
    (hQ i) (hc i) halpha (hlarge i) htau hi

end RicciFlow.Pseudolocality.Rigidity
