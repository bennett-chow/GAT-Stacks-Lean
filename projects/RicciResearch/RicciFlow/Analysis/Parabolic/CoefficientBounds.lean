/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Continuity produces the coefficient bounds needed for a short-time
parabolic contraction; the interval is independent of forcing and initial data. -/

noncomputable section
open Set Filter
open scoped Topology NNReal

namespace RicciFlow.Analysis.Parabolic

/-- If the principal perturbation vanishes initially, continuity gives a
positive interval on which the combined parabolic contraction constant is
strictly less than one. The other coefficient need not vanish. -/
theorem exists_small_time_parabolic_coefficient_bounds
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {b : ℝ} (hb : 0 < b) (A : ℝ → X) (B : ℝ → Y)
    (hA : ContinuousOn A (Icc 0 b)) (hB : ContinuousOn B (Icc 0 b))
    (hA0 : A 0 = 0) :
    ∃ T : ℝ, 0 < T ∧ T ≤ b ∧ T ≤ 1 ∧
      ∃ C2 C1 : ℝ≥0, (∀ q ∈ Icc 0 T, ‖A q‖ ≤ (C2 : ℝ)) ∧
        (∀ q ∈ Icc 0 T, ‖B q‖ ≤ (C1 : ℝ)) ∧
        (C2 : ℝ) * (1 + T) + (C1 : ℝ) * (2 * Real.sqrt T) < 1 := by
  have hzero : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  have hAn : ∀ᶠ q in 𝓝[≥] (0 : ℝ), ‖A q‖ < (1 / 8 : ℝ) := by
    have h := (hA 0 hzero).norm.eventually_lt_const (u := (1 / 8 : ℝ))
      (by simp [hA0])
    simpa only [nhdsWithin_Icc_eq_nhdsGE hb] using h
  have hBn : ∀ᶠ q in 𝓝[≥] (0 : ℝ), ‖B q‖ < ‖B 0‖ + 1 := by
    have h := (hB 0 hzero).norm.eventually_lt_const (u := ‖B 0‖ + 1) (by linarith)
    simpa only [nhdsWithin_Icc_eq_nhdsGE hb] using h
  have hc : ContinuousAt
      (fun q : ℝ => (1 / 8 : ℝ) * (1 + q) + (‖B 0‖ + 1) * (2 * Real.sqrt q)) 0 := by
    fun_prop
  have hcn : ∀ᶠ q in 𝓝[≥] (0 : ℝ),
      (1 / 8 : ℝ) * (1 + q) + (‖B 0‖ + 1) * (2 * Real.sqrt q) < 1 :=
    nhdsWithin_le_nhds (hc.eventually_lt_const (by norm_num))
  obtain ⟨T₀, hT₀, hTbounds⟩ :=
    mem_nhdsGE_iff_exists_Icc_subset.mp (hAn.and (hBn.and hcn))
  let T := min T₀ (min b 1)
  have hT : 0 < T := lt_min hT₀ (lt_min hb zero_lt_one)
  have hTT₀ : T ≤ T₀ := min_le_left _ _
  have hTb : T ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hT1 : T ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨T, hT, hTb, hT1, ⟨1 / 8, by positivity⟩,
    ⟨‖B 0‖ + 1, by positivity⟩, ?_, ?_, ?_⟩
  · intro q hq
    exact (hTbounds ⟨hq.1, hq.2.trans hTT₀⟩).1.le
  · intro q hq
    exact (hTbounds ⟨hq.1, hq.2.trans hTT₀⟩).2.1.le
  · exact (hTbounds ⟨hT.le, hTT₀⟩).2.2

end RicciFlow.Analysis.Parabolic
