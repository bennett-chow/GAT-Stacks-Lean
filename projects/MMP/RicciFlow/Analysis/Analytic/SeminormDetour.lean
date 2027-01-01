/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Analytic.ZeroSetDetour
import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Analytic detours measured in a given real seminorm

Intersect the original region with a strict sublevel of the two-segment
seminorm length. This preserves convexity and both endpoints, and allows
arbitrarily small excess in the given seminorm without changing analytic
structures or requiring complex homogeneity of the seminorm.
-/

open Set

set_option backward.isDefEq.respectTransparency false in
/-- Analytic zero sets admit short detours measured in any continuous real seminorm,
including the frozen tangent norm of the original metric in a chart. -/
theorem Complex.exists_seminorm_detour_avoiding_analytic_zeros
    {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    (f : ι → E → F) (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (p : Seminorm ℝ E) (hp : Continuous p)
    {a b : E} (ha : a ∈ U) (hb : b ∈ U)
    (hna : ∃ i, f i a ≠ 0) (hnb : ∃ i, f i b ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ U \ {w | ∀ i, f i w = 0},
      segment ℝ a z ⊆ U \ {w | ∀ i, f i w = 0} ∧
      segment ℝ z b ⊆ U \ {w | ∀ i, f i w = 0} ∧
      p (z - a) + p (b - z) < p (b - a) + ε := by
  have hrev (x y : E) : p (x - y) = p (y - x) := by
    rw [← neg_sub y x, map_neg_eq_map]
  let V := U ∩ {z | p (z - a) + p (z - b) < p (b - a) + ε}
  have hcost : ConvexOn ℝ univ (fun z ↦ p (z - a) + p (z - b)) := by
    convert! (p.convexOn.translate_left (-a)).add (p.convexOn.translate_left (-b)) using 1
    ext z
    simp only [Pi.add_apply, Function.comp_def, sub_eq_add_neg]
  have hVc : Convex ℝ V := hconv.inter (by
    simpa only [sep_univ] using hcost.convex_lt (p (b - a) + ε))
  have hVo : IsOpen V := hU.inter (isOpen_lt
    ((hp.comp (continuous_id.sub continuous_const)).add
      (hp.comp (continuous_id.sub continuous_const))) continuous_const)
  have hva : a ∈ V := ⟨ha, by simp [hrev a b, hε]⟩
  have hvb : b ∈ V := ⟨hb, by simp [hε]⟩
  obtain ⟨z, hz, hl, hr, _⟩ := exists_segment_detour_avoiding_analytic_zeros hVo hVc f
    (fun i ↦ (hf i).mono inter_subset_left) hva hvb hna hnb hε
  have hsub : V \ {w | ∀ i, f i w = 0} ⊆ U \ {w | ∀ i, f i w = 0} :=
    fun _ hx ↦ ⟨hx.1.1, hx.2⟩
  refine ⟨z, hsub hz, hl.trans hsub, hr.trans hsub, ?_⟩
  rw [hrev b z]
  exact hz.1.2
