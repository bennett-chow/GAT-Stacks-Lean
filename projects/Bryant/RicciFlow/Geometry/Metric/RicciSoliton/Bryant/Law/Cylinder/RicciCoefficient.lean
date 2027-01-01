/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! # Choosing the Ricci coefficient in the annular decay argument

In Zhao–Zhu, Theorem 4.3, and Law, Proposition 3.5, an error is minimized
modulo the Ricci tensor on each level. Here the fibers may be different normed
spaces, for example spaces of continuous tensor fields on the compact levels,
with the supremum norm. A second fixed level with larger weighted Ricci norm
bounds all the minimizing coefficients used on expanding annuli. -/

noncomputable section
open Set Filter Topology

namespace BryantLaw

private theorem norm_smul_le_error_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h v : E) (c : ℝ) :
    |c| * ‖v‖ ≤ ‖h - c • v‖ + ‖h‖ := by
  have ht := norm_add_le (c • v - h) h
  simpa only [sub_add_cancel, norm_smul, Real.norm_eq_abs, norm_sub_rev (c • v) h] using ht

/-- The supremum norm error modulo a single tensor attains its infimum. -/
theorem exists_minimizing_coefficient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h v : E) : ∃ c : ℝ, ∀ t : ℝ, ‖h - c • v‖ ≤ ‖h - t • v‖ := by
  by_cases hv : v = 0
  · exact ⟨0, fun t => by simp [hv]⟩
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let M := 2 * ‖h‖ / ‖v‖
  have hM : 0 ≤ M := div_nonneg (by positivity) hn.le
  have hc : Continuous (fun c : ℝ => ‖h - c • v‖) := by fun_prop
  obtain ⟨c, _, hmin⟩ := isCompact_Icc.exists_isMinOn
    (s := Icc (-M) M) ⟨0, neg_nonpos.mpr hM, hM⟩ hc.continuousOn
  refine ⟨c, fun t => ?_⟩
  by_cases ht : t ∈ Icc (-M) M
  · exact hmin ht
  · have hlarge : M < |t| := lt_of_not_ge (fun h => ht (abs_le.mp h))
    have htm : 2 * ‖h‖ < |t| * ‖v‖ := (div_lt_iff₀ hn).mp hlarge
    have hzero := hmin (show (0 : ℝ) ∈ Icc (-M) M from ⟨neg_nonpos.mpr hM, hM⟩)
    change ‖h - c • v‖ ≤ ‖h - (0 : ℝ) • v‖ at hzero
    simp only [zero_smul, sub_zero] at hzero
    exact hzero.trans (by linarith [norm_smul_le_error_add h v t])

/-- An inner-boundary estimate available on cofinally many annuli yields a *single*
coefficient valid at all levels. No convergence of the coefficients is assumed. -/
theorem exists_coefficient_of_annular_bounds
    {E : ℝ → Type*} [∀ r, NormedAddCommGroup (E r)] [∀ r, NormedSpace ℝ (E r)]
    (h v : ∀ r, E r) {weight : ℝ → ℝ} {a : ℝ}
    (hweight : ∀ r ≥ a, 0 ≤ weight r)
    (hgrowth : ∃ b ≥ a, weight a * ‖v a‖ < weight b * ‖v b‖)
    (hann : ∀ R : ℝ, ∃ s ≥ R, ∃ c : ℝ, ∀ r ∈ Icc a s,
      weight r * ‖h r - c • v r‖ ≤ weight a * ‖h a - c • v a‖) :
    ∃ c : ℝ, ∀ r ≥ a, weight r * ‖h r - c • v r‖ ≤
      weight a * ‖h a - c • v a‖ := by
  obtain ⟨b, hb, hgap⟩ := hgrowth
  choose s hs c hc using fun n : ℕ => hann (max b n)
  let gap := weight b * ‖v b‖ - weight a * ‖v a‖
  let K := (weight b * ‖h b‖ + weight a * ‖h a‖) / gap
  have hgap' : 0 < gap := sub_pos.mpr hgap
  have hbound (n : ℕ) : c n ∈ Icc (-K) K := by
    apply abs_le.mp
    apply (le_div_iff₀ hgap').mpr
    have h₁ := mul_le_mul_of_nonneg_left (norm_smul_le_error_add (h b) (v b) (c n))
      (hweight b hb)
    have h₂ := hc n b ⟨hb, (le_max_left ..).trans (hs n)⟩
    have h₃ := mul_le_mul_of_nonneg_left (norm_sub_le (h a) (c n • v a)) (hweight a le_rfl)
    rw [norm_smul, Real.norm_eq_abs] at h₃
    dsimp only [gap]
    linarith only [h₁, h₂, h₃]
  obtain ⟨l, _, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hbound
  refine ⟨l, fun r hr => ?_⟩
  have hcont (t : ℝ) : Continuous (fun u : ℝ => weight t * ‖h t - u • v t‖) := by fun_prop
  apply le_of_tendsto_of_tendsto ((hcont r).continuousAt.tendsto.comp hlim)
    ((hcont a).continuousAt.tendsto.comp hlim)
  have hnat : Tendsto (fun n => ((φ n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  filter_upwards [hnat.eventually_ge_atTop r] with n hn
  exact hc (φ n) r ⟨hr, hn.trans ((le_max_right b (φ n : ℝ)).trans (hs (φ n)))⟩

/-- Two asymptotic coefficients agree when both errors tend to zero in a weight
for which the comparison tensor stays bounded away from zero. -/
theorem coefficient_unique_of_weighted_errors
    {E : ℝ → Type*} [∀ r, NormedAddCommGroup (E r)] [∀ r, NormedSpace ℝ (E r)]
    (h v : ∀ r, E r) {weight : ℝ → ℝ} {c d δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ᶠ r in atTop, 0 ≤ weight r ∧ δ ≤ weight r * ‖v r‖)
    (hc : Tendsto (fun r => weight r * ‖h r - c • v r‖) atTop (𝓝 0))
    (hd : Tendsto (fun r => weight r * ‖h r - d • v r‖) atTop (𝓝 0)) : c = d := by
  have hl : |c - d| * δ ≤ 0 := by
    apply ge_of_tendsto (show Tendsto (fun r => weight r * ‖h r - c • v r‖ +
      weight r * ‖h r - d • v r‖) atTop (𝓝 0) by simpa using hc.add hd)
    filter_upwards [hw] with r hr
    have htri := norm_sub_le (h r - d • v r) (h r - c • v r)
    rw [sub_sub_sub_cancel_left, ← sub_smul, norm_smul, Real.norm_eq_abs] at htri
    calc |c - d| * δ ≤ |c - d| * (weight r * ‖v r‖) :=
            mul_le_mul_of_nonneg_left hr.2 (abs_nonneg _)
         _ = weight r * (|c - d| * ‖v r‖) := by ring
         _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left htri hr.1]
  have hcd : |c - d| ≤ 0 := nonpos_of_mul_nonpos_left hl hδ
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hcd)

end BryantLaw
