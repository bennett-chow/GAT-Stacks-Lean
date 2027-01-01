/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Function.UnifTight
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Dominated L2 convergence of canonical normal compositions on arbitrary measure spaces. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
namespace MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- L2 dominated convergence requires no finite total measure. -/
theorem tendsto_eLpNorm_zero_of_L2_domination
    {F : ℕ → α → ℝ} {H : α → ℝ}
    (hH : MemLp H 2 μ) (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (hdom : ∀ n, ∀ᵐ x ∂μ, |F n x| ≤ H x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (F n) 2 μ) atTop (𝓝 0) := by
  have huiH : UnifIntegrable (fun _ : ℕ => H) 2 μ :=
    unifIntegrable_const (by norm_num) (by simp) hH
  have huiF : UnifIntegrable F 2 μ := by
    refine huiH.ae_mono hF ?_
    intro n
    filter_upwards [hdom n] with x hx
    simpa only [enorm_le_iff_norm_le, Real.norm_eq_abs] using
      hx.trans (le_abs_self (H x))
  have hutH : UnifTight (fun _ : ℕ => H) 2 μ := unifTight_const (by simp) hH
  have hutF : UnifTight F 2 μ := by
    intro e he
    obtain ⟨s, hs, hmus, hsmall⟩ := hutH.exists_measurableSet_indicator he.ne'
    refine ⟨s, hmus.ne, fun n => ?_⟩
    exact (eLpNorm_mono_ae_real ((hF n).indicator hs.compl) (by
      filter_upwards [hdom n] with x hx
      by_cases hxs : x ∈ sᶜ <;> simp [hxs, hx])).trans (hsmall 0)
  have h := tendsto_Lp_of_tendsto_ae (p := (2 : ℝ≥0∞)) (μ := μ)
    (by norm_num) (by simp) hF (MemLp.zero' (p := (2 : ℝ≥0∞)) (μ := μ)) huiF hutF hlim
  refine h.congr' (Eventually.of_forall fun n => ?_)
  exact eLpNorm_congr_ae (Eventually.of_forall fun x => by simp)

/-- Uniformly Lipschitz zero-preserving profiles that converge pointwise also
converge after canonical composition with every L2 function. -/
theorem tendsto_compLp_of_normal_profiles
    {L : ℝ≥0} {φ : ℕ → ℝ → ℝ} {ψ : ℝ → ℝ}
    (hφ : ∀ n, LipschitzWith L (φ n)) (hφ0 : ∀ n, φ n 0 = 0)
    (hψ : LipschitzWith L ψ) (hψ0 : ψ 0 = 0)
    (hlim : ∀ t, Tendsto (fun n => φ n t) atTop (𝓝 (ψ t)))
    (u : Lp ℝ 2 μ) :
    Tendsto (fun n => (hφ n).compLp (hφ0 n) u) atTop (𝓝 (hψ.compLp hψ0 u)) := by
  let H : α → ℝ := fun x => (2 * (L : ℝ)) * ‖u x‖
  have hH : MemLp H 2 μ := (Lp.memLp u).norm.const_mul (2 * (L : ℝ))
  have hb (f : ℝ → ℝ) (hf : LipschitzWith L f) (hf0 : f 0 = 0) (t : ℝ) :
      |f t| ≤ (L : ℝ) * |t| := by
    simpa only [Real.dist_eq, hf0, sub_zero] using hf.dist_le_mul t 0
  have hd : ∀ n, ∀ᵐ x ∂μ, |φ n (u x) - ψ (u x)| ≤ H x := by
    intro n
    filter_upwards with x
    have ht : |φ n (u x) - ψ (u x)| ≤ |φ n (u x)| + |ψ (u x)| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (φ n (u x)) (ψ (u x))
    exact ht.trans (by
      dsimp only [H]
      rw [Real.norm_eq_abs]
      linarith [hb (φ n) (hφ n) (hφ0 n) (u x), hb ψ hψ hψ0 (u x)])
  have he := tendsto_eLpNorm_zero_of_L2_domination hH
    (fun n => ((hφ n).continuous.comp_aestronglyMeasurable (Lp.memLp u).aestronglyMeasurable).sub
      (hψ.continuous.comp_aestronglyMeasurable (Lp.memLp u).aestronglyMeasurable)) hd
    (Eventually.of_forall fun x => by
      simpa only [Pi.sub_apply, sub_self] using (hlim (u x)).sub_const (ψ (u x)))
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  refine he.congr' (Eventually.of_forall fun n => ?_)
  apply eLpNorm_congr_ae
  filter_upwards [(hφ n).coeFn_compLp (hφ0 n) u, hψ.coeFn_compLp hψ0 u]
    with x hx hy
  dsimp only [Pi.sub_apply]
  rw [hx, hy]
  rfl
end MeasureTheory
