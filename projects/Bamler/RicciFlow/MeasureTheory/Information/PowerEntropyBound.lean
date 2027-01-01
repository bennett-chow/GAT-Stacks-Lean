/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Information.PowerNormDerivative
import RicciFlow.MeasureTheory.Integral.PowerHolder
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # Norm growth from real-power entropy bounds -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace MeasureTheory
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
/-- An entropy bound along real exponents controls growth of the actual squared norm. -/
lemma lpNorm_sq_sub_le_of_power_entropy_bound {f : X → ℝ}
    (hf : Continuous f) (hpos : ∀ x, 0 < f x) {p C : ℝ} (hp : 2 ≤ p)
    (hb : ∀ q ∈ Ioo 2 p,
      (∫ x, (f x) ^ q * Real.log ((f x) ^ q) ∂μ) -
        (∫ x, (f x) ^ q ∂μ) * Real.log (∫ x, (f x) ^ q ∂μ) ≤
          q ^ 2 * C * (lpNorm f (ENNReal.ofReal q) μ) ^ (q - 2)) :
    (lpNorm f (ENNReal.ofReal p) μ) ^ 2 - (lpNorm f 2 μ) ^ 2 ≤ 2 * C * (p - 2) := by
  let F : ℝ → ℝ := fun q => (lpNorm f (ENNReal.ofReal q) μ) ^ 2
  have hd (q : ℝ) (hq : 0 < q) := hasDerivAt_lpNorm_sq_of_pos_continuous (μ := μ) hf hpos hq
  have hcont : ContinuousOn F (Icc 2 p) := fun q hq =>
    (hd q (by linarith [hq.1])).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ F (interior (Icc 2 p)) := by
    rw [interior_Icc]
    exact fun q hq => (hd q (by linarith [hq.1])).differentiableAt.differentiableWithinAt
  have hbound : ∀ q ∈ interior (Icc 2 p), deriv F q ≤ 2 * C := by
    rw [interior_Icc]
    intro q hq
    have hq0 : 0 < q := by linarith [hq.1]
    let N := lpNorm f (ENNReal.ofReal q) μ
    let Z := ∫ x, (f x) ^ q ∂μ
    have hN : 0 < N := by
      dsimp [N]
      rw [lpNorm_eq_exp_log_integral_of_pos hf hpos hq0]
      exact Real.exp_pos _
    have hNZ : N ^ q = Z := lpNorm_rpow_eq_integral_of_nonneg
      hf.aestronglyMeasurable (fun x => (hpos x).le) hq0
    have hZ : 0 < Z := hNZ ▸ Real.rpow_pos_of_pos hN q
    have hid : N ^ 2 * N ^ (q - 2) = Z := by
      rw [← Real.rpow_two, ← Real.rpow_add hN]
      convert hNZ using 1
      congr 1
      ring
    have he : (2 * N ^ 2 / (q ^ 2 * Z)) * (q ^ 2 * C * N ^ (q - 2)) = 2 * C := by
      calc
        _ = 2 * C * (N ^ 2 * N ^ (q - 2)) / Z := by
          field_simp
        _ = 2 * C := by rw [hid]; field_simp
    change deriv (fun r => (lpNorm f (ENNReal.ofReal r) μ) ^ 2) q ≤ _
    rw [(hd q hq0).deriv]
    exact (mul_le_mul_of_nonneg_left (hb q hq) (by positivity)).trans_eq he
  have hout := (convex_Icc (2 : ℝ) p).image_sub_le_mul_sub_of_deriv_le
    hcont hdiff hbound 2 ⟨le_rfl, hp⟩ p ⟨hp, le_rfl⟩ hp
  simpa only [F, ENNReal.ofReal_ofNat] using hout
end MeasureTheory
