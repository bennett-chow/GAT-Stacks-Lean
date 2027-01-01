/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of Taylor coefficients on a complex line.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-! # Restricting the Taylor expansion to a complex line -/

noncomputable section
open Filter
open scoped ContDiff Topology NNReal ENNReal

namespace MMPCheck.Projective

/-- Compute the diagonal of the iterated derivative by differentiating
the restriction to a line. Each finite order uses its own neighborhood. -/
private theorem line_diagonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (x : E) (hs : ContDiffAt ℂ ∞ f x) (v : E) (n : ℕ) :
    let L := ContinuousLinearMap.toSpanSingleton ℂ v
    iteratedFDeriv ℂ n ((fun w => f (x + w)) ∘ L) 0 (fun _ => 1) =
      iteratedFDeriv ℂ n f x (fun _ => v) := by
  intro L
  have ht : ContDiffAt ℂ ∞ (fun w : E => x + w) (L 0) :=
    contDiffAt_const.add contDiffAt_id
  have hf : ContDiffAt ℂ ∞ f (x + L 0) := by simpa only [map_zero, add_zero] using hs
  have hF : ContDiffAt ℂ ∞ (fun w => f (x + w)) (L 0) := hf.fun_comp _ ht
  obtain ⟨u, hu, hu'⟩ := hF.contDiffOn (m := n) (by simp) (by simp)
  obtain ⟨s, hsu, ho, hx⟩ := mem_nhds_iff.mp hu
  have hp := ho.preimage L.continuous
  have hz : (0 : ℂ) ∈ L ⁻¹' s := hx
  have h := L.iteratedFDerivWithin_comp_right (hu'.mono hsu) ho.uniqueDiffOn
    hp.uniqueDiffOn (x := 0) hx (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hp hz, iteratedFDerivWithin_of_isOpen n ho hx] at h
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  simp [L]

/-- Cauchy's formula on the disk of radius two, evaluated at one,
gives the Taylor expansion in the direction v. -/
theorem line_expansion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (x : E) (r : ℝ) (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (Metric.ball x r)) (hs : ContDiffAt ℂ ∞ f x)
    (v : E) (hv : ‖v‖ < r / 2) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) * iteratedFDeriv ℂ n f x (fun _ => v))
      (f (x + v)) := by
  let L := ContinuousLinearMap.toSpanSingleton ℂ v
  let g := (fun w => f (x + w)) ∘ L
  have hg : DifferentiableOn ℂ g (Metric.closedBall 0 (2 : ℝ≥0)) := by
    have ha : Differentiable ℂ (fun z : ℂ => x + L z) :=
      (differentiable_const x).add L.differentiable
    refine hd.comp ha.differentiableOn ?_
    intro z hz
    have hz' : ‖z‖ ≤ 2 := by simpa using hz
    change x + L z ∈ Metric.ball x r
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    change ‖z • v‖ < r
    rw [norm_smul, ← div_lt_one hr, mul_div_assoc]
    have hvr : ‖v‖ / r < 1 / 2 := (div_lt_iff₀ hr).mpr (by linarith)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hz' (div_nonneg (norm_nonneg _) hr.le))
      (by linarith)
  have h1 : (1 : ℂ) ∈ Metric.eball 0 (↑(2 : ℝ≥0) : ℝ≥0∞) := by
    rw [Metric.eball_coe]
    norm_num
  have hsum := (hg.hasFPowerSeriesOnBall (by norm_num)).hasSum_iteratedFDeriv h1
  have he (n : ℕ) : iteratedFDeriv ℂ n g 0 (fun _ => 1) =
      iteratedFDeriv ℂ n f x (fun _ => v) := line_diagonal f x hs v n
  have hval : g (0 + 1) = f (x + v) := by simp [g, L]
  simpa only [he, hval, smul_eq_mul] using hsum

end MMPCheck.Projective
end
