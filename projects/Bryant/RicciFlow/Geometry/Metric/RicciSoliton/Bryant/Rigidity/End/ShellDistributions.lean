/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.TestBumps
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.WeightedTail
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Distributional estimates on expanding shells

Weighted absolute integrability gives order-zero control against shell tests.
A Cartesian derivative raises the test order by one, by the ordinary integration
by parts formula for compactly supported tests.
-/

noncomputable section
open Filter Function Metric MeasureTheory Set
open scoped ContDiff Topology

namespace BryantBlueprint

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Shell tests of order zero are controlled directly by the weighted absolute mass. -/
theorem shellDistributionDecay_of_weight {μ : Measure E} {height u : E → ℝ}
    (hl : LipschitzWith 1 height) {b : ℝ} (hb : 0 < b)
    (hi : Integrable (fun x => Real.exp (b * height x) * |u x|) μ) :
    ShellDistributionDecay μ height u 0 := by
  let M := ∫ y, Real.exp (b * height y) * |u y| ∂μ
  have hM : 0 ≤ M := integral_nonneg fun y => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  refine ⟨Real.exp b * (M + 1), by positivity, b, hb, 0, ?_⟩
  intro x _ ψ _ hsup K hjet
  have hψ y : |ψ y| ≤ K := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hjet 0 le_rfl y
  have hK := (abs_nonneg (ψ x)).trans (hψ x)
  let A := K * Real.exp (-b * (height x - 1))
  have hint := norm_integral_le_of_norm_le (f := fun y => ψ y * u y) (hi.const_mul A)
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hy : y ∈ closedBall x 1
      · have hd := hl.dist_le_mul y x
        rw [Real.dist_eq, NNReal.coe_one, one_mul] at hd
        have hh : height x - 1 ≤ height y := by
          linarith only [(abs_le.mp (hd.trans (mem_closedBall.mp hy))).1]
        have he : 1 ≤ Real.exp (-b * (height x - 1) + b * height y) :=
          Real.one_le_exp_iff.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hh hb.le])
        change |ψ y| * |u y| ≤ (K * Real.exp (-b * (height x - 1))) *
          (Real.exp (b * height y) * |u y|)
        rw [← mul_assoc, mul_assoc K, ← Real.exp_add]
        have hmul : K * 1 ≤ K * Real.exp (-b * (height x - 1) + b * height y) :=
          mul_le_mul_of_nonneg_left he hK
        rw [mul_one] at hmul
        exact mul_le_mul_of_nonneg_right ((hψ y).trans hmul) (abs_nonneg _)
      · rw [notMem_support.mp (fun h => hy (hsup h)), abs_zero, zero_mul]
        exact mul_nonneg (mul_nonneg hK (Real.exp_pos _).le)
          (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)))
  rw [Real.norm_eq_abs, integral_const_mul] at hint
  refine hint.trans ?_
  have hsplit : Real.exp (-b * (height x - 1)) = Real.exp b * Real.exp (-b * height x) := by
    rw [← Real.exp_add]; congr 1; ring
  change (K * Real.exp (-b * (height x - 1))) * M ≤ _
  rw [hsplit]
  nlinarith only [mul_nonneg (mul_nonneg hK (Real.exp_pos b).le) (Real.exp_pos (-b * height x)).le]

/-- Testing a function which is continuous only near the support is legitimate, even
when its exterior coordinate extension is arbitrary in the compact core. -/
theorem integrable_mul_of_continuousOn_ball {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {ψ u : E → ℝ} {x : E} {r : ℝ} (hψ : ContinuousOn ψ (closedBall x r))
    (hu : ContinuousOn u (closedBall x r)) (h : support ψ ⊆ closedBall x r) :
    Integrable (fun y => ψ y * u y) μ := by
  let B := closedBall x r
  have hB : MeasurableSet B := measurableSet_closedBall
  have he : B.indicator (fun y => ψ y * u y) = (fun y => ψ y * u y) := by
    apply indicator_eq_self.2
    exact (support_mul_subset_left _ _).trans h
  rw [← he, integrable_indicator_iff hB]
  exact (hψ.mul hu).integrableOn_compact (isCompact_closedBall x r)

/-- Differentiating a distributional error in a fixed direction raises its order by
one. Classical exterior smoothness suffices for all integrations by parts. -/
theorem ShellDistributionDecay.directional {μ : Measure E} [μ.IsAddHaarMeasure]
    {height u : E → ℝ} {k : ℕ} (h : ShellDistributionDecay μ height u k)
    (hl : LipschitzWith 1 height) {S₀ : ℝ} (hu : ∀ x, S₀ < height x → ContDiffAt ℝ ∞ u x)
    (v : E) :
    ShellDistributionDecay μ height (fun y => fderiv ℝ u y v) (k + 1) := by
  obtain ⟨C, hC, b, hb, S, ht⟩ := h
  refine ⟨(‖v‖ + 1) * C, by positivity, b, hb, max S (S₀ + 1), ?_⟩
  intro x hx ψ hψ hs K hjet
  let B := closedBall x 1
  let d (w : E → ℝ) (y : E) := fderiv ℝ w y v
  have hψ' : ContDiff ℝ ∞ (d ψ) := (hψ.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hc : tsupport ψ ⊆ B := closure_minimal hs isClosed_closedBall
  have hc' : support (d ψ) ⊆ B := (subset_tsupport _).trans
    ((tsupport_fderiv_apply_subset ℝ v).trans hc)
  have huu {y} (hy : y ∈ B) : ContDiffAt ℝ ∞ u y := by
    apply hu
    have hd := hl.dist_le_mul y x
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at hd
    linarith only [(abs_le.mp (hd.trans (mem_closedBall.mp hy))).1,
      (le_max_right S (S₀ + 1)).trans_lt hx]
  have hCu : ContinuousOn u B := fun _ hy => (huu hy).continuousAt.continuousWithinAt
  have hCd : ContinuousOn (d u) B := by
    intro y hy
    have H : ContDiffAt ℝ ∞ (d u) y :=
      ((huu hy).fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const
    exact H.continuousAt.continuousWithinAt
  have hInt := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := μ) (f := ψ) (g := u) (v := v)
    (integrable_mul_of_continuousOn_ball hψ'.continuous.continuousOn hCu hc')
    (integrable_mul_of_continuousOn_ball hψ.continuous.continuousOn hCd hs)
    (integrable_mul_of_continuousOn_ball hψ.continuous.continuousOn hCu hs)
    (fun _ _ => hψ.differentiable (by simp) _)
    (fun _ hy => (huu (hc hy)).differentiableAt (by simp))
  rw [hInt, abs_neg]
  have hK : 0 ≤ K := (norm_nonneg _).trans (hjet 0 (Nat.zero_le _) x)
  have htest := ht x ((le_max_left _ _).trans_lt hx) (d ψ) hψ' hc' (‖v‖ * K) (fun j hj y => by
    have H := norm_iteratedFDeriv_clm_apply_const (c := v) (n := j) (x := y)
      (hψ.fderiv_right (m := ∞) le_rfl).contDiffAt (by simp : (j : WithTop ℕ∞) ≤ ∞)
    rw [norm_iteratedFDeriv_fderiv] at H
    exact H.trans (mul_le_mul_of_nonneg_left (hjet _ (Nat.succ_le_succ hj) y) (norm_nonneg _)))
  refine htest.trans ?_
  nlinarith only [mul_nonneg (mul_nonneg hK hC.le) (Real.exp_pos (-b * height x)).le]

end BryantBlueprint
