/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.Linarith

/-! # Finite averages uniform in an auxiliary compact parameter

A partition by normalized distance cutoffs gives the weights. They
depend on the first variable only. This will let us apply the maximum
principle to a finite sum of smooth functions on a disk.
-/

open Set Metric MeasureTheory

namespace Metric

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- Normalize distance cutoffs subordinate to a finite ball cover. -/
theorem exists_finite_weights {δ : ℝ} (hd : 0 < δ) :
    ∃ (s : Finset X) (p : X → X → ℝ), (∀ i, Continuous (p i)) ∧
      (∀ i x, 0 ≤ p i x) ∧ (∀ i x, 0 < p i x → dist x i < δ) ∧
      ∀ x, ∑ i ∈ s, p i x = 1 := by
  classical
  obtain ⟨u, _, hu, cover⟩ := isCompact_univ.finite_cover_balls hd (X := X)
  let s := hu.toFinset
  let f : X → X → ℝ := fun i x => max 0 (δ - dist x i)
  let b := fun x => ∑ i ∈ s, f i x
  have cf (i : X) : Continuous (f i) := by unfold f; fun_prop
  have cb : Continuous b := continuous_finsetSum _ fun i _ => cf i
  have pos (x : X) : 0 < b x := by
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp (cover (mem_univ x))
    refine Finset.sum_pos' (fun j _ => le_max_left _ _) ⟨i, hu.mem_toFinset.mpr hi, ?_⟩
    exact (sub_pos.mpr (mem_ball.mp h)).trans_le (le_max_right _ _)
  refine ⟨s, fun i x => f i x / b x, fun i => (cf i).div cb (fun x => (pos x).ne'),
    fun i x => div_nonneg (le_max_left _ _) (pos x).le, ?_, fun x => ?_⟩
  · intro i x hp
    by_contra! h
    have hz : f i x = 0 := max_eq_left (sub_nonpos.mpr h)
    simp [hz] at hp
  · rw [← Finset.sum_div]
    exact div_self (pos x).ne'

end Metric

namespace MeasureTheory

variable {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [PseudoMetricSpace Y] [CompactSpace Y]

/-- The same finite convex combination approximates all the integrals
from above. A one-sided estimate suffices for the maximum principle. -/
theorem exists_finite_upper_average (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → Y → ℝ} (hf : Continuous (Function.uncurry f)) {ε : ℝ} (he : 0 < ε) :
    ∃ (s : Finset X) (w : X → ℝ), (∀ i, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1 ∧
      ∀ y, ∑ i ∈ s, w i * f i y ≤ (∫ x, f x y ∂μ) + ε := by
  obtain ⟨δ, hd, close⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) ε he
  obtain ⟨s, p, cp, nonneg, near, total⟩ := Metric.exists_finite_weights (X := X) hd
  have ip (i : X) : Integrable (p i) μ :=
    (cp i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨s, fun i => ∫ x, p i x ∂μ, fun i => integral_nonneg (nonneg i), ?_, fun y => ?_⟩
  · rw [← integral_finsetSum s (fun i _ => ip i)]
    simp only [total, integral_const, probReal_univ, one_smul]
  · have cy : Continuous (fun x => f x y) :=
      hf.comp (continuous_id.prodMk (continuous_const (y := y)))
    have iy : Integrable (fun x => f x y) μ :=
      cy.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have iw (i : X) : Integrable (fun x => p i x * f i y) μ := (ip i).mul_const _
    simp only [← integral_mul_const]
    rw [← integral_finsetSum s (fun i _ => iw i)]
    have goal : (∫ x, f x y ∂μ) + ε = ∫ x, f x y + ε ∂μ := by
      rw [integral_add iy (integrable_const ε), integral_const, probReal_univ, one_smul]
    rw [goal]
    refine integral_mono (integrable_finsetSum s (fun i _ => iw i))
      (iy.add (integrable_const ε)) ?_
    intro x
    calc
      ∑ i ∈ s, p i x * f i y ≤ ∑ i ∈ s, p i x * (f x y + ε) := by
        apply Finset.sum_le_sum
        intro i _
        rcases (nonneg i x).eq_or_lt with hz | hp
        · simp [← hz]
        have d : dist (i, y) (x, y) < δ := by
          rw [Prod.dist_eq, dist_self, dist_comm]
          exact max_lt (near i x hp) hd
        have h : |f i y - f x y| < ε := Real.dist_eq _ _ ▸ close d
        exact mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp h).2]) hp.le
      _ = f x y + ε := by rw [← Finset.sum_mul, total, one_mul]

end MeasureTheory
