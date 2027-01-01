/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.MetricTestRecovery
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! Bounded uniformly continuous scalar functions admit bounded Lipschitz
approximations. On a proper metric space, compactly supported continuous
functions admit compactly supported Lipschitz uniform approximations. -/

noncomputable section
open Set Metric
open scoped NNReal CompactlySupported
namespace Metric

/-- Bounded uniformly continuous scalar data have uniformly close bounded
Lipschitz approximations with an explicitly chosen finite Lipschitz constant. -/
theorem exists_bounded_lipschitz_approximation_of_uniformContinuous
    {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    (f : X → ℝ) (huc : UniformContinuous f) (C : ℝ≥0)
    (hC : ∀ x, |f x| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : X → ℝ) (L : ℝ≥0), LipschitzWith L u ∧
      (∀ x, |u x| ≤ C) ∧ ∀ x, |u x - f x| ≤ ε := by
  obtain ⟨d, hd, hsmall⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  let L := Real.toNNReal (2 * (C : ℝ) / d)
  have hL : (L : ℝ) = 2 * (C : ℝ) / d := Real.coe_toNNReal _ (by positivity)
  have hcoarse (x y : X) : f x ≤ f y + (L : ℝ) * dist x y + ε := by
    by_cases hxy : dist x y < d
    · have he := (abs_sub_lt_iff.mp (show |f x - f y| < ε from hsmall hxy)).1
      have hn := mul_nonneg L.coe_nonneg (dist_nonneg (x := x) (y := y))
      linarith
    · have hb : f x - f y ≤ 2 * (C : ℝ) := by
        have hx := (abs_le.mp (hC x)).2
        have hy := (abs_le.mp (hC y)).1
        linarith
      have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hxy) L.coe_nonneg
      rw [hL, div_mul_cancel₀ _ hd.ne'] at hm
      rw [hL]
      linarith
  obtain ⟨u, hu, hub, hue⟩ :=
    RicciFlow.Analysis.Estimates.exists_bounded_lipschitz_approximation_of_additive_error
      (S := (univ : Set X)) Set.univ_nonempty
      (fun x : (univ : Set X) => f (x : X)) L C hε.le
      (fun x y => hcoarse (x : X) (y : X)) (fun x : (univ : Set X) => hC (x : X))
  exact ⟨u, L, hu, hub, fun x => hue ⟨x, mem_univ x⟩⟩

/-- On a proper metric space, every compactly supported continuous real
function is a uniform limit of compactly supported Lipschitz functions. -/
theorem exists_compact_lipschitz_approximation
    {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
    (f : C_c(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : X → ℝ) (L : ℝ≥0), LipschitzWith L u ∧ HasCompactSupport u ∧
      ∀ x, |u x - f x| ≤ ε := by
  let b := f.toBoundedContinuousFunction
  let C := ‖b‖₊
  obtain ⟨v, L, hv, hvb, hve⟩ := exists_bounded_lipschitz_approximation_of_uniformContinuous
    f (CompactlySupportedContinuousMapClass.uniformContinuous f) C
    (fun x => b.norm_coe_le_norm x) hε
  let o : X := Classical.choice inferInstance
  obtain ⟨a, ha⟩ := (Metric.isBounded_iff_subset_closedBall o).mp f.hasCompactSupport.isBounded
  obtain ⟨χ, hχ, hχc, hχsupp, hχ01, hχone⟩ :=
    RicciFlow.Analysis.Estimates.exists_lipschitz_radial_cutoff o
      (show a < a + 1 by linarith) (isCompact_closedBall o (a + 1))
  have hLip := lipschitzWith_mul_of_support_bound (A := 1) (B := C) hχ hv
    (fun x => by simpa only [Real.norm_of_nonneg (hχ01 x).1, NNReal.coe_one] using (hχ01 x).2)
    (fun x _ => by simpa only [Real.norm_eq_abs] using hvb x)
  refine ⟨fun x => χ x * v x, _, hLip, hχc.mul_right, ?_⟩
  intro x
  change |χ x * v x - f x| ≤ ε
  by_cases hx : x ∈ Metric.closedBall o a
  · rw [hχone x hx, one_mul]
    exact hve x
  · have hz : f x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (ha ht))
    rw [hz, sub_zero, abs_mul, abs_of_nonneg (hχ01 x).1]
    have he := hve x
    rw [hz, sub_zero] at he
    exact (mul_le_mul_of_nonneg_right (hχ01 x).2 (abs_nonneg (v x))).trans
      (by simpa only [one_mul] using he)

end Metric
