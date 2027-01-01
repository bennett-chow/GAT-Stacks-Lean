/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Topology.MetricSpace.AsymptoticLipschitzCalculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! A bounded Lipschitz multiplier controls the actual local asymptotic
Lipschitz constant. The multiplier's global bound avoids an invalid zero-times-
infinity rule at its zeros; the other scalar function need not be continuous. -/

noncomputable section
open Set Filter
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace Metric
variable {X : Type*} [PseudoMetricSpace X]

private theorem asymptoticLipschitz_mul_le_local
    {f g : X → ℝ} {C L K : ℝ≥0} (hf : LipschitzWith L f)
    (hC : ∀ y, ‖f y‖ ≤ C) {x : X} {r : ℝ} (hr : 0 < r)
    (hg : LipschitzOnWith K g (ball x r)) :
    asymptoticLipschitz (fun y => f y * g y) x ≤
      (C : ℝ≥0∞) * K + (‖g x‖₊ : ℝ≥0∞) * L := by
  have hgc : ContinuousAt g x :=
    hg.continuousOn.continuousAt (ball_mem_nhds x hr)
  have hb (ε : ℝ) (hε : 0 < ε) :
      asymptoticLipschitz (fun y => f y * g y) x ≤
        ENNReal.ofReal ((C : ℝ) * K + (‖g x‖ + ε) * L) := by
    obtain ⟨s, hs, hsg⟩ := Metric.eventually_nhds_iff.mp
      (hgc.norm.eventually (gt_mem_nhds (lt_add_of_pos_right ‖g x‖ hε)))
    let ε' : ℝ≥0 := ⟨ε, hε.le⟩
    have hprod : LipschitzOnWith (C * K + (‖g x‖₊ + ε') * L)
        (fun y => f y * g y) (ball x (min r s)) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro y hy z hz
      have hy' : y ∈ ball x r := hy.trans_le (min_le_left r s)
      have hz' : z ∈ ball x r := hz.trans_le (min_le_left r s)
      have hzbound : ‖g z‖ ≤ ‖g x‖ + ε :=
        (hsg (hz.trans_le (min_le_right r s))).le
      have he : f y * g y - f z * g z = f y * (g y - g z) + g z * (f y - f z) := by ring
      rw [Real.dist_eq, he]
      calc
        _ ≤ |f y * (g y - g z)| + |g z * (f y - f z)| := abs_add_le _ _
        _ ≤ (C : ℝ) * ((K : ℝ) * dist y z) +
            (‖g x‖ + ε) * ((L : ℝ) * dist y z) := by
          simp only [abs_mul]
          exact add_le_add
            (mul_le_mul (hC y) (hg.dist_le_mul y hy' z hz') (abs_nonneg _) C.coe_nonneg)
            (mul_le_mul hzbound (hf.dist_le_mul y z) (abs_nonneg _) (by positivity))
        _ = _ := by
          change (C : ℝ) * (K * dist y z) + (‖g x‖ + ε) * (L * dist y z) =
            ((C : ℝ) * K + (‖g x‖ + ε) * L) * dist y z
          ring
    have h := asymptoticLipschitz_le_of_lipschitzOn (lt_min hr hs) hprod
    convert h using 1
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  have hlim : Tendsto
      (fun n : ℕ => ENNReal.ofReal ((C : ℝ) * K + (‖g x‖ + 1 / (n + 1 : ℝ)) * L))
      atTop (𝓝 (ENNReal.ofReal ((C : ℝ) * K + ‖g x‖ * L))) := by
    apply (ENNReal.continuous_ofReal.tendsto _).comp
    simpa using tendsto_const_nhds.add
      ((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).mul_const (L : ℝ))
  have h := ge_of_tendsto hlim (Eventually.of_forall fun n : ℕ =>
    hb (1 / (n + 1 : ℝ)) (by positivity))
  convert h using 1
  rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add,
    ← ENNReal.ofReal_coe_nnreal]
  rfl

theorem asymptoticLipschitz_mul_le_of_bounded
    {f : X → ℝ} {C L : ℝ≥0} (hf : LipschitzWith L f)
    (hC : ∀ y, ‖f y‖ ≤ C) (g : X → ℝ) (x : X) :
    asymptoticLipschitz (fun y => f y * g y) x ≤
      (C : ℝ≥0∞) * asymptoticLipschitz g x + (‖g x‖₊ : ℝ≥0∞) * L := by
  by_cases hC0 : C = 0
  · subst C
    have hf0 : f = 0 := by
      funext y
      exact norm_le_zero_iff.mp (hC y)
    simp [hf0]
  have hC' : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC0
  conv_rhs => unfold asymptoticLipschitz
  simp_rw [ENNReal.mul_iInf_of_ne hC' ENNReal.coe_ne_top, ENNReal.iInf_add]
  exact le_iInf fun r => le_iInf fun hr => le_iInf fun K => le_iInf fun hK =>
    asymptoticLipschitz_mul_le_local hf hC hr hK
end Metric

namespace BoundedContinuousFunction
variable {X : Type*} [PseudoMetricSpace X]

theorem lipschitzWith_mul_real {f g : X →ᵇ ℝ} {K L : ℝ≥0}
    (hf : LipschitzWith K f) (hg : LipschitzWith L g) :
    LipschitzWith (‖f‖₊ * L + ‖g‖₊ * K) (f * g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (f x * g x) (f y * g y) ≤ _
  have he : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
  rw [Real.dist_eq, he]
  calc
    _ ≤ |f x * (g x - g y)| + |g y * (f x - f y)| := abs_add_le _ _
    _ ≤ ‖f‖ * ((L : ℝ) * dist x y) + ‖g‖ * ((K : ℝ) * dist x y) := by
      simp only [abs_mul]
      exact add_le_add
        (mul_le_mul (f.norm_coe_le_norm x) (hg.dist_le_mul x y) (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul (g.norm_coe_le_norm y) (hf.dist_le_mul x y) (abs_nonneg _) (norm_nonneg _))
    _ = _ := by
      change ‖f‖ * ((L : ℝ) * dist x y) + ‖g‖ * ((K : ℝ) * dist x y) =
        (‖f‖ * L + ‖g‖ * K) * dist x y
      ring
end BoundedContinuousFunction
