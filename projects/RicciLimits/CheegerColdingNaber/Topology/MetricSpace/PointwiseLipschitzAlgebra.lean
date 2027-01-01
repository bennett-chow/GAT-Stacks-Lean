/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.PointwiseLipschitz
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Order.Filter.ENNReal

/-! Algebra of actual pointwise upper slopes; no differentiability is assumed. -/
noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BigOperators
namespace Metric
variable {X : Type*} [MetricSpace X]

/-- Scalar multiplication scales the actual upper slope, including infinite slopes. -/
theorem pointwiseLipschitz_const_mul (F : X → ℝ) (a : ℝ) (x : X) :
    pointwiseLipschitz (fun y => a * F y) x =
      ENNReal.ofReal |a| * pointwiseLipschitz F x := by
  unfold pointwiseLipschitz
  simp only [Real.dist_eq, ← mul_sub, abs_mul, mul_div_assoc,
    ENNReal.ofReal_mul (abs_nonneg a)]
  exact ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top

/-- The upper slope is subadditive, even for maps without global Lipschitz bounds. -/
theorem pointwiseLipschitz_add_le (F G : X → ℝ) (x : X) :
    pointwiseLipschitz (fun y => F y + G y) x ≤
      pointwiseLipschitz F x + pointwiseLipschitz G x := by
  by_cases hF : pointwiseLipschitz F x = ⊤
  · simp [hF]
  by_cases hG : pointwiseLipschitz G x = ⊤
  · simp [hG]
  let a := (pointwiseLipschitz F x).toReal
  let b := (pointwiseLipschitz G x).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hεr : 0 < (ε : ℝ) := hε
  obtain ⟨r, hr, hFr⟩ := Metric.exists_local_bound_of_pointwise_lt F x
    ((ENNReal.lt_ofReal_iff_toReal_lt hF).mpr (by change a < a + (ε : ℝ) / 2; linarith))
  obtain ⟨s, hs, hGs⟩ := Metric.exists_local_bound_of_pointwise_lt G x
    ((ENNReal.lt_ofReal_iff_toReal_lt hG).mpr (by change b < b + (ε : ℝ) / 2; linarith))
  have hlocal : ∀ y, dist x y < min r s →
      dist (F x + G x) (F y + G y) ≤ (a + b + ε) * dist x y := by
    intro y hy
    have h1 := hFr y (hy.trans_le (min_le_left _ _))
    have h2 := hGs y (hy.trans_le (min_le_right _ _))
    calc
      dist (F x + G x) (F y + G y) ≤ dist (F x) (F y) + dist (G x) (G y) := dist_add_add_le _ _ _ _
      _ ≤ (a + (ε : ℝ) / 2) * dist x y + (b + (ε : ℝ) / 2) * dist x y := add_le_add h1 h2
      _ = (a + b + ε) * dist x y := by ring
  have hh := pointwiseLipschitz_le_of_local_bound (fun y => F y + G y) x
    (by positivity : 0 ≤ a + b + ε) (lt_min hr hs) hlocal
  simpa only [ENNReal.ofReal_add (add_nonneg ha hb) ε.coe_nonneg,
    ENNReal.ofReal_add ha hb, a, b, ENNReal.ofReal_toReal hF,
    ENNReal.ofReal_toReal hG, ENNReal.ofReal_coe_nnreal] using hh

/-- Changing a map by a globally Lipschitz error changes its finite upper slope
by at most the error's Lipschitz constant. -/
theorem _root_.LipschitzWith.pointwiseLipschitz_toReal_sub_le
    {F G : X → ℝ} {B D : ℝ≥0} (hG : LipschitzWith B G)
    (hD : LipschitzWith D (fun y => F y - G y)) (x : X) :
    (pointwiseLipschitz F x).toReal - (pointwiseLipschitz G x).toReal ≤ D := by
  have hh := pointwiseLipschitz_add_le (fun y => F y - G y) G x
  simp only [sub_add_cancel] at hh
  have hbound := hh.trans (add_le_add (hD.pointwiseLipschitz_le x) le_rfl)
  have hGF : pointwiseLipschitz G x ≠ ⊤ :=
    ne_of_lt ((hG.pointwiseLipschitz_le x).trans_lt ENNReal.coe_lt_top)
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, hGF⟩) hbound
  rw [ENNReal.toReal_add ENNReal.coe_ne_top hGF, ENNReal.coe_toReal] at ht
  linarith
end Metric
