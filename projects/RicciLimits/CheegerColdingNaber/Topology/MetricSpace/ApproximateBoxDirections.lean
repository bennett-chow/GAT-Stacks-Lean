/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.L2Product
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Source coordinate quotients with explicit approximation error.
Application: CN15 published (3.107)--(3.111), with a safe square-root aspect modulus. -/
noncomputable section
open Set Metric WithLp
open scoped NNReal

namespace WithLp
/-- Source difference quotients are controlled away from a longitudinal strip,
using actual distance distortion and coordinate errors. -/
theorem source_direction_quotients_le_of_approximation
    {M Y : Type*} [PseudoMetricSpace M] [PseudoMetricSpace Y]
    (F : M → WithLp 2 (ℝ × Y)) (u v : M → ℝ) (V : Y → ℝ)
    (C : ℝ≥0) (hV : LipschitzWith C V) (x y : M)
    {ε δ D : ℝ} (hε : 0 ≤ ε) (hεδ : ε < δ) (hD : 0 ≤ D)
    (hdist : |dist x y - dist (F x) (F y)| ≤ ε)
    (hux : |u x - (F x).fst| ≤ ε) (huy : |u y - (F y).fst| ≤ ε)
    (hvx : |v x - V (F x).snd| ≤ ε) (hvy : |v y - V (F y).snd| ≤ ε)
    (htrans : dist (F x).snd (F y).snd ≤ D)
    (hsep : δ ≤ |(F x).fst - (F y).fst|) :
    |v x - v y| / dist x y ≤ ((C : ℝ) * D + 2 * ε) / (δ - ε) ∧
      Real.sqrt (max 0 (1 - |u x - u y| / dist x y)) ≤
        D / δ + Real.sqrt (3 * ε / (δ - ε)) := by
  have hlong := dist_fst_le (F x) (F y)
  rw [Real.dist_eq] at hlong
  have hlower : δ - ε ≤ dist x y := by linarith [(abs_le.mp hdist).1]
  have hden : 0 < δ - ε := sub_pos.mpr hεδ
  have hxy : 0 < dist x y := hden.trans_le hlower
  have hvmain := hV.dist_le_mul (F x).snd (F y).snd
  rw [Real.dist_eq] at hvmain
  have hvbound : |v x - v y| ≤ (C : ℝ) * D + 2 * ε := by
    have htri := abs_add_three (v x - V (F x).snd)
      (V (F x).snd - V (F y).snd) (V (F y).snd - v y)
    rw [show v x - V (F x).snd + (V (F x).snd - V (F y).snd) +
      (V (F y).snd - v y) = v x - v y by ring,
      abs_sub_comm (V (F y).snd) (v y)] at htri
    have hm := mul_le_mul_of_nonneg_left htrans C.coe_nonneg
    linarith
  have hubound : |(F x).fst - (F y).fst| ≤ |u x - u y| + 2 * ε := by
    have htri := abs_add_three ((F x).fst - u x) (u x - u y) (u y - (F y).fst)
    rw [show (F x).fst - u x + (u x - u y) + (u y - (F y).fst) =
      (F x).fst - (F y).fst by ring, abs_sub_comm (F x).fst (u x)] at htri
    linarith
  constructor
  · exact (div_le_div_of_nonneg_right hvbound hxy.le).trans
      (div_le_div_of_nonneg_left (by positivity) hden hlower)
  · let A := |(F x).fst - (F y).fst|
    let T := dist (F x) (F y)
    let d := dist x y
    let U := |u x - u y|
    have hδ : 0 < δ := lt_of_le_of_lt hε hεδ
    have hT : 0 < T := hδ.trans_le (hsep.trans hlong)
    have hA : 0 ≤ A := abs_nonneg _
    have hAT : A ≤ T := hlong
    have hU : A - U ≤ 2 * ε := by dsimp [A, U]; linarith
    have hdT : d - T ≤ ε := (abs_le.mp hdist).2
    have haux : A * d - U * T ≤ 3 * ε * T := by
      calc
        _ = A * (d - T) + T * (A - U) := by ring
        _ ≤ A * ε + T * (2 * ε) := add_le_add
          (mul_le_mul_of_nonneg_left hdT hA) (mul_le_mul_of_nonneg_left hU hT.le)
        _ ≤ T * ε + T * (2 * ε) := add_le_add
          (mul_le_mul_of_nonneg_right hAT hε) le_rfl
        _ = _ := by ring
    have hdpos : 0 < d := hxy
    have herr : A / T - U / d ≤ 3 * ε / d := by
      apply (le_div_iff₀ hdpos).mpr
      have he : T * ((A / T - U / d) * d) = A * d - U * T := by
        field_simp [hT.ne', hdpos.ne']
      nlinarith [haux]
    let β := 1 - A / T
    let γ := 3 * ε / d
    have hβ : 0 ≤ β := sub_nonneg.mpr ((div_le_one hT).mpr hAT)
    have hγ : 0 ≤ γ := div_nonneg (by positivity) hxy.le
    have hmax : max 0 (1 - U / d) ≤ β + γ := by
      apply max_le (add_nonneg hβ hγ)
      dsimp [β, γ]
      linarith
    have hsqrt : Real.sqrt (β + γ) ≤ Real.sqrt β + Real.sqrt γ := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))).mp
      rw [Real.sq_sqrt (add_nonneg hβ hγ)]
      nlinarith [Real.sq_sqrt hβ, Real.sq_sqrt hγ,
        mul_nonneg (Real.sqrt_nonneg β) (Real.sqrt_nonneg γ)]
    have hmodel : Real.sqrt β ≤ D / δ := by
      have H := prod_sqrt_fst_defect_le (F x) (F y) hT
      rw [Real.dist_eq] at H
      exact H.trans ((div_le_div_of_nonneg_right htrans hT.le).trans
        (div_le_div_of_nonneg_left hD hδ (hsep.trans hlong)))
    exact (Real.sqrt_le_sqrt hmax).trans (hsqrt.trans (add_le_add hmodel
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hden hlower))))
end WithLp
