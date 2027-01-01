/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.SchauderConstants
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.Quotient

/-! # A small interior ball where Lipschitz coefficients satisfy Schauder absorption -/

noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace DifferentialGeometry.HarmonicRadius
open Analysis.Schauder

theorem holderOnWith_iff_dist_bound_real {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {s : Set X} {C α : ℝ≥0} : HolderOnWith C α f s ↔
      ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (α : ℝ) := by
  refine ⟨fun h _ hx _ hy => h.dist_le hx hy, fun h x hx y hy => ?_⟩
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  exact h x hx y hy

variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)

omit [NeZero n] in
theorem exists_small_coefficient_allowance (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (α : ℝ≥0) : ∃ t : ℝ≥0, 0 < t ∧ spdLaplacianSchauderDefectConst A hA α
      (∑ _i : Fin n, ∑ _j : Fin n, (t + t)) (∑ _i : Fin n, ∑ _j : Fin n, t) < 1 := by
  let D := spdLaplacianSchauderDefectConst A hA α
    (∑ _i : Fin n, ∑ _j : Fin n, (1 + 1)) (∑ _i : Fin n, ∑ _j : Fin n, 1)
  let t : ℝ≥0 := (1 + D)⁻¹
  refine ⟨t, inv_pos.mpr (by positivity), ?_⟩
  have heq (c : ℝ≥0) : (∑ _i : Fin n, ∑ _j : Fin n, t * c) =
      t * ∑ _i : Fin n, ∑ _j : Fin n, c := by simp; ring
  rw [show t + t = t * (1 + 1) by ring, heq,
    show (∑ _i : Fin n, ∑ _j : Fin n, t) = t * ∑ _i : Fin n, ∑ _j : Fin n, 1 by
      simpa only [mul_one] using heq 1, spdLaplacianSchauderDefectConst_nnreal_mul]
  change (1 + D)⁻¹ * D < 1
  rw [inv_mul_lt_iff₀ (by positivity : (0 : ℝ≥0) < 1 + D), mul_one]
  exact lt_add_of_pos_left _ zero_lt_one

omit [NeZero n] in
theorem exists_holder_coefficient_ball (c : E) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {E' : Type*} [PseudoMetricSpace E'] (a : Fin n → Fin n → E → E')
    {Λ α t : ℝ≥0} (hL : ∀ i j, LipschitzOnWith Λ (a i j) (ball c R₀))
    (hα : α < 1) (ht : 0 < t) :
    ∃ R : ℝ, 0 < R ∧ R < R₀ ∧
      (∀ i j, HolderOnWith t α (a i j) (ball c R)) ∧
      ∀ i j x, x ∈ ball c R → dist (a i j c) (a i j x) ≤ t := by
  let p := 1 - (α : ℝ)
  have hp : 0 < p := sub_pos.mpr (by exact_mod_cast hα)
  have hc : ContinuousAt (fun s : ℝ => (Λ : ℝ) * (2 * |s|) ^ p + Λ * |s|) 0 := by
    fun_prop (disch := positivity)
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, (Λ : ℝ) * (2 * |s|) ^ p + Λ * |s| < t :=
    hc.eventually_lt (continuousAt_const : ContinuousAt (fun _ : ℝ => (t : ℝ)) 0) (by
      simpa only [abs_zero, mul_zero, Real.zero_rpow hp.ne', add_zero] using
      (show (0 : ℝ) < t from ht))
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp hsmall
  let R := min (s / 2) (R₀ / 2)
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  have hRs : R < s := (min_le_left ..).trans_lt (by linarith)
  have hRR : R < R₀ := (min_le_right ..).trans_lt (by linarith)
  have hbounds : (Λ : ℝ) * (2 * R) ^ p + Λ * R < t := by
    have hmem : R ∈ ball (0 : ℝ) s := mem_ball.mpr (by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos hR] using hRs)
    have := hsub hmem
    simpa only [Set.mem_ofPred_eq, abs_of_pos hR] using this
  have h1 : (Λ : ℝ) * (2 * R) ^ p ≤ t := by linarith [mul_nonneg Λ.coe_nonneg hR.le]
  have h2 : (Λ : ℝ) * R ≤ t := by
    have hpos := mul_nonneg Λ.coe_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 2 * R) p)
    linarith
  have hinc := ball_subset_ball (x := c) hRR.le
  refine ⟨R, hR, hRR, ?_, ?_⟩
  · intro i j
    rw [holderOnWith_iff_dist_bound_real]
    intro x hx y hy
    have hh := (hL i j).dist_le_mul x (hinc hx) y (hinc hy)
    by_cases hxy : dist x y = 0
    · rw [hxy, mul_zero] at hh
      exact hh.trans (by positivity)
    have hd : dist x y < 2 * R := lt_of_le_of_lt (dist_triangle_right x y c)
      (by linarith [mem_ball.mp hx, mem_ball.mp hy])
    have hsplit : dist x y = (dist x y ^ p) * dist x y ^ (α : ℝ) := by
      rw [← Real.rpow_add (lt_of_le_of_ne dist_nonneg (Ne.symm hxy)),
        show p + (α : ℝ) = 1 by dsimp [p]; ring, Real.rpow_one]
    calc
      _ ≤ (Λ : ℝ) * dist x y := hh
      _ = ((Λ : ℝ) * dist x y ^ p) * dist x y ^ (α : ℝ) := by
        rw [mul_assoc, ← hsplit]
      _ ≤ _ := by
        have hpow := Real.rpow_le_rpow dist_nonneg hd.le hp.le
        exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hpow Λ.coe_nonneg).trans h1)
          (by positivity)
  · intro i j x hx
    have hh := (hL i j).dist_le_mul c (mem_ball_self hR₀) x (hinc hx)
    rw [dist_comm c x] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (mem_ball.mp hx).le Λ.coe_nonneg).trans h2)

end DifferentialGeometry.HarmonicRadius
