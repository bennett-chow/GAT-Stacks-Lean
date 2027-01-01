/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite weighted perturbations of actual maps

The two updates use the same finite family of scalar weights and the same
identity term. Only maps on the closed supports of the active weights need
regularity or comparison estimates. Outside a closed support the corresponding
weighted term vanishes on a neighborhood, even when its unweighted map has no
regularity there. A subpartition and a first-derivative budget give the value
error `a * s` and derivative error `b + M * a`, without a dimension factor.

Source: Chow--Jiang--Naber, Chapter6, weighted_first_order_error, V182.
-/

noncomputable section
open Set Metric ContinuousLinearMap
open scoped ContDiff Topology

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem weighted_contDiffAt_of_active {φ : E → ℝ} {f : E → E} {x : E}
    (hφ : ContDiffAt ℝ 1 φ x)
    (hf : x ∈ tsupport φ → ContDiffAt ℝ 1 f x) :
    ContDiffAt ℝ 1 (fun y => φ y • f y) x := by
  classical
  by_cases hx : x ∈ tsupport φ
  · exact hφ.smul (hf hx)
  · have hz : ContDiffAt ℝ 1 (fun _ : E => (0 : E)) x := contDiffAt_const
    apply hz.congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    change φ y = (0 : ℝ) at hy
    simp only [hy, zero_smul]

/-- First-order stability of two actual finite weighted updates. The map
estimates and regularity are required only on the closed supports at the point
of evaluation; no partition identity or affine-map premise is needed. -/
theorem weighted_map_perturbation_bounds {ι : Type*} (I : Finset ι)
    (φ : ι → E → ℝ) (p ell : ι → E → E) (x : E) {s a b M : ℝ}
    (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hφ : ∀ i ∈ I, ContDiffAt ℝ 1 (φ i) x)
    (hweight : ∀ i ∈ I, 0 ≤ φ i x) (hsum : ∑ i ∈ I, φ i x ≤ 1)
    (hcut : ∑ i ∈ I, ‖fderiv ℝ (φ i) x‖ ≤ M / s)
    (hp : ∀ i ∈ I, x ∈ tsupport (φ i) → ContDiffAt ℝ 1 (p i) x)
    (hell : ∀ i ∈ I, x ∈ tsupport (φ i) → ContDiffAt ℝ 1 (ell i) x)
    (hvalue : ∀ i ∈ I, x ∈ tsupport (φ i) → ‖p i x - ell i x‖ ≤ a * s)
    (hderiv : ∀ i ∈ I, x ∈ tsupport (φ i) →
      ‖fderiv ℝ (p i) x - fderiv ℝ (ell i) x‖ ≤ b) :
    let σ : E → E := fun y => y + ∑ i ∈ I, φ i y • (p i y - y)
    let σ₀ : E → E := fun y => y + ∑ i ∈ I, φ i y • (ell i y - y)
    ContDiffAt ℝ 1 σ x ∧ ContDiffAt ℝ 1 σ₀ x ∧
      ‖σ x - σ₀ x‖ ≤ a * s ∧ ‖fderiv ℝ σ x - fderiv ℝ σ₀ x‖ ≤ b + M * a := by
  classical
  let σ : E → E := fun y => y + ∑ i ∈ I, φ i y • (p i y - y)
  let σ₀ : E → E := fun y => y + ∑ i ∈ I, φ i y • (ell i y - y)
  let e : ι → E → E := fun i y => φ i y • (p i y - ell i y)
  have hpc (i : ι) (hi : i ∈ I) :
      ContDiffAt ℝ 1 (fun y => φ i y • (p i y - y)) x :=
    weighted_contDiffAt_of_active (hφ i hi) fun hx => (hp i hi hx).sub contDiffAt_id
  have hellc (i : ι) (hi : i ∈ I) :
      ContDiffAt ℝ 1 (fun y => φ i y • (ell i y - y)) x :=
    weighted_contDiffAt_of_active (hφ i hi) fun hx => (hell i hi hx).sub contDiffAt_id
  have hec (i : ι) (hi : i ∈ I) : ContDiffAt ℝ 1 (e i) x :=
    weighted_contDiffAt_of_active (hφ i hi) fun hx =>
      (hp i hi hx).sub (hell i hi hx)
  have hσ : ContDiffAt ℝ 1 σ x := contDiffAt_id.add (ContDiffAt.sum hpc)
  have hσ₀ : ContDiffAt ℝ 1 σ₀ x := contDiffAt_id.add (ContDiffAt.sum hellc)
  have heq : (fun y => σ y - σ₀ y) = fun y => ∑ i ∈ I, e i y := by
    funext y
    simp only [σ, σ₀, e, smul_sub, Finset.sum_sub_distrib]
    abel
  have hevalue (i : ι) (hi : i ∈ I) : ‖e i x‖ ≤ φ i x * (a * s) := by
    by_cases hx : x ∈ tsupport (φ i)
    · change ‖φ i x • (p i x - ell i x)‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hweight i hi)]
      exact mul_le_mul_of_nonneg_left (hvalue i hi hx) (hweight i hi)
    · simp only [e, image_eq_zero_of_notMem_tsupport hx, zero_smul, norm_zero, zero_mul,
        le_refl]
  have hederiv (i : ι) (hi : i ∈ I) :
      ‖fderiv ℝ (e i) x‖ ≤ φ i x * b + ‖fderiv ℝ (φ i) x‖ * (a * s) := by
    by_cases hx : x ∈ tsupport (φ i)
    · have hp' := (hp i hi hx).differentiableAt (by norm_num)
      have hell' := (hell i hi hx).differentiableAt (by norm_num)
      change ‖fderiv ℝ (fun y => φ i y • (p i y - ell i y)) x‖ ≤ _
      rw [fderiv_fun_smul ((hφ i hi).differentiableAt (by norm_num))
        (show DifferentiableAt ℝ (fun y => p i y - ell i y) x from hp'.sub hell'),
        fderiv_fun_sub hp' hell']
      calc
        _ ≤ ‖φ i x • (fderiv ℝ (p i) x - fderiv ℝ (ell i) x)‖ +
            ‖(fderiv ℝ (φ i) x).smulRight (p i x - ell i x)‖ := norm_add_le _ _
        _ = φ i x * ‖fderiv ℝ (p i) x - fderiv ℝ (ell i) x‖ +
            ‖fderiv ℝ (φ i) x‖ * ‖p i x - ell i x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hweight i hi),
            norm_smulRight_apply]
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left (hderiv i hi hx) (hweight i hi))
          (mul_le_mul_of_nonneg_left (hvalue i hi hx) (norm_nonneg _))
    · have hex : x ∉ tsupport (e i) := fun h =>
        hx (tsupport_smul_subset_left (φ i) (fun y => p i y - ell i y) h)
      simp only [fderiv_of_notMem_tsupport ℝ hex, norm_zero,
        image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx,
        zero_mul, zero_add, le_refl]
  dsimp only
  change ContDiffAt ℝ 1 σ x ∧ ContDiffAt ℝ 1 σ₀ x ∧
    ‖σ x - σ₀ x‖ ≤ a * s ∧ ‖fderiv ℝ σ x - fderiv ℝ σ₀ x‖ ≤ b + M * a
  refine ⟨hσ, hσ₀, ?_, ?_⟩
  · rw [congrFun heq x]
    calc
      ‖∑ i ∈ I, e i x‖ ≤ ∑ i ∈ I, ‖e i x‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ I, φ i x * (a * s) := Finset.sum_le_sum hevalue
      _ = (∑ i ∈ I, φ i x) * (a * s) := (Finset.sum_mul ..).symm
      _ ≤ 1 * (a * s) := mul_le_mul_of_nonneg_right hsum (mul_nonneg ha hs.le)
      _ = a * s := one_mul _
  · rw [← fderiv_fun_sub (hσ.differentiableAt (by norm_num))
      (hσ₀.differentiableAt (by norm_num)), heq,
      fderiv_fun_sum (fun i hi => (hec i hi).differentiableAt (by norm_num))]
    calc
      ‖∑ i ∈ I, fderiv ℝ (e i) x‖ ≤ ∑ i ∈ I, ‖fderiv ℝ (e i) x‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ I, (φ i x * b + ‖fderiv ℝ (φ i) x‖ * (a * s)) :=
        Finset.sum_le_sum hederiv
      _ = (∑ i ∈ I, φ i x) * b + (∑ i ∈ I, ‖fderiv ℝ (φ i) x‖) * (a * s) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ 1 * b + (M / s) * (a * s) := add_le_add
        (mul_le_mul_of_nonneg_right hsum hb)
        (mul_le_mul_of_nonneg_right hcut (mul_nonneg ha hs.le))
      _ = b + M * a := by
        have hcancel : (M / s) * (a * s) = M * a := by
          calc
            (M / s) * (a * s) = (M * a) * (s / s) := by ring
            _ = M * a := by rw [div_self hs.ne', mul_one]
        rw [one_mul, hcancel]

end Normed

end
