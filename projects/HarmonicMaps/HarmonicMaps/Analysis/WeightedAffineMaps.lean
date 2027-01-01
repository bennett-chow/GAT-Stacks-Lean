/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.SecondDerivativeProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Derivative estimates for weighted affine maps

First and second derivative bounds retain the separate affine displacement and
linear-part errors. Summing these bounds supplies the quantitative estimates for
smooth interpolations of affine projections without treating an almost projection
as an exact retraction.
-/
open ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- First derivative of a scalar-weighted affine map, with separate displacement
and slope factors. -/
theorem norm_fderiv_smul_affine_le {φ : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (A : E →L[ℝ] F) (b : F) :
    ‖fderiv ℝ (fun y => φ y • (A y + b)) x‖ ≤
      |φ x| * ‖A‖ + ‖fderiv ℝ φ x‖ * ‖A x + b‖ := by
  rw [fderiv_fun_smul hφ (A.differentiableAt.add_const b), fderiv_add_const, A.fderiv]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs]
  rw [norm_smulRight_apply]

/-- Second derivative of a scalar-weighted affine map. The factor two accounts
for the two mixed first-derivative terms. -/
theorem norm_fderiv_fderiv_smul_affine_le {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (A : E →L[ℝ] F) (b : F) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fun y => φ y • (A y + b))) x‖ ≤
      2 * ‖fderiv ℝ φ x‖ * ‖A‖ + ‖fderiv ℝ (fderiv ℝ φ) x‖ * ‖A x + b‖ := by
  have haf : ContDiff ℝ 2 (fun y => A y + b) := A.contDiff.add contDiff_const
  have h := hφ.contDiffAt.norm_fderiv_fderiv_smul_le (x := x) haf.contDiffAt
  have hd : fderiv ℝ (fun y => A y + b) = fun _ => A := by
    funext y
    rw [fderiv_add_const, A.fderiv]
  simpa only [hd, fderiv_const_apply, opNorm_zero, mul_zero, zero_add] using h

/-- First derivative bound for a finite interpolation of affine maps. -/
theorem norm_fderiv_sum_smul_affine_le {ι : Type*} (s : Finset ι)
    (φ : ι → E → ℝ) (A : ι → E →L[ℝ] F) (b : ι → F) {x : E}
    (hφ : ∀ i ∈ s, DifferentiableAt ℝ (φ i) x) :
    ‖fderiv ℝ (fun y => ∑ i ∈ s, φ i y • (A i y + b i)) x‖ ≤
      ∑ i ∈ s, (|φ i x| * ‖A i‖ + ‖fderiv ℝ (φ i) x‖ * ‖A i x + b i‖) := by
  have hd (i : ι) (hi : i ∈ s) :
      DifferentiableAt ℝ (fun y => φ i y • (A i y + b i)) x :=
    (hφ i hi).smul ((A i).differentiableAt.add_const (b i))
  rw [fderiv_fun_sum hd]
  exact (norm_sum_le s (fun i => fderiv ℝ (fun y => φ i y • (A i y + b i)) x)).trans
    (Finset.sum_le_sum fun i hi => norm_fderiv_smul_affine_le (hφ i hi) (A i) (b i))

/-- Second derivative bound for a finite interpolation of affine maps. It uses
actual cutoff derivatives and affine errors, with no partition identity assumed. -/
theorem norm_fderiv_fderiv_sum_smul_affine_le {ι : Type*} (s : Finset ι)
    (φ : ι → E → ℝ) (A : ι → E →L[ℝ] F) (b : ι → F)
    (hφ : ∀ i ∈ s, ContDiff ℝ 2 (φ i)) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fun y => ∑ i ∈ s, φ i y • (A i y + b i))) x‖ ≤
      ∑ i ∈ s, (2 * ‖fderiv ℝ (φ i) x‖ * ‖A i‖ +
        ‖fderiv ℝ (fderiv ℝ (φ i)) x‖ * ‖A i x + b i‖) := by
  have hc (i : ι) (hi : i ∈ s) : ContDiff ℝ 2 (fun y => φ i y • (A i y + b i)) :=
    (hφ i hi).smul ((A i).contDiff.add contDiff_const)
  exact (norm_fderiv_fderiv_sum_le s (fun i y => φ i y • (A i y + b i)) hc x).trans
    (Finset.sum_le_sum fun i hi => norm_fderiv_fderiv_smul_affine_le (hφ i hi) (A i) (b i) x)

/-- Approximation of a finite weighted affine interpolation by a reference affine
map. The partition-of-unity identity is required only near the evaluation point.
No idempotence or manifold structure is inferred from these analytic bounds. -/
theorem sum_smul_affine_approximation_bounds {ι : Type*} (s : Finset ι)
    (φ : ι → E → ℝ) (A : ι → E →L[ℝ] F) (b : ι → F)
    (P : E →L[ℝ] F) (p : F) (hφ : ∀ i ∈ s, ContDiff ℝ 2 (φ i)) (x : E)
    (hsum : ∀ᶠ y in nhds x, ∑ i ∈ s, φ i y = 1) :
    ‖(∑ i ∈ s, φ i x • (A i x + b i)) - (P x + p)‖ ≤
        ∑ i ∈ s, |φ i x| * ‖(A i - P) x + (b i - p)‖ ∧
      ‖fderiv ℝ (fun y => ∑ i ∈ s, φ i y • (A i y + b i)) x - P‖ ≤
        ∑ i ∈ s, (|φ i x| * ‖A i - P‖ +
          ‖fderiv ℝ (φ i) x‖ * ‖(A i - P) x + (b i - p)‖) ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => ∑ i ∈ s, φ i y • (A i y + b i))) x‖ ≤
        ∑ i ∈ s, (2 * ‖fderiv ℝ (φ i) x‖ * ‖A i - P‖ +
          ‖fderiv ℝ (fderiv ℝ (φ i)) x‖ * ‖(A i - P) x + (b i - p)‖) := by
  let T : E → F := fun y => ∑ i ∈ s, φ i y • (A i y + b i)
  let R : E → F := fun y => ∑ i ∈ s, φ i y • ((A i - P) y + (b i - p))
  have hT : ContDiff ℝ 2 T := ContDiff.sum fun i hi =>
    (hφ i hi).smul ((A i).contDiff.add contDiff_const)
  have he : (fun y => T y - (P y + p)) =ᶠ[nhds x] R := by
    filter_upwards [hsum] with y hy
    dsimp only [T, R]
    have hc (i : ι) : (A i - P) y + (b i - p) = (A i y + b i) - (P y + p) := by
      simp only [sub_apply]
      abel
    simp only [hc, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hy, one_smul]
  have hd (y : E) : fderiv ℝ (fun z => T z - (P z + p)) y = fderiv ℝ T y - P := by
    rw [fderiv_fun_sub (hT.differentiable (by norm_num) y) (P.differentiableAt.add_const p),
      fderiv_add_const, P.fderiv]
  have hder : fderiv ℝ T x - P = fderiv ℝ R x := by
    rw [← hd]
    exact he.fderiv_eq
  have hder2 : fderiv ℝ (fderiv ℝ T) x = fderiv ℝ (fderiv ℝ R) x := by
    have he2 := (he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
    rw [funext hd, fderiv_sub_const] at he2
    exact he2
  refine ⟨?_, ?_, ?_⟩
  · change ‖T x - (P x + p)‖ ≤ _
    rw [he.eq_of_nhds]
    calc
      ‖R x‖ ≤ ∑ i ∈ s, ‖φ i x • ((A i - P) x + (b i - p))‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_smul, Real.norm_eq_abs]
  · change ‖fderiv ℝ T x - P‖ ≤ _
    rw [hder]
    exact norm_fderiv_sum_smul_affine_le s φ (fun i => A i - P) (fun i => b i - p)
      (fun i hi => (hφ i hi).differentiable (by norm_num) x)
  · change ‖fderiv ℝ (fderiv ℝ T) x‖ ≤ _
    rw [hder2]
    exact norm_fderiv_fderiv_sum_smul_affine_le s φ (fun i => A i - P)
      (fun i => b i - p) hφ x

/-- Scale-invariant jet estimates for a partition interpolation. The affine
errors and cutoff derivative budgets are actual pointwise data at scale `r`. -/
theorem sum_smul_affine_approximation_bounds_at_scale {ι : Type*} (s : Finset ι)
    (φ : ι → E → ℝ) (A : ι → E →L[ℝ] F) (b : ι → F)
    (P : E →L[ℝ] F) (p : F) (hφ : ∀ i ∈ s, ContDiff ℝ 2 (φ i)) (x : E)
    (hsum : ∀ᶠ y in nhds x, ∑ i ∈ s, φ i y = 1)
    {δ r M₁ M₂ : ℝ} (hδ : 0 ≤ δ) (hr : 0 ≤ r)
    (hweight : ∑ i ∈ s, |φ i x| ≤ 1)
    (hcut₁ : r * ∑ i ∈ s, ‖fderiv ℝ (φ i) x‖ ≤ M₁)
    (hcut₂ : r ^ 2 * ∑ i ∈ s, ‖fderiv ℝ (fderiv ℝ (φ i)) x‖ ≤ M₂)
    (hlinear : ∀ i ∈ s, ‖A i - P‖ ≤ δ)
    (haffine : ∀ i ∈ s, ‖(A i - P) x + (b i - p)‖ ≤ δ * r) :
    ‖(∑ i ∈ s, φ i x • (A i x + b i)) - (P x + p)‖ ≤ δ * r ∧
      ‖fderiv ℝ (fun y => ∑ i ∈ s, φ i y • (A i y + b i)) x - P‖ ≤ (1 + M₁) * δ ∧
      r * ‖fderiv ℝ (fderiv ℝ (fun y => ∑ i ∈ s, φ i y • (A i y + b i))) x‖ ≤
        (2 * M₁ + M₂) * δ := by
  obtain ⟨h₀, h₁, h₂⟩ := sum_smul_affine_approximation_bounds s φ A b P p hφ x hsum
  refine ⟨h₀.trans ?_, h₁.trans ?_, (mul_le_mul_of_nonneg_left h₂ hr).trans ?_⟩
  · calc
      _ ≤ ∑ i ∈ s, |φ i x| * (δ * r) := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (haffine i hi) (abs_nonneg _)
      _ = (∑ i ∈ s, |φ i x|) * (δ * r) := (Finset.sum_mul ..).symm
      _ ≤ 1 * (δ * r) := mul_le_mul_of_nonneg_right hweight (mul_nonneg hδ hr)
      _ = _ := one_mul _
  · calc
      _ ≤ ∑ i ∈ s, (|φ i x| * δ + ‖fderiv ℝ (φ i) x‖ * (δ * r)) := by
        apply Finset.sum_le_sum
        intro i hi
        gcongr
        · exact hlinear i hi
        · exact haffine i hi
      _ = (∑ i ∈ s, |φ i x|) * δ +
          (r * ∑ i ∈ s, ‖fderiv ℝ (φ i) x‖) * δ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        ring
      _ ≤ 1 * δ + M₁ * δ := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ r * ∑ i ∈ s, (2 * ‖fderiv ℝ (φ i) x‖ * δ +
          ‖fderiv ℝ (fderiv ℝ (φ i)) x‖ * (δ * r)) := by
        gcongr with i hi
        · exact hlinear i hi
        · exact haffine i hi
      _ = (2 * (r * ∑ i ∈ s, ‖fderiv ℝ (φ i) x‖) +
          r ^ 2 * ∑ i ∈ s, ‖fderiv ℝ (fderiv ℝ (φ i)) x‖) * δ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
          ← Finset.mul_sum]
        ring
      _ ≤ _ := by gcongr
