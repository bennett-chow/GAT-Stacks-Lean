/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.SecondDerivativeBounds
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Product Hessian bounds retaining the separate value and derivative factors. -/
open ContinuousLinearMap
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The local second derivative product rule for a scalar times a vector. -/
theorem ContDiffAt.fderiv_fderiv_smul_apply {φ : E → ℝ} {f : E → F} {x : E}
    (hφ : ContDiffAt ℝ 2 φ x) (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => φ y • f y)) x v w =
      φ x • fderiv ℝ (fderiv ℝ f) x v w +
      fderiv ℝ φ x v • fderiv ℝ f x w +
      fderiv ℝ φ x w • fderiv ℝ f x v +
      fderiv ℝ (fderiv ℝ φ) x v w • f x := by
  have hdφ := hφ.differentiableAt (by norm_num)
  have hdf := hf.differentiableAt (by norm_num)
  have hDφ := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hprod : ContDiffAt ℝ 2 (fun y => φ y • f y) x := hφ.smul hf
  have hDprod := (hprod.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfun : (fun y => fderiv ℝ (fun z => φ z • f z) y w) =ᶠ[nhds x]
      fun y => φ y • fderiv ℝ f y w + fderiv ℝ φ y w • f y := by
    filter_upwards [hφ.eventually (by norm_num), hf.eventually (by norm_num)] with y hφy hfy
    rw [fderiv_fun_smul (hφy.differentiableAt (by norm_num))
      (hfy.differentiableAt (by norm_num))]
    rfl
  have h := congrArg (fun L : E →L[ℝ] F => L v) hfun.fderiv_eq
  have hdFw := hDf.clm_apply (differentiableAt_const w)
  have hdφw := hDφ.clm_apply (differentiableAt_const w)
  have hdA : DifferentiableAt ℝ (fun y => φ y • fderiv ℝ f y w) x := hdφ.smul hdFw
  have hdB : DifferentiableAt ℝ (fun y => fderiv ℝ φ y w • f y) x := hdφw.smul hdf
  rw [fderiv_clm_apply hDprod (differentiableAt_const w),
    fderiv_fun_add hdA hdB,
    fderiv_fun_smul hdφ hdFw, fderiv_fun_smul hdφw hdf,
    fderiv_clm_apply hDf (differentiableAt_const w),
    fderiv_clm_apply hDφ (differentiableAt_const w)] at h
  simpa only [fderiv_const_apply, comp_zero, zero_add, flip_apply,
    add_apply, smulRight_apply, smul_apply, add_assoc] using h

/-- First derivative product bound at one point. -/
theorem norm_fderiv_smul_le {φ : E → ℝ} {f : E → F} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hf : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ (fun y => φ y • f y) x‖ ≤
      |φ x| * ‖fderiv ℝ f x‖ + ‖fderiv ℝ φ x‖ * ‖f x‖ := by
  rw [fderiv_fun_smul hφ hf]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, norm_smulRight_apply]

/-- The Hessian product estimate retains both unmixed terms and both mixed terms. -/
theorem ContDiffAt.norm_fderiv_fderiv_smul_le {φ : E → ℝ} {f : E → F} {x : E}
    (hφ : ContDiffAt ℝ 2 φ x) (hf : ContDiffAt ℝ 2 f x) :
    ‖fderiv ℝ (fderiv ℝ (fun y => φ y • f y)) x‖ ≤
      |φ x| * ‖fderiv ℝ (fderiv ℝ f) x‖ +
      2 * ‖fderiv ℝ φ x‖ * ‖fderiv ℝ f x‖ +
      ‖fderiv ℝ (fderiv ℝ φ) x‖ * ‖f x‖ := by
  apply opNorm_le_bound _ (by positivity)
  intro v
  apply opNorm_le_bound _ (by positivity)
  intro w
  rw [hφ.fderiv_fderiv_smul_apply hf]
  calc
    _ ≤ ‖φ x • fderiv ℝ (fderiv ℝ f) x v w‖ +
        ‖fderiv ℝ φ x v • fderiv ℝ f x w‖ +
        ‖fderiv ℝ φ x w • fderiv ℝ f x v‖ +
        ‖fderiv ℝ (fderiv ℝ φ) x v w • f x‖ :=
      (norm_add_le _ _).trans (add_le_add norm_add₃_le le_rfl)
    _ ≤ |φ x| * (‖fderiv ℝ (fderiv ℝ f) x‖ * ‖v‖ * ‖w‖) +
        (‖fderiv ℝ φ x‖ * ‖v‖) * (‖fderiv ℝ f x‖ * ‖w‖) +
        (‖fderiv ℝ φ x‖ * ‖w‖) * (‖fderiv ℝ f x‖ * ‖v‖) +
        (‖fderiv ℝ (fderiv ℝ φ) x‖ * ‖v‖ * ‖w‖) * ‖f x‖ := by
      simp only [norm_smul]
      change |φ x| * ‖fderiv ℝ (fderiv ℝ f) x v w‖ +
        ‖fderiv ℝ φ x v‖ * ‖fderiv ℝ f x w‖ +
        ‖fderiv ℝ φ x w‖ * ‖fderiv ℝ f x v‖ +
        ‖fderiv ℝ (fderiv ℝ φ) x v w‖ * ‖f x‖ ≤ _
      gcongr
      · exact le_opNorm₂ _ _ _
      · exact le_opNorm _ _
      · exact le_opNorm _ _
      · exact le_opNorm _ _
      · exact le_opNorm _ _
      · exact le_opNorm₂ _ _ _
    _ = _ := by ring

/-- A finite sum has Hessian norm at most the sum of the individual Hessian norms. -/
theorem norm_fderiv_fderiv_sum_le {ι : Type*} (s : Finset ι) (f : ι → E → F)
    (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fun y => ∑ i ∈ s, f i y)) x‖ ≤
      ∑ i ∈ s, ‖fderiv ℝ (fderiv ℝ (f i)) x‖ := by
  have hfun : fderiv ℝ (fun y => ∑ i ∈ s, f i y) =
      fun y => ∑ i ∈ s, fderiv ℝ (f i) y := by
    funext y
    exact fderiv_fun_sum fun i hi => (hf i hi).differentiable (by norm_num) y
  rw [hfun, fderiv_fun_sum (fun i hi =>
    ((hf i hi).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)]
  exact norm_sum_le s (fun i => fderiv ℝ (fderiv ℝ (f i)) x)

/-- Aggregate first and second derivative budgets for a common scalar weight.
The number of indices does not appear: only the actual sums of values and jets. -/
theorem sum_norm_fderiv_smul_bounds {ι : Type*} (s : Finset ι)
    {φ : E → ℝ} (f : ι → E → F) {x : E} (hφ : ContDiffAt ℝ 2 φ x)
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    (∑ i ∈ s, ‖fderiv ℝ (fun y => φ y • f i y) x‖) ≤
      |φ x| * (∑ i ∈ s, ‖fderiv ℝ (f i) x‖) +
        ‖fderiv ℝ φ x‖ * (∑ i ∈ s, ‖f i x‖) ∧
    (∑ i ∈ s, ‖fderiv ℝ (fderiv ℝ (fun y => φ y • f i y)) x‖) ≤
      |φ x| * (∑ i ∈ s, ‖fderiv ℝ (fderiv ℝ (f i)) x‖) +
        2 * ‖fderiv ℝ φ x‖ * (∑ i ∈ s, ‖fderiv ℝ (f i) x‖) +
        ‖fderiv ℝ (fderiv ℝ φ) x‖ * (∑ i ∈ s, ‖f i x‖) := by
  constructor
  · have h := Finset.sum_le_sum fun i hi => norm_fderiv_smul_le
      (hφ.differentiableAt (by norm_num)) ((hf i hi).differentiableAt (by norm_num))
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using h
  · have h := Finset.sum_le_sum fun i hi => hφ.norm_fderiv_fderiv_smul_le (hf i hi)
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using h
