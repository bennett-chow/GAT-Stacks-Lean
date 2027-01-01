/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.LeviTests
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Integral.Prod

/-! # Integration by parts in the two real directions of a complex line

This works on an ordinary real coordinate space. The measure must be
translation invariant. Only the test function needs compact support.
-/

open MeasureTheory Function Set
open scoped ContDiff

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem smooth_dir {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem along {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (p v : E) :
    deriv (fun t : ℝ => f (p + t • v)) = fun t => fderiv ℝ f (p + t • v) v := by
  funext t
  have line : HasDerivAt (fun t : ℝ => p + t • v) v t := by
    simpa only [zero_add, one_smul] using!
      (hasDerivAt_const t p).add ((hasDerivAt_id' t).smul_const v)
  exact (((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t line).deriv

private theorem along2 {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (p v : E) :
    deriv (deriv (fun t : ℝ => f (p + t • v))) 0 =
      fderiv ℝ (fun y => fderiv ℝ f y v) p v := by
  rw [along hf, along (smooth_dir hf v)]
  simp

/-- The line test agrees with the constant-coefficient expression in the chart. -/
theorem leviTest_eq_fderiv (J : E → E) {f : E × ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (v : E) (a c : ℝ) (p : E × ℝ × ℝ) :
    leviTest J f v a c p.1 p.2.1 p.2.2 =
      (fderiv ℝ (fun y => fderiv ℝ f y (v, a, c)) p (v, a, c) +
        fderiv ℝ (fun y => fderiv ℝ f y (J v, -c, a)) p (J v, -c, a)) / 4 := by
  rw [← along2 hf, ← along2 hf]
  rfl

/-- Neither differentiation enlarges the support of a smooth test. -/
theorem leviTest_regular (J : E → E) {f : E × ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (v : E) (a c : ℝ) :
    Continuous (fun p : E × ℝ × ℝ => leviTest J f v a c p.1 p.2.1 p.2.2) ∧
    tsupport (fun p : E × ℝ × ℝ => leviTest J f v a c p.1 p.2.1 p.2.2) ⊆ tsupport f := by
  simp_rw [leviTest_eq_fderiv J hf]
  refine ⟨(((smooth_dir (smooth_dir hf _) _).continuous.add
    (smooth_dir (smooth_dir hf _) _).continuous).div_const _),
    closure_minimal ?_ (isClosed_tsupport _)⟩
  intro p hp
  by_contra hn
  have z (w : E × ℝ × ℝ) : fderiv ℝ (fun y => fderiv ℝ f y w) p w = 0 := by
    by_contra hz
    exact hn (tsupport_fderiv_apply_subset ℝ w (tsupport_fderiv_apply_subset ℝ w
      (subset_tsupport (fun y => fderiv ℝ (fun z => fderiv ℝ f z w) y w) hz)))
  exact hp (by simp [z])

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

private theorem twice {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (v : E) :
    (∫ x, f x * fderiv ℝ (fun y => fderiv ℝ g y v) x v ∂μ) =
      ∫ x, g x * fderiv ℝ (fun y => fderiv ℝ f y v) x v ∂μ := by
  have ibp {u w : E → ℝ} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
      (cw : HasCompactSupport w) :
      (∫ x, u x * fderiv ℝ w x v ∂μ) = - ∫ x, fderiv ℝ u x v * w x ∂μ :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((smooth_dir hu v).continuous.mul hw.continuous).integrable_of_hasCompactSupport cw.mul_left)
      ((hu.continuous.mul (smooth_dir hw v).continuous).integrable_of_hasCompactSupport
        (cw.fderiv_apply ℝ v).mul_left)
      ((hu.continuous.mul hw.continuous).integrable_of_hasCompactSupport cw.mul_left)
      (fun x _ => hu.differentiable (by simp) x) (fun x _ => hw.differentiable (by simp) x)
  rw [ibp hf (smooth_dir hg v) (hc.fderiv_apply ℝ v), ibp (smooth_dir hf v) hg hc, neg_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

/-- Move both derivatives of the Levi test onto a smooth potential.
The two integrations by parts have the same sign in both real directions. -/
theorem integral_mul_leviTest (J : E → E) {f g : E × ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (v : E) (a c : ℝ) (ν : Measure (E × ℝ × ℝ)) [ν.IsAddHaarMeasure] :
    (∫ p, f p * leviTest J g v a c p.1 p.2.1 p.2.2 ∂ν) =
      ∫ p, g p * leviTest J f v a c p.1 p.2.1 p.2.2 ∂ν := by
  have left (w : E × ℝ × ℝ) :
      Integrable (fun p => f p * fderiv ℝ (fun y => fderiv ℝ g y w) p w) ν := (hf.continuous.mul
    (smooth_dir (smooth_dir hg w) w).continuous).integrable_of_hasCompactSupport
      (μ := ν) ((hc.fderiv_apply ℝ w).fderiv_apply ℝ w).mul_left
  have right (w : E × ℝ × ℝ) :
      Integrable (fun p => g p * fderiv ℝ (fun y => fderiv ℝ f y w) p w) ν := (hg.continuous.mul
    (smooth_dir (smooth_dir hf w) w).continuous).integrable_of_hasCompactSupport
      (μ := ν) hc.mul_right
  simp_rw [leviTest_eq_fderiv J hg, leviTest_eq_fderiv J hf, ← mul_div_assoc, mul_add]
  rw [integral_div, integral_div, integral_add (left _) (left _), integral_add (right _) (right _),
    twice hf hg hc, twice hf hg hc]

end Real
