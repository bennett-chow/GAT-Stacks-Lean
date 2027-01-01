/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.LeviMean
import Mathlib.MeasureTheory.Integral.Prod

/-! # Averaging ordinary mean inequalities on a compact carrier -/

open MeasureTheory Set Function

namespace Real.LeviMean

variable {Y E : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
  [T2Space Y] [OpensMeasurableSpace Y] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {ν : Measure E} [IsLocallyFiniteMeasure ν] {w : E → ℝ}

/-- A test of the integral is the integral of the tests. Restrict
to the compact support in the parameter and the compact carrier in
space before invoking Fubini. -/
theorem average (d : LeviMean Y) (cw : Continuous w) (kw : HasCompactSupport w)
    (hw : ∀ t, 0 ≤ w t) {f : Y → E → ℝ}
    (cf : ContinuousOn (uncurry f) (d.carrier ×ˢ tsupport w))
    (mean : ∀ t, w t ≠ 0 → f d.center t ≤ ∫ y, f y t ∂d.μ) :
    (∫ t, w t * f d.center t ∂ν) ≤ ∫ y, ∫ t, w t * f y t ∂ν ∂d.μ := by
  let _ := d.prob
  let g : Y → E → ℝ := fun y t => w t * f y t
  have cg : ContinuousOn (uncurry g) (d.carrier ×ˢ tsupport w) :=
    (cw.comp continuous_snd).continuousOn.mul cf
  have hc : ContinuousOn (g d.center) (tsupport w) :=
    cg.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ht => ⟨d.mem, ht⟩
  have int : Integrable (uncurry g) (d.μ.prod (ν.restrict (tsupport w))) := by
    have h := cg.integrableOn_compact (μ := d.μ.prod ν) (d.compact.prod kw)
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem d.supported] at h
    exact h
  have cut (y : Y) : (∫ t, g y t ∂ν) = ∫ t in tsupport w, g y t ∂ν := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    exact fun t ht => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport ht) _
  change (∫ t, g d.center t ∂ν) ≤ ∫ y, ∫ t, g y t ∂ν ∂d.μ
  simp_rw [cut, integral_integral_swap int]
  refine integral_mono (hc.integrableOn_compact kw) int.integral_prod_right (fun t => ?_)
  change w t * f d.center t ≤ ∫ y, w t * f y t ∂d.μ
  rw [integral_const_mul]
  by_cases ht : w t = 0
  · simp [ht]
  exact mul_le_mul_of_nonneg_left (mean t ht) (hw t)

/-- An ordinary mean inequality for each small spatial translate
survives averaging with a nonnegative kernel. -/
theorem translated_average (d : LeviMean Y) (cw : Continuous w) (kw : HasCompactSupport w)
    (hw : ∀ t, 0 ≤ w t) {z : Y → E} {F : E → ℝ}
    (cz : ContinuousOn z d.carrier) (cf : Continuous F)
    (mean : ∀ t, w t ≠ 0 → F (z d.center - t) ≤ ∫ y, F (z y - t) ∂d.μ) :
    (∫ t, w t * F (z d.center - t) ∂ν) ≤
      ∫ y, ∫ t, w t * F (z y - t) ∂ν ∂d.μ := by
  refine d.average cw kw hw (f := fun y t => F (z y - t)) ?_ mean
  exact cf.comp_continuousOn
    ((cz.comp continuous_fst.continuousOn fun _ h => h.1).sub continuous_snd.continuousOn)

end Real.LeviMean
