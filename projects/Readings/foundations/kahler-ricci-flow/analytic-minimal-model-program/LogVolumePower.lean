/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.DualDensity
import Mathlib.MeasureTheory.Integral.Prod

/-! # The density hypotheses for a lower metric estimate

The logarithm is integrated in the ambient volume. The measure with
density may also be multiplied by a continuous positive factor on
the compact space, including a factor depending on both variables.
-/

open Filter Set

namespace MeasureTheory

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {μ ν : Measure X} {F : X → ℝ} {p : ℝ}

/-- Both integrals use the reference measure μ. -/
def HasLogVolumePower (ν μ : Measure X) (F : X → ℝ) (p : ℝ) : Prop :=
  Measurable F ∧ Integrable F μ ∧ 1 < p ∧
    Integrable (fun x => Real.exp (F x) ^ p) μ ∧
    ν = μ.withDensity (fun x => ENNReal.ofReal (Real.exp (F x)))

/-- Forgetting the logarithm gives the density input used in continuity. -/
theorem HasLogVolumePower.higher (data : HasLogVolumePower ν μ F p) : HasHigherDensity ν μ :=
  ⟨fun x => Real.exp (F x), p, data.1.exp, fun _ => (Real.exp_pos _).le,
    data.2.2.1, data.2.2.2.1, data.2.2.2.2⟩

/-- The two powers give a genuine real logarithm almost everywhere. -/
theorem HasHigherDensity.exists_log_volume [SigmaFinite μ]
    (forward : HasHigherDensity ν μ) (reverse : HasHigherDensity μ ν) :
    ∃ F p, HasLogVolumePower ν μ F p := by
  obtain ⟨r, p, mr, pos, hp, ip, log, eq⟩ := forward.log_moments reverse
  refine ⟨fun x => Real.log (r x), p, mr.log, ?_, hp, ?_, ?_⟩
  · apply (integrable_norm_iff mr.log.aestronglyMeasurable).mp
    simpa only [pow_one, Real.norm_eq_abs] using log 1
  · apply ip.congr
    filter_upwards [pos] with x hx
    rw [Real.exp_log hx]
  · rw [eq]
    apply withDensity_congr_ae
    filter_upwards [pos] with x hx
    rw [Real.exp_log hx]

/-- The same logarithm and the same exponent work after adjoining
a factor of finite mass to both measures. -/
theorem HasLogVolumePower.prod (data : HasLogVolumePower ν μ F p)
    (η : Measure Z) [IsFiniteMeasure η] :
    HasLogVolumePower (ν.prod η) (μ.prod η) (fun z => F z.1) p := by
  obtain ⟨mf, int, hp, hi, eq⟩ := data
  refine ⟨mf.comp measurable_fst, int.comp_fst η, hp, hi.comp_fst η, ?_⟩
  rw [eq, prod_withDensity_left mf.exp.ennreal_ofReal]

/-- Change the log volume by a continuous function on a compact space.
The multiplicative factor need not be a product of two functions. -/
theorem HasLogVolumePower.add_continuous [TopologicalSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] [IsFiniteMeasure μ] (data : HasLogVolumePower ν μ F p)
    {w : X → ℝ} (hw : Continuous w) :
    HasLogVolumePower (ν.withDensity (fun x => ENNReal.ofReal (Real.exp (w x))))
      μ (fun x => F x + w x) p := by
  obtain ⟨mf, int, hp, hi, eq⟩ := data
  obtain ⟨B, bound⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  have iw : Integrable w μ :=
    (integrable_const B).mono' hw.aestronglyMeasurable
      (Eventually.of_forall fun x => bound x (mem_univ x))
  refine ⟨mf.add hw.measurable, int.add iw, hp, ?_, ?_⟩
  · have cont : Continuous (fun x => Real.exp (w x * p)) :=
      Real.continuous_exp.comp (hw.mul continuous_const)
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn cont.continuousOn
    have aux := hi.mul_bdd cont.aestronglyMeasurable
      (Eventually.of_forall fun x => hC x (mem_univ x))
    apply aux.congr
    filter_upwards with x
    rw [Real.exp_add, Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le,
      Real.rpow_def_of_pos (Real.exp_pos (w x)), Real.log_exp]
  · rw [eq, ← withDensity_mul _ mf.exp.ennreal_ofReal hw.measurable.exp.ennreal_ofReal]
    congr 1
    funext x
    rw [Pi.mul_apply, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

end MeasureTheory
