/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Integrability of operator-valued functions with finite-dimensional
domain can be checked on their actual vector evaluations. -/

noncomputable section
open MeasureTheory

namespace RicciFlow.Analysis

variable {Ω V W : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A finite-dimensional-domain operator field is Bochner integrable
exactly when each vector evaluation is integrable. No uniform evaluation
bound is an additional assumption. -/
theorem integrable_operator_iff_eval (A : Ω → V →L[ℝ] W) :
    Integrable A μ ↔ ∀ v, Integrable (fun z => A z v) μ := by
  constructor
  · intro h v
    exact h.apply_continuousLinearMap v
  · intro h
    let b := Module.finBasis ℝ V
    have he (z : Ω) : A z = ∑ i,
        (b.coord i).toContinuousLinearMap.smulRight (A z (b i)) := by
      ext v
      simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply,
        LinearMap.coe_toContinuousLinearMap']
      exact (congrArg (A z) (b.sum_repr v)).symm.trans (by
        rw [map_sum]
        simp only [map_smul]
        rfl)
    have hf := funext he
    rw [hf]
    apply integrable_finsetSum
    intro i _
    exact (ContinuousLinearMap.smulRightL ℝ V W (b.coord i).toContinuousLinearMap).integrable_comp
      (h (b i))

end RicciFlow.Analysis
