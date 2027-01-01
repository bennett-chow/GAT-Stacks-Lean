/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.TimeH1Evaluation
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Compactness.Basic

/-! Operator-norm continuity of time-H¹ point evaluation. The estimate
is uniform over the unit ball of curves, not just continuity for each curve. -/

noncomputable section
open Set Filter DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Topology

namespace RicciFlow.Analysis.Parabolic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {T a b : ℝ}

/-- The evaluation operators have a uniform square-root modulus in time. -/
theorem timeH1Evaluation_norm_sub_le (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    ‖timeH1Evaluation (X := X) hb - timeH1Evaluation ha‖ ≤ Real.sqrt |b - a| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro u
  change ‖u.toFun b - u.toFun a‖ ≤ Real.sqrt |b - a| * ‖u‖
  exact (u.toFun_sub_le ha hb).trans
    (mul_le_mul_of_nonneg_left u.norm_deriv_le (Real.sqrt_nonneg _))

/-- Time evaluation varies continuously in operator norm on the entire
closed interval, including both endpoints. -/
theorem timeH1Evaluation_continuous (T : ℝ) :
    Continuous (fun r : Icc (0 : ℝ) T => timeH1Evaluation (X := X) r.property) := by
  rw [continuous_iff_continuousAt]
  intro a
  change Tendsto _ (𝓝 a) (𝓝 (timeH1Evaluation (X := X) a.property))
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm (fun b => timeH1Evaluation_norm_sub_le a.property b.property)
  have h : ContinuousAt (fun b : Icc (0 : ℝ) T => Real.sqrt |(b : ℝ) - (a : ℝ)|) a :=
    (continuous_subtype_val.continuousAt.sub continuousAt_const).abs.sqrt
  simpa only [sub_self, abs_zero, Real.sqrt_zero] using h.tendsto

end RicciFlow.Analysis.Parabolic
