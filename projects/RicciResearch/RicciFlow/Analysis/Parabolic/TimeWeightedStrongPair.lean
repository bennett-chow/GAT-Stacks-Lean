/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Multiplication by time turns a classical homogeneous evolution into a
zero-initial strong evolution whose forcing is the original curve. -/

noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace RicciFlow.Analysis.Parabolic

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Construct the time-weighted strong pair and its external forcing from
compatible classical curves. The forcing has the L² bound supplied by the
original curve's uniform norm bound. All returned representatives are tied
to the original curves, including the pointwise time evolution. -/
theorem exists_time_weighted_strong_pair
    {T C : ℝ} (hT : 0 < T) (J : Y →L[ℝ] X) (L : ℝ → Y →L[ℝ] X)
    (f : ℝ → X) (z : ℝ → Y) (hf : ContDiffOn ℝ 1 f (Icc 0 T))
    (hz : ContinuousOn z (Icc 0 T))
    (hlink : ∀ r ∈ Icc 0 T, J (z r) = f r)
    (hd : ∀ r ∈ Ioo 0 T, HasDerivAt f (L r (z r)) r)
    (hbound : ∀ r ∈ Icc 0 T, ‖f r‖ ≤ C) :
    ∃ (u : timeH1 X T) (U : timeL2 Y T) (F : timeL2 X T),
      u.initial = 0 ∧ (∀ r ∈ Icc 0 T, u.toFun r = r • f r) ∧
      (U =ᵐ[timeMeasure T] fun r => r • z r) ∧
      (F =ᵐ[timeMeasure T] f) ∧
      J.compLpL 2 (timeMeasure T) U = timeH1.toTimeL2 X T u ∧
      (u.deriv =ᵐ[timeMeasure T] fun r => L r (U r) + F r) ∧
      ‖F‖ ≤ Real.sqrt T * C := by
  let fw := fun r => r • f r
  have hfw : ContDiffOn ℝ 1 fw (Icc 0 T) := contDiffOn_id.smul hf
  have hzw : ContinuousOn (fun r => r • z r) (Icc 0 T) := continuousOn_id.smul hz
  let u := timeH1.ofContDiffOn hT.le fw hfw
  let U := ofContinuousOn hzw
  let F := ofContinuousOn hf.continuousOn
  have hu : EqOn u.toFun fw (Icc 0 T) := timeH1.toFun_ofContDiffOn hT.le fw hfw
  have hU : U =ᵐ[timeMeasure T] fun r => r • z r := coeFn_ofContinuousOn hzw
  have hF : F =ᵐ[timeMeasure T] f := coeFn_ofContinuousOn hf.continuousOn
  refine ⟨u, U, F, ?_, hu, hU, hF, ?_, ?_, norm_ofContinuousOn_le_of_bound _ hbound⟩
  · change (0 : ℝ) • f 0 = 0
    exact zero_smul ℝ _
  · apply Lp.ext
    filter_upwards [J.coeFn_compLpL (p := 2) (μ := timeMeasure T) U,
      coeFn_ofContinuousOn u.continuousOn_toFun, hU,
      ae_restrict_mem (μ := volume) measurableSet_Icc] with r hJ hv hUr hr
    change (J.compLpL 2 (timeMeasure T) U) r = u.toFunL2 r
    change u.toFunL2 r = u.toFun r at hv
    rw [hJ, hv, hUr, map_smul, hlink r hr, hu hr]
  · have hmem : ∀ᵐ r ∂timeMeasure T, r ∈ Ioo 0 T := by
      rw [timeMeasure, ← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [timeH1.deriv_ofContDiffOn hT.le fw hfw, hU, hF, hmem]
      with r hur hUr hFr hr
    change (timeH1.ofContDiffOn hT.le fw hfw).deriv r = _ at hur
    rw [hur, hUr, hFr, map_smul]
    have hder := (hasDerivAt_id r).smul (hd r hr)
    change HasDerivAt fw (r • L r (z r) + 1 • f r) r at hder
    rw [hder.deriv, one_smul]

end RicciFlow.Analysis.Parabolic
