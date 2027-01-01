/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPastPoleCoverWindow

/-! # Localizing ambient slice balls in a terminal pole window -/
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure Bamler Bamler.MetricFlow
open scoped ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u

/-- Choose the terminal-window offset once at the center and the observed
slice. All ambient metric balls on that slice then lie in the corresponding
windows. The comparison costs use the same earlier time as the slice. -/
theorem closedPastPoleCoverWindow_contains_slice_balls
    {h : ℝ} (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h)
    {H : ℝ≥0} (hH : Q.flow.IsHConcentrated H)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h)
    (w : (closedLimitStrictPast Q full).Slice s) :
    ∃ A : ℝ≥0, ∀ R : ℝ≥0, ∀ y : (closedLimitStrictPast Q full).Slice s,
      edist w y ≤ R → (⟨s,y⟩ : (closedLimitStrictPast Q full).SpaceTime) ∈
        closedPastPoleCoverWindow Q full p s (A + R) := by
  let τ : Q.times := ⟨s, full.ge (mem_Iic.mpr s.2.le)⟩
  let τp : Q.times := ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩
  let μ := Q.flow.kernelProbability τ τp s.2.le p
  let δ (x : Q.flow.Slice τ) := (Measure.dirac x).toProbabilityMeasure
  have finite : wassersteinOnePrimal μ (δ w) < ⊤ := by
    rw [wassersteinOnePrimal_comm]
    change wassersteinOnePrimal (Measure.dirac w).toProbabilityMeasure μ < ⊤
    exact (wassersteinOnePrimal_dirac (X := Q.flow.Slice τ) w μ).trans_lt
      (hH.hasFiniteKernelFirstMoments τ τp s.2.le w p).lt_top
  obtain ⟨A, hA, _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp finite
  refine ⟨A + 1, fun R y hy => ⟨le_rfl, ?_⟩⟩
  have sameTime : (closedLimitStrictPast Q full).kernelProbability s s le_rfl y = δ y := by
    apply Subtype.ext
    change (closedLimitStrictPast Q full).kernel s s le_rfl y = Measure.dirac y
    rw [(closedLimitStrictPast Q full).kernel_refl, ProbabilityTheory.Kernel.id_apply]
  change wassersteinOnePrimal μ ((closedLimitStrictPast Q full).kernelProbability s s le_rfl y) < _
  rw [sameTime]
  have dy : wassersteinOnePrimal (δ w) (δ y) ≤ (R : ℝ≥0∞) := by
    exact (wassersteinOnePrimal_dirac_dirac_of_borel (Z := Q.flow.Slice τ) w y).le.trans hy
  apply ((wassersteinOnePrimal_triangle μ (δ w) (δ y)).trans (add_le_add hA.le dy)).trans_lt
  rw [← ENNReal.coe_add]
  exact ENNReal.coe_lt_coe.mpr (by linarith : A + R < A + 1 + R)

end RicciFlow.VolumeDichotomy
