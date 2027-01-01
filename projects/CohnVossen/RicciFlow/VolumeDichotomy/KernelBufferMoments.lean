/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.KernelBuffer
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-! # Second moments in the closed-diagonal kernel buffer

The finite-measure L¹--L² estimate gives quantitative control of the first
moment outside a high-mass compact buffer. Minimal mass-one domination also
identifies any candidate local kernel limit with total mass at most one.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- Finite-measure Cauchy--Schwarz in terms of the actual second moment.
The mass factor is retained, so the estimate is useful on a small tail. -/
theorem finite_measure_integral_abs_le_sqrt
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (u : X → ℝ) (hu : Integrable u μ) (hu2 : Integrable (fun x => (u x) ^ 2) μ) :
    (∫ x, |u x| ∂μ) ≤ Real.sqrt ((∫ x, (u x) ^ 2 ∂μ) * μ.real univ) := by
  let A := ∫ x, |u x| ∂μ
  let M := μ.real univ
  by_cases hM : M = 0
  · have hz : μ = 0 := Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff).mp hM)
    simp [hz]
  have hMpos : 0 < M := lt_of_le_of_ne (measureReal_nonneg) (Ne.symm hM)
  have hint := integral_mono (hu.abs.const_mul (2 * M * A))
    ((hu2.const_mul (M ^ 2)).add (integrable_const (A ^ 2)))
    (fun x => show 2 * M * A * |u x| ≤ M ^ 2 * (u x) ^ 2 + A ^ 2 by
      nlinarith [sq_nonneg (M * |u x| - A), sq_abs (u x)])
  rw [integral_const_mul] at hint
  change 2 * M * A * A ≤ ∫ x, M ^ 2 * (u x) ^ 2 + A ^ 2 ∂μ at hint
  rw [integral_add (hu2.const_mul (M ^ 2)) (integrable_const (A ^ 2)),
    integral_const_mul] at hint
  simp only [integral_const, smul_eq_mul] at hint
  change 2 * M * A * A ≤ M ^ 2 * (∫ x, (u x) ^ 2 ∂μ) + M * A ^ 2 at hint
  have hs : A ^ 2 ≤ (∫ x, (u x) ^ 2 ∂μ) * M := by
    by_contra h
    have hp := mul_pos hMpos (sub_pos.mpr (lt_of_not_ge h))
    nlinarith
  have hp : 0 ≤ (∫ x, (u x) ^ 2 ∂μ) * M :=
    mul_nonneg (integral_nonneg (fun x => sq_nonneg _)) hMpos.le
  change A ≤ Real.sqrt ((∫ x, (u x) ^ 2 ∂μ) * M)
  nlinarith [Real.sq_sqrt hp, Real.sqrt_nonneg ((∫ x, (u x) ^ 2 ∂μ) * M)]

/-- A uniform second moment and small complement mass quantitatively control
the first moment outside the compact buffer. -/
theorem kernel_tail_first_moment_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (u : X → ℝ) (hu : Integrable u μ) (hu2 : Integrable (fun x => (u x) ^ 2) μ)
    (K : Set X) {C δ : ℝ} (hC : (∫ x, (u x) ^ 2 ∂μ) ≤ C)
    (hδ : μ.real Kᶜ ≤ δ) :
    (∫ x in Kᶜ, |u x| ∂μ) ≤ Real.sqrt (C * δ) := by
  have hsmall := finite_measure_integral_abs_le_sqrt (μ.restrict Kᶜ) u
    hu.integrableOn hu2.integrableOn
  have hlocal : (∫ x in Kᶜ, (u x) ^ 2 ∂μ) ≤ C :=
    (setIntegral_le_integral hu2 (Eventually.of_forall (fun x => sq_nonneg _))).trans hC
  have hCpos : 0 ≤ C := (integral_nonneg (fun x => sq_nonneg _)).trans hC
  have hmul : (∫ x in Kᶜ, (u x) ^ 2 ∂μ) * (μ.restrict Kᶜ).real univ ≤ C * δ := by
    simp only [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact mul_le_mul hlocal hδ (ENNReal.toReal_nonneg) hCpos
  exact hsmall.trans (Real.sqrt_le_sqrt hmul)

/-- Dirichlet domination by a minimal mass-one kernel identifies any local
candidate whose total mass is at most one. This is the exact mass argument,
separate from the PDE work proving the domination and Fatou bound. -/
theorem probability_eq_of_domination_and_mass_le_one
    {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsProbabilityMeasure μ]
    (hdom : μ ≤ ν) (hmass : ν univ ≤ 1) : μ = ν := by
  apply Measure.eq_of_le_of_measure_univ_eq hdom
  rw [measure_univ]
  exact le_antisymm (by simpa only [measure_univ] using hdom univ) hmass
end RicciFlow.VolumeDichotomy
