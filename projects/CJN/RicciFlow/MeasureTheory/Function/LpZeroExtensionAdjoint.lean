/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.Integration.Lp.ZeroExtension
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The adjoint of L² zero extension

The Hilbert adjoint of zero extension from a restricted measure is restriction
of representatives, almost everywhere for that restricted measure.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace MeasureTheory.Lp
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}

/-- The adjoint of L² zero extension is actual restriction of representatives. -/
theorem coeFn_zeroExtend_adjoint (hs : MeasurableSet s) (f : Lp ℝ 2 μ) :
    (((zeroExtendₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) hs).toContinuousLinearMap.adjoint f) : α → ℝ)
      =ᵐ[μ.restrict s] f := by
  let hmem : MemLp (f : α → ℝ) 2 (μ.restrict s) :=
    (Lp.memLp f).mono_measure Measure.restrict_le_self
  let r := hmem.toLp (f : α → ℝ)
  have hr : (r : α → ℝ) =ᵐ[μ.restrict s] f := MemLp.coeFn_toLp hmem
  have heq : (zeroExtendₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) hs).toContinuousLinearMap.adjoint f = r := by
    apply ext_inner_right ℝ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def, L2.inner_def]
    change (∫ x, inner ℝ (f x) (zeroExtend hs u x) ∂μ) =
      ∫ x, inner ℝ (r x) (u x) ∂μ.restrict s
    calc
      _ = ∫ x, s.indicator (fun x => inner ℝ (f x) (u x)) x ∂μ := by
        apply integral_congr_ae
        filter_upwards [coeFn_zeroExtend hs u] with x hx
        rw [hx]
        by_cases hx : x ∈ s
        · simp only [Set.indicator_of_mem hx]
        · simp only [Set.indicator_of_notMem hx, inner_zero_right]
      _ = ∫ x, inner ℝ (f x) (u x) ∂μ.restrict s := integral_indicator hs
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hr] with x hx
        rw [hx]
  simpa only [heq] using hr
end MeasureTheory.Lp
