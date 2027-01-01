/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-!
# Weighted integral limits for bounded convergence in measure

A uniform scalar bound and an integrable multiplier suffice. Neither finiteness
of the reference measure nor pointwise convergence of the whole sequence is needed.
-/
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace MeasureTheory
/-- Bounded scalar convergence in measure preserves integrals against an integrable multiplier. -/
theorem tendsto_integral_mul_of_tendstoInMeasure_bounded
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {g w : α → ℝ} {C : ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, |f n x| ≤ C)
    (hlim : TendstoInMeasure μ f atTop g) (hw : Integrable w μ) :
    Tendsto (fun n => ∫ x, f n x * w x ∂μ) atTop (𝓝 (∫ x, g x * w x ∂μ)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms,_,hms⟩ := (hlim.comp hns).exists_seq_tendsto_ae
  refine ⟨ms,tendsto_integral_of_dominated_convergence (fun x => C * ‖w x‖)
    (fun n => (hf (ns (ms n))).mul hw.aestronglyMeasurable) (hw.norm.const_mul C) ?_ ?_⟩
  · intro n
    filter_upwards [hbound (ns (ms n))] with x hx
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  · filter_upwards [hms] with x hx
    exact hx.mul_const (w x)
end MeasureTheory
