/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Integral limits for continuous functions of compact-range data

Convergence in measure suffices for the integral of a continuous scalar
function on a fixed compact range. The proof extracts an almost-everywhere
convergent further subsequence from each subsequence and applies dominated
convergence with the compact-range bound.
-/

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace MeasureTheory
/-- Compact-range continuous composition preserves integral convergence in measure. -/
theorem tendsto_integral_comp_of_tendstoInMeasure_compact
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : ℕ → α → ℝ} {g : α → ℝ} {φ : ℝ → ℝ} {S : Set ℝ}
    (hS : IsCompact S) (hφ : ContinuousOn φ S)
    (hf : ∀ n, AEStronglyMeasurable (fun x => φ (f n x)) μ)
    (hfS : ∀ n, ∀ᵐ x ∂μ, f n x ∈ S) (hgS : ∀ᵐ x ∂μ, g x ∈ S)
    (hlim : TendstoInMeasure μ f atTop g) :
    Tendsto (fun n => ∫ x, φ (f n x) ∂μ) atTop (𝓝 (∫ x, φ (g x) ∂μ)) := by
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hφ
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, _, hms⟩ := (hlim.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => hf (ns (ms n))) (integrable_const B) ?_ ?_⟩
  · intro n
    filter_upwards [hfS (ns (ms n))] with x hx
    exact hB _ hx
  · filter_upwards [hms, hgS, ae_all_iff.mpr hfS] with x hx hgx hfx
    exact (hφ (g x) hgx).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hx, Eventually.of_forall (fun n => hfx (ns (ms n)))⟩)
end MeasureTheory

