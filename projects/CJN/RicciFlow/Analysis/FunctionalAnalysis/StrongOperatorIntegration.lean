/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.FunctionalAnalysis.StrongOperatorConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrating uniformly bounded strong operator limits

Strong convergence at each time, a common operator bound on a compact interval,
and continuity of each orbit allow passage through the vector integral, also
when the input vector varies along a convergent sequence.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ContinuousLinearMap
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniformly bounded strongly convergent operator families pass through interval integrals
along convergent input vectors. -/
theorem tendsto_intervalIntegral_apply_of_uniform_bound
    (A : ℕ → ℝ → E →L[ℝ] F) (T : ℝ → E →L[ℝ] F)
    (a b C : ℝ) (hbound : ∀ n s, s ∈ uIcc a b → ‖A n s‖ ≤ C)
    (hcont : ∀ n x, ContinuousOn (fun s => A n s x) (uIcc a b))
    (hA : ∀ s ∈ uIcc a b, ∀ x, Tendsto (fun n => A n s x) atTop (𝓝 (T s x)))
    {v : ℕ → E} {x : E} (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun n => ∫ s in a..b, A n s (v n)) atTop
      (𝓝 (∫ s in a..b, T s x)) := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto v hv)
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => |C| * B)
  · exact Eventually.of_forall (fun n =>
      ((hcont n (v n)).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
  · apply Eventually.of_forall
    intro n
    apply Eventually.of_forall
    intro s hs
    calc
      ‖A n s (v n)‖ ≤ |C| * ‖v n‖ := (A n s).le_of_opNorm_le
        ((hbound n s (uIoc_subset_uIcc hs)).trans (le_abs_self C)) _
      _ ≤ |C| * B := mul_le_mul_of_nonneg_left (hB (v n) (mem_range_self n)) (abs_nonneg C)
  · exact intervalIntegrable_const
  · apply Eventually.of_forall
    intro s hs
    exact tendsto_apply_of_uniform_bound (fun n => A n s) (T s) C
      (fun n => hbound n s (uIoc_subset_uIcc hs)) (hA s (uIoc_subset_uIcc hs)) hv
end ContinuousLinearMap
