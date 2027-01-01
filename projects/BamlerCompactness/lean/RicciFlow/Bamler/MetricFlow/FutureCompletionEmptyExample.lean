/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FutureCompletion
import RicciFlow.Bamler.MetricFlow.EmptyFlow
import RicciFlow.Bamler.MetricFlow.EmptyFutureExample
import Mathlib.Tactic.Linarith
/-! # Failure of future-completion uniqueness for an empty future
The all-empty flow on positive times has both an all-empty completion and a
completion with one point at zero. Both satisfy the completion definition with
our recorded intersection convention for support, but they are not isometric.
When no later probability flow exists, the source support characterization is
underdetermined. Thus the uniqueness and isometry-extension assertions need a
nonempty-future qualification or a further support convention in this case.
-/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace Bamler.MetricFlow
/-- The all-empty flow extends to the all-empty flow on all right-limit times. -/
def emptyMetricFlowCompletion (I : Set ℝ) : FutureCompletion (emptyMetricFlow I) where
  flow := emptyMetricFlow (rightLimitClosure I)
  embedding := { slice := fun _ => IsometryEquiv.refl _
                 map_kernel := fun _ _ _ x => x.2.elim }
  futureContinuous t _ := (emptyMetricFlow_timeContinuous _ t).future _ t
  concentrationConstant := 0
  concentrated := emptyMetricFlow_concentrated _ _
  fullSupport t _ := emptyMetricFlow_support _ t

/-- A second completion of the all-empty positive-time flow, with one new point at zero. -/
def extinctCompletion : FutureCompletion (emptyMetricFlow (Ioi (0 : ℝ))) where
  flow := extinctFlow.restrict (by rw [rightLimitClosure_Ioi])
  embedding := {
    slice := fun t => IsometryEquiv.mk' (fun x => x.2.elim)
      (fun y => False.elim (by
        have ht : (0 : ℝ) < t := t.property
        have hy := y.property
        change (t : ℝ) = 0 at hy
        linarith))
      (fun y => False.elim (by
        have ht : (0 : ℝ) < t := t.property
        have hy := y.property
        change (t : ℝ) = 0 at hy
        linarith))
      (fun x => x.2.elim)
    map_kernel := fun _ _ _ x => x.2.elim }
  futureContinuous t _ := by
    apply IsTimeContinuousAt.future
    exact isTimeContinuous_of_subsingleton _ (fun _ =>
      (inferInstance : Subsingleton (extinctSlice _))) t
  concentrationConstant := 0
  concentrated := extinctFlow_concentrated.restrict extinctFlow _
  fullSupport t ht := by
    have ht0 : (t : ℝ) = 0 := by
      have hnonneg : (0 : ℝ) ≤ t := by
        simpa only [rightLimitClosure_Ioi, mem_Ici] using t.property
      exact le_antisymm (le_of_not_gt ht) hnonneg
    ext x
    simp only [sliceSupport, mem_iInter, mem_univ, iff_true]
    intro s hs y
    have hpos : (t : ℝ) < s := hs
    have hzero : (s : ℝ) = 0 := y.property
    linarith

/-- Two actual future completions of the same flow need not be isometric
when all original future slices are empty. -/
theorem futureCompletion_not_unique_of_empty_future :
    ¬ Nonempty (FlowIsometry
      (emptyMetricFlowCompletion (Ioi (0 : ℝ))).flow extinctCompletion.flow) := by
  rintro ⟨φ⟩
  let t : rightLimitClosure (Ioi (0 : ℝ)) :=
    ⟨0, by simpa only [rightLimitClosure_Ioi, mem_Ici] using (le_refl (0 : ℝ))⟩
  let y : extinctCompletion.flow.Slice t := ⟨PUnit.unit, rfl⟩
  exact ((φ.slice t).symm y).property.elim
end Bamler.MetricFlow
