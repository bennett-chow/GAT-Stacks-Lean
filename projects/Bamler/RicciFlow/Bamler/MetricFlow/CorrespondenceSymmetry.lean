/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceDistance
import RicciFlow.Bamler.MetricFlow.CorrespondenceCostLaws
/-! # Reversing actual comparisons and symmetry of the within distance -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal
universe u v w
noncomputable section
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}
  {C : Correspondence.{u, v} F A} {i j : ι}
  {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {J : Set ℝ} {r : ℝ}
/-- Reverse an actual comparison by swapping every retained coupling.
The exceptional set and radius are unchanged. -/
def AdmissibleComparison.symm (D : C.AdmissibleComparison i j μ ν J r) :
    C.AdmissibleComparison j i ν μ J r where
  positive := D.positive
  exceptional := D.exceptional
  measurable_exceptional := D.measurable_exceptional
  exceptional_subset := D.exceptional_subset
  retained := D.retained
  defined t ht := ⟨(D.defined ht).2, (D.defined ht).1⟩
  coupling t := (D.coupling t).map Prod.swap
  isCoupling t := (D.isCoupling t).swap
  volume_le := D.volume_le
  kernel_cost_le s t hst := by
    let s' := D.commonTime s
    let t' := D.commonTime t
    calc
      _ = ∫⁻ p, C.kernelTransportCost j i ⟨s', s'.2.2, s'.2.1⟩
          ⟨t', t'.2.2, t'.2.1⟩ hst p.swap ∂D.coupling t :=
        lintegral_map (C.measurable_kernelTransportCost j i _ _ hst) measurable_swap
      _ = ∫⁻ p, C.kernelTransportCost i j s' t' hst p ∂D.coupling t :=
        lintegral_congr (fun p => C.kernelTransportCost_swap i j s' t' hst p)
      _ ≤ _ := D.kernel_cost_le s t hst
/-- Reversal retains exactly the original exceptional time set. -/
@[simp] theorem AdmissibleComparison.symm_exceptional
    (D : C.AdmissibleComparison i j μ ν J r) : D.symm.exceptional = D.exceptional := rfl
/-- Reversal uses the actual swapped original coupling at every retained time. -/
@[simp] theorem AdmissibleComparison.symm_coupling
    (D : C.AdmissibleComparison i j μ ν J r) (t : (A \ D.exceptional : Set ℝ)) :
    D.symm.coupling t = (D.coupling t).map Prod.swap := rfl
/-- The extended distance within a correspondence is symmetric. -/
theorem fDistanceWithin_comm : C.fDistanceWithin i j μ ν J = C.fDistanceWithin j i ν μ J := by
  apply le_antisymm
  · exact le_fDistanceWithin (fun _ D => fDistanceWithin_le_of_comparison D.symm)
  · exact le_fDistanceWithin (fun _ D => fDistanceWithin_le_of_comparison D.symm)
end Bamler.MetricFlow.Correspondence
