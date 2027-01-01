/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Correspondence
import RicciFlow.Bamler.MetricFlow.KernelTransportMeasurability
import RicciFlow.MeasureTheory.WassersteinOne.DiracAmbient
/-! # Kernel transport costs inside a correspondence
The actual common time domains and actual isometries determine the comparison
integrand. Its equal-time value is exactly the ambient cross-distance.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal
universe u v w
noncomputable section
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)}
  {A : Set ℝ}
/-- The times at which both selected flow slices are embedded. -/
abbrev commonTimes (C : Correspondence.{u, v} F A) (i j : ι) : Set ℝ :=
  C.times i ∩ C.times j
/-- Regard a common time as a time in the first original flow. -/
abbrev leftTime (C : Correspondence.{u, v} F A) (i j : ι) (t : C.commonTimes i j) : I i :=
  ⟨t, C.subset_domain i t.2.1⟩
/-- Regard a common time as a time in the second original flow. -/
abbrev rightTime (C : Correspondence.{u, v} F A) (i j : ι) (t : C.commonTimes i j) : I j :=
  ⟨t, C.subset_domain j t.2.2⟩
/-- The extended transport cost of two actual backward kernel rows in the ambient. -/
def kernelTransportCost (C : Correspondence.{u, v} F A) (i j : ι)
    (s t : C.commonTimes i j) (hst : s ≤ t)
    (p : (F i).Slice (C.leftTime i j t) × (F j).Slice (C.rightTime i j t)) : ℝ≥0∞ :=
  wassersteinOnePrimal
    (((F i).kernelProbability (C.leftTime i j s) (C.leftTime i j t) hst p.1).map
      (C.embedding i ⟨s, s.2.1⟩))
    (((F j).kernelProbability (C.rightTime i j s) (C.rightTime i j t) hst p.2).map
      (C.embedding j ⟨s, s.2.2⟩))
/-- The actual comparison cost is spatially measurable, including equal times. -/
theorem measurable_kernelTransportCost (C : Correspondence.{u, v} F A) (i j : ι)
    (s t : C.commonTimes i j) (hst : s ≤ t) :
    Measurable (C.kernelTransportCost i j s t hst) :=
  measurable_wassersteinOnePrimal_kernel_map _ _ _ _ _ _ _ _
    (C.isometry_embedding _ _) (C.isometry_embedding _ _)
/-- At equal times the cost is exactly the ambient distance of the two embedded points. -/
theorem kernelTransportCost_self (C : Correspondence.{u, v} F A) (i j : ι)
    (t : C.commonTimes i j)
    (p : (F i).Slice (C.leftTime i j t) × (F j).Slice (C.rightTime i j t)) :
    C.kernelTransportCost i j t t le_rfl p =
      edist (C.embedding i ⟨t, t.2.1⟩ p.1) (C.embedding j ⟨t, t.2.2⟩ p.2) := by
  have h (k : ι) (t : C.times k) (x : (F k).Slice ⟨t, C.subset_domain k t.2⟩) :
      (((F k).kernelProbability ⟨t, C.subset_domain k t.2⟩
        ⟨t, C.subset_domain k t.2⟩ le_rfl x).map (C.embedding k t)) =
          (Measure.dirac (C.embedding k t x)).toProbabilityMeasure := by
    apply Subtype.ext
    change ((F k).kernel _ _ le_rfl x).map (C.embedding k t) = _
    rw [(F k).kernel_refl, Kernel.id_apply]
    exact Measure.map_dirac' (C.measurable_embedding k t) x
  exact (congrArg₂ wassersteinOnePrimal (h i ⟨t, t.2.1⟩ p.1)
    (h j ⟨t, t.2.2⟩ p.2)).trans (wassersteinOnePrimal_dirac_dirac_of_borel _ _)
/-- For one indexed flow, equal terminal points have zero comparison cost at every earlier time. -/
theorem kernelTransportCost_diagonal (C : Correspondence.{u, v} F A) (i : ι)
    (s t : C.commonTimes i i) (hst : s ≤ t) (x : (F i).Slice (C.leftTime i i t)) :
    C.kernelTransportCost i i s t hst (x, x) = 0 := by
  exact (wassersteinOnePrimal_map_eq_of_complete_source
    ((F i).kernelProbability (C.leftTime i i s) (C.leftTime i i t) hst x)
    ((F i).kernelProbability (C.leftTime i i s) (C.leftTime i i t) hst x)
    (C.isometry_embedding i ⟨s, s.2.1⟩)).trans (wassersteinOnePrimal_self _)
end Bamler.MetricFlow.Correspondence
