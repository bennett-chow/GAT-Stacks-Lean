/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceCost
import RicciFlow.MeasureTheory.WassersteinOne.AmbientMetric
/-! # Pointwise symmetry and triangle of correspondence kernel costs -/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set
open scoped ENNReal
universe u v w
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}
/-- Swapping the two terminal points and indices preserves the actual kernel cost. -/
theorem kernelTransportCost_swap (C : Correspondence.{u, v} F A) (i j : ι)
    (s t : C.commonTimes i j) (hst : s ≤ t)
    (p : (F i).Slice (C.leftTime i j t) × (F j).Slice (C.rightTime i j t)) :
    C.kernelTransportCost j i ⟨s, s.2.2, s.2.1⟩ ⟨t, t.2.2, t.2.1⟩ hst p.swap =
      C.kernelTransportCost i j s t hst p :=
  wassersteinOnePrimal_map_comm _ _ (C.isometry_embedding j _) (C.isometry_embedding i _)
/-- Kernel transport costs satisfy triangle on actual common times of three flows. -/
theorem kernelTransportCost_triangle (C : Correspondence.{u, v} F A) (i j k : ι)
    (s t : (C.times i ∩ C.times j ∩ C.times k : Set ℝ)) (hst : s ≤ t)
    (x : (F i).Slice ⟨t, C.subset_domain i t.2.1.1⟩)
    (y : (F j).Slice ⟨t, C.subset_domain j t.2.1.2⟩)
    (z : (F k).Slice ⟨t, C.subset_domain k t.2.2⟩) :
    C.kernelTransportCost i k ⟨s, s.2.1.1, s.2.2⟩ ⟨t, t.2.1.1, t.2.2⟩ hst (x, z) ≤
      C.kernelTransportCost i j ⟨s, s.2.1⟩ ⟨t, t.2.1⟩ hst (x, y) +
        C.kernelTransportCost j k ⟨s, s.2.1.2, s.2.2⟩ ⟨t, t.2.1.2, t.2.2⟩ hst (y, z) :=
  wassersteinOnePrimal_map_triangle _ _ _ (C.isometry_embedding i _)
    (C.isometry_embedding j _) (C.isometry_embedding k _)
end Bamler.MetricFlow.Correspondence
