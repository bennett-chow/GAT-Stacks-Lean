/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.IsometryAmbient
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMetric
/-! # Point-mass transport in arbitrary metric ambients
The ambient need not be separable or complete. The finite subspace consisting
of the two points reduces the computation to the existing Dirac formula.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set TopologicalSpace
open scoped ENNReal
namespace MeasureTheory.ProbabilityMeasure
/-- In any Borel metric space, the primal transport distance between two point
masses equals their extended distance, without ambient separability. -/
theorem wassersteinOnePrimal_dirac_dirac_of_borel
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] (x y : Z) :
    wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
      (Measure.dirac y).toProbabilityMeasure = edist x y := by
  let S : Set Z := {x, y}
  have hSf : S.Finite := (finite_singleton y).insert x
  have hSc : IsComplete S := hSf.isCompact.isComplete
  have hSs : IsSeparable S := hSf.isSeparable
  let : CompleteSpace S := hSc.completeSpace_coe
  let : SeparableSpace S := hSs.separableSpace
  let a : S := ⟨x, Or.inl rfl⟩
  let b : S := ⟨y, Or.inr (mem_singleton y)⟩
  have hmap (z : S) : ((Measure.dirac z).toProbabilityMeasure).map
      (fun z : S => (z : Z)) = (Measure.dirac (z : Z)).toProbabilityMeasure := by
    apply Subtype.ext
    exact Measure.map_dirac' measurable_subtype_coe z
  have h := wassersteinOnePrimal_map_eq_of_complete_source
    (Measure.dirac a).toProbabilityMeasure (Measure.dirac b).toProbabilityMeasure
    (f := fun z : S => (z : Z)) isometry_subtype_coe
  rw [hmap, hmap] at h
  have hc : wassersteinOnePrimal (Measure.dirac a).toProbabilityMeasure
      (Measure.dirac b).toProbabilityMeasure = edist a b := by
    rw [wassersteinOnePrimal_dirac]
    exact lintegral_dirac' _ (by fun_prop)
  exact h.trans hc
end MeasureTheory.ProbabilityMeasure
