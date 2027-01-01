/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.Separation
import RicciFlow.MeasureTheory.Measure.ProbabilitySupport

/-!
# Support isometry and zero Gromov–Wasserstein distance
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter
open scoped ENNReal Topology

universe u

namespace MeasureTheory.ProbabilityMeasure
/-- Restricting both probabilities to their supports preserves their
Gromov–Wasserstein distance. -/
theorem gromovWassersteinOne_onSupport
    {X Y : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    gromovWassersteinOne μ.onSupport ν.onSupport = gromovWassersteinOne μ ν := by
  have hμ : gromovWassersteinOne μ.onSupport μ = 0 :=
    gromovWassersteinOne_eq_zero_of_isometry_map_eq _ _
      isometry_subtype_coe (onSupport_map_subtype μ)
  have hν : gromovWassersteinOne ν.onSupport ν = 0 :=
    gromovWassersteinOne_eq_zero_of_isometry_map_eq _ _
      isometry_subtype_coe (onSupport_map_subtype ν)
  have hμ' : gromovWassersteinOne μ μ.onSupport = 0 := by
    rw [gromovWassersteinOne_comm, hμ]
  have hν' : gromovWassersteinOne ν ν.onSupport = 0 := by
    rw [gromovWassersteinOne_comm, hν]
  apply le_antisymm
  · calc
      _ ≤ gromovWassersteinOne μ.onSupport μ + gromovWassersteinOne μ ν.onSupport :=
        gromovWassersteinOne_triangle _ _ _
      _ ≤ gromovWassersteinOne μ.onSupport μ +
          (gromovWassersteinOne μ ν + gromovWassersteinOne ν ν.onSupport) :=
        add_le_add le_rfl (gromovWassersteinOne_triangle _ _ _)
      _ = _ := by rw [hμ, hν']; simp
  · calc
      _ ≤ gromovWassersteinOne μ μ.onSupport + gromovWassersteinOne μ.onSupport ν :=
        gromovWassersteinOne_triangle _ _ _
      _ ≤ gromovWassersteinOne μ μ.onSupport +
          (gromovWassersteinOne μ.onSupport ν.onSupport +
            gromovWassersteinOne ν.onSupport ν) :=
        add_le_add le_rfl (gromovWassersteinOne_triangle _ _ _)
      _ = _ := by rw [hμ', hν]; simp

/-- The support restrictions are related by a measure-preserving isometry. -/
def HasIsometricSupport
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) : Prop :=
  ∃ e : (μ : Measure X).support ≃ᵢ (ν : Measure Y).support,
    μ.onSupport.map e = ν.onSupport

/-- Zero Gromov–Wasserstein distance is exactly measure-preserving support isometry. -/
theorem gromovWassersteinOne_eq_zero_iff_hasIsometricSupport
    {X Y : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    gromovWassersteinOne μ ν = 0 ↔ HasIsometricSupport μ ν := by
  rw [← gromovWassersteinOne_onSupport]
  exact gromovWassersteinOne_eq_zero_iff_isometryEquiv μ.onSupport ν.onSupport
end MeasureTheory.ProbabilityMeasure
