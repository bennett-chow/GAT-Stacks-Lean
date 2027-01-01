/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.RegularDistribution

/-! # Null critical sets and absolute continuity of scalar distributions

Sard alone does not imply that the volume distribution of a scalar function
is absolutely continuous. Coarea controls its regular part; the remaining
critical-point volume must be controlled separately. These lemmas retain that
obligation explicitly, including on localized measurable regions.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold ENNReal

namespace RicciFlow.Analysis.Manifold.Coarea
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The volume of regular points has an absolutely continuous distribution
under the actual scalar function. No compact-support assumption is needed. -/
theorem map_regular_volume_absolutelyContinuous (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ((riemannianVolumeMeasure (I := I) (M := M) g).restrict
      {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0}).map f ≪ volume := by
  rw [map_regular_volume_eq_withDensity g hf]
  exact withDensity_absolutelyContinuous _ _

/-- The regular part of every level has zero ambient volume, even when the
level value is critical elsewhere. This is not a statement about its area. -/
theorem volume_regular_level_eq_zero (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (s : ℝ) :
    riemannianVolumeMeasure (I := I) (M := M) g
      ({x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0} ∩ {x | f x = s}) = 0 := by
  have h := map_regular_volume_absolutelyContinuous g hf (measure_singleton s)
  rw [Measure.map_apply hf.continuous.measurable (measurableSet_singleton s),
    Measure.restrict_apply ((measurableSet_singleton s).preimage hf.continuous.measurable)] at h
  change riemannianVolumeMeasure (I := I) (M := M) g
    ({x | f x = s} ∩ {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0}) = 0 at h
  simpa only [inter_comm] using h

/-- Once critical points in a region have zero ambient volume, its entire
volume distribution is absolutely continuous. The nullity assumption concerns
points in the manifold, not just their critical values in the real line. -/
theorem map_volume_restrict_absolutelyContinuous_of_critical_null
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {U : Set M} (hU : MeasurableSet U)
    (hcrit : riemannianVolumeMeasure (I := I) (M := M) g
      (U ∩ {x | mfderiv I 𝓘(ℝ, ℝ) f x = 0}) = 0) :
    ((riemannianVolumeMeasure (I := I) (M := M) g).restrict U).map f ≪ volume := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let R := {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0}
  have heq : U =ᵐ[μ] U ∩ R := by
    filter_upwards [compl_mem_ae_iff.mpr hcrit] with x hx
    apply propext
    constructor
    · intro hxU
      exact ⟨hxU, fun hc => hx ⟨hxU, hc⟩⟩
    · exact And.left
  have hμ : μ.restrict U = (μ.restrict R).restrict U := by
    rw [Measure.restrict_restrict hU]
    exact Measure.restrict_congr_set heq
  have hac : μ.restrict U ≪ μ.restrict R := by
    rw [hμ]
    exact Measure.absolutelyContinuous_restrict
  exact (hac.map hf.continuous.measurable).trans (map_regular_volume_absolutelyContinuous g hf)

end RicciFlow.Analysis.Manifold.Coarea
