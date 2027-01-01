/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Integration.RiemannianMoments
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
import DifferentialGeometry.Geometry.Metric.Sphere.Isometry.OrthogonalAction

/-!
# Balance of the actual round-sphere volume

The actual antipodal isometry preserves round volume. Its sign action on the
Euclidean inclusion forces the vector integral to vanish.
-/

noncomputable section
open MeasureTheory
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure

namespace RoundThreeSphere

private local instance : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp [Ambient]⟩
private local instance : MeasurableSpace Carrier := borel Carrier
private local instance : BorelSpace Carrier := ⟨rfl⟩

/-- The actual Euclidean inclusion has zero vector integral for actual round volume. -/
theorem integral_inclusion_eq_zero : (∫ x, inclusion x ∂volume) = 0 := by
  let e : Ambient ≃ₗᵢ[ℝ] Ambient := LinearIsometryEquiv.neg ℝ
  let Φ := sphereDiffeo (n := 3) e
  have hm := riemannianVolumeMeasure_pullback_cross
    (roundMetric (E := Ambient) (n := 3)) Φ
  rw [Diffeomorph.pullbackMetricCross_eq_pullbackMetric, pullbackMetric_round_eq] at hm
  change volume = Measure.map (Φ.symm : Carrier → Carrier) volume at hm
  have he : MeasurableEmbedding (Φ.symm : Carrier → Carrier) :=
    Φ.symm.toHomeomorph.measurableEmbedding
  have hi : (∫ x, inclusion (Φ.symm x) ∂volume) = ∫ x, inclusion x ∂volume := by
    rw [← he.integral_map, ← hm]
  change (∫ x : Carrier, -(x : Ambient) ∂volume) = ∫ x, inclusion x ∂volume at hi
  rw [integral_neg] at hi
  have ht : (2 : ℝ) • (∫ x, inclusion x ∂volume) = 0 := by
    rw [two_smul]
    calc
      _ = -(∫ x, inclusion x ∂volume) + (∫ x, inclusion x ∂volume) :=
        congrArg (fun z => z + ∫ x, inclusion x ∂volume) hi.symm
      _ = 0 := neg_add_cancel _
  exact (smul_eq_zero.mp ht).resolve_left (by norm_num)

end RoundThreeSphere
