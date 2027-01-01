/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.WeightedSphereMoments
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Weighted moments for Riemannian volume

The strict moment theorem applies to the actual Riemannian volume measure on a
compact smooth manifold. Its round three-sphere specialization uses the induced
round metric and the sphere inclusion into Euclidean four-space.
-/

open MeasureTheory Metric
open scoped Manifold ContDiff

namespace RiemannianMoments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Positive weights and a nonconstant unit-valued map have a strict moment
inequality for Riemannian volume. -/
theorem norm_moment_lt_mass (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (w : C(M, ℝ)) (f : C(M, V)) (hw : ∀ x, 0 < w x)
    (hf : ∀ x, ‖f x‖ = 1) (hspread : ∃ x y, f x ≠ f y) :
    ‖WeightedSphereMoments.moment
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g) w f‖ <
      WeightedSphereMoments.mass
        (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g) w := by
  let μ := DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isOpenPosMeasure g
  exact WeightedSphereMoments.norm_moment_lt_mass μ w f hw hf hspread

end RiemannianMoments

namespace RoundThreeSphere

/-- Euclidean four-space containing the unit round three-sphere. -/
abbrev Ambient := EuclideanSpace ℝ (Fin 4)

/-- The standard unit sphere as a subtype of Euclidean four-space. -/
abbrev Carrier := sphere (0 : Ambient) 1

private local instance : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp [Ambient]⟩
private local instance : MeasurableSpace Carrier := borel Carrier
private local instance : BorelSpace Carrier := ⟨rfl⟩
private local instance : CompactSpace Carrier := Metric.sphere.compactSpace _ _

/-- Riemannian volume of the induced unit round metric. -/
noncomputable def volume : Measure Carrier :=
  DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 3) Carrier
    (DifferentialGeometry.Geometry.roundMetric (E := Ambient) (n := 3))

/-- The canonical inclusion of the unit sphere into Euclidean four-space. -/
def inclusion : C(Carrier, Ambient) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The sphere inclusion has unit norm. -/
theorem norm_inclusion (x : Carrier) : ‖inclusion x‖ = 1 := by
  simpa only [inclusion, ContinuousMap.coe_mk, mem_sphere_zero_iff_norm] using x.property

/-- Antipodal points witness nonconstancy of the sphere inclusion. -/
theorem inclusion_nonconstant : ∃ x y, inclusion x ≠ inclusion y := by
  obtain ⟨v, hv⟩ := exists_norm_eq Ambient (show 0 ≤ (1 : ℝ) by norm_num)
  let x : Carrier := ⟨v, by simpa only [mem_sphere_zero_iff_norm] using hv⟩
  let y : Carrier := ⟨-v, by simpa only [mem_sphere_zero_iff_norm, norm_neg] using hv⟩
  refine ⟨x, y, ?_⟩
  intro h
  have heq : v = -v := h
  have hv0 : v = 0 := by
    have : (2 : ℝ) • v = 0 := by
      rw [two_smul]
      calc v + v = v + -v := congrArg (v + ·) heq
           _ = 0 := add_neg_cancel v
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  simp [hv0] at hv

/-- Riemannian volume is positive on each nonempty open part of the sphere. -/
theorem volume_isOpenPosMeasure : volume.IsOpenPosMeasure :=
  DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isOpenPosMeasure _

/-- The round sphere has finite Riemannian volume. -/
theorem volume_isFiniteMeasure : IsFiniteMeasure volume :=
  DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _

/-- The actual round sphere and its inclusion satisfy the strict moment inequality. -/
theorem norm_moment_lt_mass (w : C(Carrier, ℝ)) (hw : ∀ x, 0 < w x) :
    ‖WeightedSphereMoments.moment volume w inclusion‖ < WeightedSphereMoments.mass volume w := by
  exact RiemannianMoments.norm_moment_lt_mass
    (DifferentialGeometry.Geometry.roundMetric (E := Ambient) (n := 3))
    w inclusion hw norm_inclusion inclusion_nonconstant

/-- The weighted integral over the round three-sphere has the specified unique minimizer. -/
theorem isMinOn_iff (w : C(Carrier, ℝ)) (hw : ∀ x, 0 < w x) (c : Ambient) :
    IsMinOn (WeightedSphereMoments.objective volume w inclusion) Set.univ c ↔
      c = HyperbolicMinimization.minimizer
        (WeightedSphereMoments.mass volume w)
        (WeightedSphereMoments.moment volume w inclusion) := by
  let : IsFiniteMeasure volume := volume_isFiniteMeasure
  let : volume.IsOpenPosMeasure := volume_isOpenPosMeasure
  exact WeightedSphereMoments.isMinOn_iff volume w inclusion hw norm_inclusion
    inclusion_nonconstant c

end RoundThreeSphere
