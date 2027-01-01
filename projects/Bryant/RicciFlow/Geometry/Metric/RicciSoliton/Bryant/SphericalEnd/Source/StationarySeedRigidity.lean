/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MetricSeedRigidity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.OrbifoldOverlap
import RicciFlow.Bamler.MetricFlow.TangentFlowFullWindow

/-! # Round tangents in the stationary presentation of the original singularity model

The raw singularity model quantifies tangents of a measured pair and gives
geometric coordinates on the restriction of its flow. Both statements refer
to the same negative times. The common spatial metric and continuity of the
kernel rows are consequences of the stationary geometric presentation.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open scoped Topology Manifold ContDiff ENNReal
universe u v
namespace Bamler.MetricFlow

/-- Full-domain restriction preserves every actual pointed blowdown. -/
theorem isTangentFlowAtInfinity_restrict_of_eq {I J : Set ℝ} (F : MetricFlow.{u} I)
    (h : J ⊆ I) (h' : I ⊆ J) (t : J) (p : (F.restrict h).Slice t)
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) :
    (F.restrict h).IsTangentFlowAtInfinity t p Q ↔
      F.IsTangentFlowAtInfinity ⟨t,h t.2⟩ p Q := by
  obtain rfl := Subset.antisymm h h'
  exact Iff.rfl

end Bamler.MetricFlow
namespace BryantBlueprint.SphericalEnd

/-- Every measured tangent at the original pole is represented by the round
cylinder once the four-model subsequential compactness theorem holds. -/
theorem round_representative_of_stationary_classification
    {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (h : Iio (0 : ℝ) ⊆ P.times)
    (e : SliceCoordinates X (P.flow.restrict h))
    (hd : ∀ t x y, edist (e t x) (e t y) = edist x y) (s : P.times) (q : P.flow.Slice s)
    {Q₀ Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hr : HasRoundThreeCylinderSlices Q₀) (h₀ : P.IsTangentFlowAtInfinity s q Q₀)
    (hQ : P.IsTangentFlowAtInfinity s q Q) {A B : MeasuredHalfPlaneModel.{v}}
    (hc : HasTriangleSlabCompactness e ⟨s, P.subset s.2⟩ ((e ⟨s, P.subset s.2⟩).symm q) A B)
    (hμ : Continuous (backwardProbabilityIn e ⟨s, P.subset s.2⟩ ((e ⟨s, P.subset s.2⟩).symm q))) :
    ∃ V : MetricFlowPair.{u} (Iic (0 : ℝ)), IsRoundShrinkingCylinder V ∧
      Nonempty (Q.AEIsometry V) := by
  let t : Iio (0 : ℝ) := ⟨s, P.subset s.2⟩
  let x := (e t).symm q
  have aux (T : MetricFlowPair.{u} (Iic (0 : ℝ))) (ht : P.IsTangentFlowAtInfinity s q T) :
      (P.flow.restrict h).IsTangentFlowAtInfinity t (e t x) T := by
    change (P.flow.restrict h).IsTangentFlowAtInfinity t (e t ((e t).symm q)) T
    have hq : (e t) ((e t).symm q) = q := (e t).apply_symm_apply q
    exact (congrArg (fun z : (P.flow.restrict h).Slice t =>
      (P.flow.restrict h).IsTangentFlowAtInfinity t z T) hq).mpr
      ((P.flow.isTangentFlowAtInfinity_restrict_of_eq h P.subset t q T).mpr
        (MetricFlowPair.isTangentFlowAtInfinity_iff.mp ht))
  exact tangentAtInfinity_aeIsometric_round_of_metric_seed e hd t x hμ hc hr (aux Q₀ h₀) (aux Q hQ)

/-- The smooth stationary presentation supplies narrow continuity at the pole.
The metric here may be the one induced from any one of its slices. -/
theorem round_representative_of_smooth_classification
    {M : Type u} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (Euc 4) M] [IsManifold 𝓘(ℝ, Euc 4) ∞ M]
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (h : Iio (0 : ℝ) ⊆ P.times)
    (e : SliceCoordinates M (P.flow.restrict h)) {L : (M → ℝ) → M → ℝ}
    (he : IsGeometricPresentation e (fun _ => edist) (ContMDiff 𝓘(ℝ, Euc 4) 𝓘(ℝ) ∞) (fun _ => L))
    (s : P.times) (q : P.flow.Slice s) {Q₀ Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hr : HasRoundThreeCylinderSlices Q₀) (h₀ : P.IsTangentFlowAtInfinity s q Q₀)
    (hQ : P.IsTangentFlowAtInfinity s q Q) {A B : MeasuredHalfPlaneModel.{v}}
    (hc : HasTriangleSlabCompactness e ⟨s, P.subset s.2⟩ ((e ⟨s, P.subset s.2⟩).symm q) A B) :
    ∃ V : MetricFlowPair.{u} (Iic (0 : ℝ)), IsRoundShrinkingCylinder V ∧
      Nonempty (Q.AEIsometry V) :=
  round_representative_of_stationary_classification h e he.distance s q hr h₀ hQ hc
    (continuous_backwardProbabilityIn he _ _)

/-- The same reduction uses orbifold test functions on the full uniformizers. -/
theorem round_representative_of_orbifold_classification
    {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {G : BryantOrbifold.Atlas X}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (h : Iio (0 : ℝ) ⊆ P.times)
    (e : SliceCoordinates X (P.flow.restrict h)) {L : (X → ℝ) → X → ℝ}
    (he : IsGeometricPresentation e (fun _ => edist) (BryantOrbifold.SmoothOnLifts G) (fun _ => L))
    (s : P.times) (q : P.flow.Slice s) {Q₀ Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hr : HasRoundThreeCylinderSlices Q₀) (h₀ : P.IsTangentFlowAtInfinity s q Q₀)
    (hQ : P.IsTangentFlowAtInfinity s q Q) {A B : MeasuredHalfPlaneModel.{v}}
    (hc : HasTriangleSlabCompactness e ⟨s, P.subset s.2⟩ ((e ⟨s, P.subset s.2⟩).symm q) A B) :
    ∃ V : MetricFlowPair.{u} (Iic (0 : ℝ)), IsRoundShrinkingCylinder V ∧
      Nonempty (Q.AEIsometry V) :=
  round_representative_of_stationary_classification h e he.distance s q hr h₀ hQ hc
    (BryantOrbifold.continuous_backwardProbabilityIn he _ _)

end BryantBlueprint.SphericalEnd
