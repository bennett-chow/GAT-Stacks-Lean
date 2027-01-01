/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupCoreVolume
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldSliceChartVolume

/-! # Actual orbifold volume of every compact first-blowup chart core -/
noncomputable section
open Set Filter Function MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Integral.Measure Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal Topology
attribute [local instance 2] borelOf borelSpace_borelOf
universe u v
namespace BryantBlueprint.FirstBlowupSlab
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {X : Type v} [TopologicalSpace X] [T3Space X] [SecondCountableTopology X]
  {A : BryantOrbifold.Atlas X} (g : BryantOrbifold.RiemannianMetric A)
  {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} {B : FirstBlowupSlab S t p l a b}
  {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hdom : Iio (0 : ℝ) ⊆ P.times)
  {e : SliceCoordinates X (P.flow.restrict hdom)} {sm : (X → ℝ) → Prop}
  {Lop : (X → ℝ) → X → ℝ}
  {hb : b ∈ P.times} {p₀ : P.flow.Slice ⟨b, hb⟩} (hW : Ioc a b ⊆ P.times)
variable {q : (ofConjugateHeatFlowSupport
    (P.closedPointedPastMeasure (Subtype.mk b hb) p₀ hW B.greatest)).flow.Slice ⟨b, B.greatest.1⟩}
  (D : B.RadiusAtlas (P.closedPointedPastMeasure (Subtype.mk b hb) p₀ hW B.greatest) q)

set_option maxHeartbeats 1600000 in
-- The supported original first-stage slice reduces to the stationary orbifold slice.
/-- On the original stationary isolated orbifold, the physical closed-manifold
volumes of each compact regular chart core converge to its exact orbifold volume. -/
theorem RadiusAtlas.tendsto_physicalCore_orbifoldVolume
    (he : IsGeometricPresentation e (fun _ => g.lengthEDist) sm (fun _ => Lop))
    (i : D.2.2.chartIndex)
    (s : (D.2.2.chart i).lim.times) (hs : (s : ℝ) < b) {L : Set (D.2.2.chart i).lim.Carrier}
    (hL : IsCompact L) :
    let w : Iio (0 : ℝ) := ⟨s,P.subset (hW ((D.2.2.chart i).lim.times_subset s.2))⟩
    let j : (D.2.2.chart i).lim.Carrier → X := fun x =>
      (e w).symm (((D.2.2.chart i).lim.slice s x).val)
    Tendsto (fun n => riemannianVolumeMeasure (𝓡 4) S.Space (B.metric (D.1 n) s)
      (D.physicalCore i s L n)) atTop (𝓝 (g.volume (j '' L))) := by
  intro w j
  let φ := (D.2.2.chart i).lim
  have h := D.tendsto_physicalCore_volume i s.2 hs hL
  suffices g.volume (j '' L) = riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s) L by
    rw [this]
    exact h
  rcases isEmpty_or_nonempty φ.Carrier with h₀ | hx
  · simp only [Set.eq_empty_of_isEmpty L,Set.image_empty j,measure_empty]
  let st : Ioc a b := ⟨s,φ.times_subset s.2⟩
  let Q := P.closedPointedPast (Subtype.mk b hb) p₀ hW B.greatest
  let ι : Q.flow.Slice st → (P.flow.restrict hdom).Slice w := fun y => y.val
  have hi : Isometry ι := fun _ _ => rfl
  have hj : Continuous j := (e w).symm.continuous.comp (hi.continuous.comp (φ.continuous_slice s))
  refine g.volume_image_of_local_length (D.chart_dim i s hs (Classical.choice hx)) (φ.metric s) j hj
    ((e w).symm.injective.comp (Subtype.val_injective.comp (φ.injective_slice s)))
    ?_ hL.measurableSet
  intro x
  obtain ⟨N,hN,hn⟩ := φ.localIsometry s x
  refine ⟨N,hN,fun y hy z hz => ?_⟩
  have hd := he.distance w (j y) (j z)
  exact hd.symm.trans ((congrArg₂ (fun v z : (P.flow.restrict hdom).Slice w => edist v z)
    ((e w).apply_symm_apply _) ((e w).apply_symm_apply _)).trans (hn y hy z hz))

end BryantBlueprint.FirstBlowupSlab
