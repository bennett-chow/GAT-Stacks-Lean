/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentPersistentSingularChartTubes
import RicciFlow.VolumeDichotomy.ClosedSpatialCutoffPointwiseHeat
import RicciFlow.VolumeDichotomy.EuclideanParabolicWeyl
import RicciFlow.VolumeDichotomy.MetricRegularPointLipschitzChart
import RicciFlow.VolumeDichotomy.ClosedTangentPersistentSingularDimension
import RicciFlow.VolumeDichotomy.ClosedTangentSolitonPoleWindow
import RicciFlow.VolumeDichotomy.ClosedTangentSolitonSpatialDiameter
import RicciFlow.VolumeDichotomy.ClosedTangentDenseTrajectoryMoments

/-! # Bounded heat solutions across persistent singular trajectories in metric charts -/
noncomputable section
open Set Metric MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

private abbrev V := EuclideanSpace ℝ (Fin 4)
private abbrev I := Fin (Module.finrank ℝ V)

include P in
/-- In an actual metric-regular chart of the prescribed closed limit, any bounded solution
of the smoothly extended forward heat operator, continuous on spatial slices and jointly
continuous away from the persistent singular trajectories, is smooth across them. -/
theorem metric_regular_heat_smooth_across_persistent_singularities
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {hI : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))}
    {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (S : SolitonModel hI (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (o : X) (Z : Set X) (dense : Dense Z)
    (drift : ∀ k : ℕ, ∃ D : ℝ≥0, ∀ (s t : ↥(Q.times ∩ Iio (0 : ℝ))) (hst : s ≤ t),
      (s : ℝ) ∈ Icc (-3) (-1) → (t : ℝ) ∈ Icc (-2) (-1) → ∀ x ∈ ball o k ∩ Z,
        (∫⁻ z, edist (S.phiInv s x) z ∂Q.flow.kernel
          ⟨s,s.2.1⟩ ⟨t,t.2.1⟩ hst (S.phiInv t x)) ≤
          (D * NNReal.sqrt (Real.toNNReal ((t : ℝ) - s)) : ℝ≥0∞)) :
    let tq (t : Iio (0 : ℝ)) : ↥(Q.times ∩ Iio (0 : ℝ)) :=
      ⟨t,full.ge (mem_Iic.mpr t.2.le),t.2⟩
    let bad := {x : X | ∀ t : Iio (0 : ℝ), (t : ℝ) ∈ Icc (-2) (-1) →
      ¬ (closedLimitStrictPast Q full).HasLocalDimension ⟨t,S.phiInv (tq t) x⟩ 4}
    ∀ (x : X), IsMetricRegularPoint 4 x →
      ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4)), x ∈ e.source ∧
        ∀ (k : ℕ) (Ω : Set (ℝ × V)), IsOpen Ω →
          let C := e '' ((closedBall o (k : ℝ) ∩ bad) ∩ e.source)
          ∀ (A : ℝ × V → Matrix I I ℝ) (β : ℝ × V → I → ℝ),
          (∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω) →
          (∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω) → (∀ z ∈ Ω, (A z).PosDef) →
          ∀ u : ℝ × V → ℝ, (letI : MeasurableSpace V := borel V
            AEStronglyMeasurable u ((volume : Measure ℝ).prod (modelHaar (E := V)))) →
          (∀ K, IsCompact K → K ⊆ Ω → ∃ B, ∀ z ∈ K, ‖u z‖ ≤ B) →
          RegularityHormanderEuclideanEquation A β u (Ω \ (Prod.snd ⁻¹' closure C)) →
          ContinuousOn u (Ω \ (Prod.snd ⁻¹' closure C)) →
          (∀ t, ContinuousOn (fun y => u (t,y)) (Prod.mk t ⁻¹' Ω)) → ContDiffOn ℝ ∞ u Ω := by
  intro tq bad x regular
  obtain ⟨e,contains,L,lip⟩ := regular.exists_lipschitz_coordinate_chart
  refine ⟨e,contains,?_⟩
  intro k Ω op C A β sA sB pos u measurable bounded weak continuousOff slices
  obtain ⟨_,_,_,hR,tube⟩ := P.persistent_singular_coordinate_tube_volume hdim full pole hH
    h17 hthree S o Z dense drift k e.source e L lip
  exact contDiffOn_heat_of_cubic_spatial_tubes op hR tube sA sB pos measurable bounded weak
    continuousOff slices

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
