/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentPersistentSingularChartTubes
import RicciFlow.VolumeDichotomy.ClosedSpatialTubeCutoffCost
import RicciFlow.VolumeDichotomy.MetricRegularPointLipschitzChart
import RicciFlow.VolumeDichotomy.ClosedTangentPersistentSingularDimension
import RicciFlow.VolumeDichotomy.ClosedTangentSolitonPoleWindow
import RicciFlow.VolumeDichotomy.ClosedTangentSolitonSpatialDiameter
import RicciFlow.VolumeDichotomy.ClosedTangentDenseTrajectoryMoments

/-! # Cutoffs near persistent singular trajectories in metric-regular charts -/
noncomputable section
open Set Metric MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow Bamler.SmoothFlow
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

include P in
/-- At each metric-regular point of the presented soliton limit, one genuine coordinate
chart admits smooth cutoffs around its persistent singular trajectories with vanishing L¹
cost through second spatial order. The chart and soliton action are common to all radii. -/
theorem metric_regular_persistent_singular_cutoffs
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
        ∀ (k : ℕ) (r : ℕ → ℝ), (∀ i, 0 < r i) → Filter.Tendsto r Filter.atTop (𝓝 0) →
        let C := e '' ((closedBall o (k : ℝ) ∩ bad) ∩ e.source)
        ∃ u : ℕ → EuclideanSpace ℝ (Fin 4) → ℝ, (∀ i, ContDiff ℝ ∞ (u i)) ∧
          (∀ i y, u i y ∈ Icc 0 1) ∧ (∀ i y, y ∈ thickening (r i) C → u i y = 1) ∧
          (∀ i y, y ∉ thickening (3 * r i) C → u i y = 0) ∧ ∀ v w,
          let cost i y := ‖u i y‖ + ‖fderiv ℝ (u i) y v‖ + ‖fderiv ℝ (fderiv ℝ (u i)) y v w‖
          (∀ᶠ i in Filter.atTop, Integrable (cost i)) ∧
            Filter.Tendsto (fun i => ∫ y, cost i y) Filter.atTop (𝓝 0) := by
  intro tq bad x regular
  obtain ⟨e,contains,L,lip⟩ := regular.exists_lipschitz_coordinate_chart
  refine ⟨e,contains,?_⟩
  intro k r hr shrinks C
  obtain ⟨A,_,R,hR,tube⟩ := P.persistent_singular_coordinate_tube_volume hdim full pole hH
    h17 hthree S o Z dense drift k e.source e L lip
  exact exists_cutoffs_with_vanishing_spatial_jet_cost C hR tube r hr shrinks

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
