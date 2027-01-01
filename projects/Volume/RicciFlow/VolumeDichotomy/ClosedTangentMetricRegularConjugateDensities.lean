/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentPersistentSingularChartTubes
import RicciFlow.VolumeDichotomy.ClosedPersistentConjugateSliceDensities
import RicciFlow.VolumeDichotomy.EuclideanParabolicWeyl
import RicciFlow.VolumeDichotomy.MetricRegularPointLipschitzChart
import RicciFlow.VolumeDichotomy.ClosedTangentPersistentSingularDimension
import RicciFlow.VolumeDichotomy.ClosedTangentSolitonPoleWindow
import RicciFlow.VolumeDichotomy.ClosedTangentSolitonSpatialDiameter
import RicciFlow.VolumeDichotomy.ClosedTangentDenseTrajectoryMoments

/-! # Slice measures in a metric-regular chart of the prescribed closed limit -/
noncomputable section
open Set Metric MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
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
/-- On the specified metric limit, a classical conjugate heat density in backward-age
coordinates extends across the persistent singular positions to a smooth density for
every local slice measure. The smooth coefficients and the classical equation refer to
the given chart; their construction from the soliton geometry is a separate step. -/
theorem metric_regular_chart_conjugate_slice_densities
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
          ∀ (A : ℝ × V → Matrix I I ℝ) (β : ℝ × V → I → ℝ) (c u : ℝ × V → ℝ),
          (∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω) →
          (∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω) → ContDiffOn ℝ ∞ c Ω →
          (∀ z ∈ Ω, (A z).PosDef) →
          (letI : MeasurableSpace V := borel V
           AEStronglyMeasurable u ((volume : Measure ℝ).prod (modelHaar (E := V)))) →
          (∀ K, IsCompact K → K ⊆ Ω → ∃ B, ∀ z ∈ K, ‖u z‖ ≤ B) →
          ContDiffOn ℝ ∞ u (Ω \ (Prod.snd ⁻¹' closure C)) →
          (∀ z ∈ Ω \ (Prod.snd ⁻¹' closure C),
            -(∑ i, ∑ j, A z i j * fderiv ℝ (fderiv ℝ u) z
              (0, chartModelBasis V i) (0, chartModelBasis V j)) +
            (∑ i, β z i * fderiv ℝ u z (0, chartModelBasis V i)) +
            fderiv ℝ u z (1,0) + c z * u z = 0) →
          ∀ p ∈ Ω, ∃ (W : Set (ℝ × V)) (w : ℝ × V → ℝ),
            IsOpen W ∧ p ∈ W ∧ W ⊆ Ω ∧ ContDiffOn ℝ ∞ w W ∧
            EqOn u w (W \ (Prod.snd ⁻¹' closure C)) ∧ ∀ (t : ℝ) (m : Measure V), m ≪ volume →
              let a := m.restrict (Prod.mk t ⁻¹' W)
              a.withDensity (fun y => ENNReal.ofReal (u (t,y))) =
                a.withDensity (fun y => ENNReal.ofReal (w (t,y))) := by
  intro tq bad x regular
  obtain ⟨e,contains,L,lip⟩ := regular.exists_lipschitz_coordinate_chart
  refine ⟨e,contains,?_⟩
  intro k Ω op C A β c u sA sB sc pos measurable bounded sm classicalEq p hp
  obtain ⟨_,_,_,hR,tube⟩ := P.persistent_singular_coordinate_tube_volume hdim full pole hH
    h17 hthree S o Z dense drift k e.source e L lip
  exact smooth_slice_density_of_classical_equation_off_cubic_set op hR tube sA sB sc pos
    measurable bounded sm classicalEq p hp

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
