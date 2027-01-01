/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.OriginalNativeClockDerivative
import RicciFlow.VolumeDichotomy.ClosedOriginalZeroRadiusSliceMass
import RicciFlow.Bamler.MetricFlow.RegularChartMeasure

/-! # Extending the actual native clock inequality across the original radius-zero locus -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- A nonpositive native chart-clock derivative off the actual original
radius-zero locus is nonpositive everywhere. Only the proved zero measure and
full support are used; no replacement pole, density or spatial chart is chosen. -/
theorem native_clock_derivative_nonpos_of_off_original_zero_radius
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (pole : Q.HasSingletonSlice 0) (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N) :
    let S := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let ordS : S.times.OrdConnected := by
      change (Iio (0 : ℝ) ∩ Q.times).OrdConnected
      rw [full]
      exact ordConnected_Iio.inter ordConnected_Iic
    ∀ (φ : S.flow.RegularChart) (W : ℝ) {q : ℝ} (hq : q ∈ interior φ.times),
      (∀ y : φ.Carrier,
        (⟨⟨q, (φ.times_subset (interior_subset hq)).1⟩,
          φ.slice ⟨q, interior_subset hq⟩ y⟩ :
          (closedLimitStrictPast Q full).SpaceTime) ∉ P.originalZeroRadiusLocus full →
        deriv (fun s => ageWeightedClockPotentialValue (Module.finrank ℝ E) W s
          (pullFun φ id (nonterminalDensity ordS S.conjugate) (s,y))) q ≤ 0) →
      ∀ y : φ.Carrier,
        deriv (fun s => ageWeightedClockPotentialValue (Module.finrank ℝ E) W s
          (pullFun φ id (nonterminalDensity ordS S.conjugate) (s,y))) q ≤ 0 := by
  intro S ordS φ W q hq off
  let τ : Iio (0 : ℝ) := ⟨q, (φ.times_subset (interior_subset hq)).1⟩
  let t : Q.times := ⟨q, (φ.times_subset (interior_subset hq)).2⟩
  let μ := (Q.conjugate.probability t : Measure (Q.flow.Slice t))
  let : IsProbabilityMeasure μ := (Q.conjugate.probability t).property
  let : μ.IsOpenPosMeasure := (Measure.isOpenPosMeasure_iff_support_eq_univ _).mpr (Q.fullSupport t)
  let A := {y : Q.flow.Slice t | (⟨τ,y⟩ : (closedLimitStrictPast Q full).SpaceTime) ∈
    P.originalZeroRadiusLocus full}
  have null : μ A = 0 :=
    (P.original_zero_radius_slice_measure hdim full pole conc h17 hthree τ).1
  have dense : Dense Aᶜ := μ.dense_of_ae (measure_eq_zero_iff_ae_notMem.mp null)
  have qneg : q < 0 := τ.2
  have earlier : q - 1 ∈ S.times :=
    ⟨by change q - 1 < 0; linarith, full.ge (by change q - 1 ≤ 0; linarith)⟩
  have acc : IsLeftAccumulationTime S.times q :=
    isLeftAccumulationTime_of_ordConnected ordS ⟨q,φ.times_subset (interior_subset hq)⟩
      ⟨⟨q-1,earlier⟩, by change q - 1 < q; linarith⟩
  let e : φ.Carrier → Q.flow.Slice t := φ.slice ⟨q, interior_subset hq⟩
  have openMap : IsOpenMap e := φ.isOpenMap_slice (interior_subset hq) acc
  have valid : e ⁻¹' Aᶜ ⊆ {y : φ.Carrier |
      deriv (fun s => ageWeightedClockPotentialValue (Module.finrank ℝ E) W s
        (pullFun φ id (nonterminalDensity ordS S.conjugate) (s,y))) q ≤ 0} := by
    intro y hy
    exact off y hy
  have closed : IsClosed {y : φ.Carrier |
      deriv (fun s => ageWeightedClockPotentialValue (Module.finrank ℝ E) W s
        (pullFun φ id (nonterminalDensity ordS S.conjugate) (s,y))) q ≤ 0} :=
    isClosed_le (Closing.native_age_weighted_clock_derivative_continuous S ordS
      inter_subset_left φ (Module.finrank ℝ E) W hq) continuous_const
  exact fun y => closed.closure_subset_iff.mpr valid ((dense.preimage openMap) y)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
