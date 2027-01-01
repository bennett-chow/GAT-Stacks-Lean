/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSolitonDriftFromCoveredPhysicalLifts
import RicciFlow.VolumeDichotomy.ClosedTangentDenseTrajectoryMoments
import RicciFlow.VolumeDichotomy.ClosedTangentGeometryFromGoodClosedLimits

/-! # The Appendix B trajectory record from almost-everywhere physical lifts -/
noncomputable section
open Set Filter Metric MeasureTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The model probability carried by the prescribed soliton action has full support.
At reference age one the slice map is an onto isometry for the physical metric. -/
theorem soliton_probability_open_pos (full : Q.times = Iic 0)
    {I : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel I (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X) :
    (A.potential : Measure X).IsOpenPosMeasure := by
  let t : ↥(Q.times ∩ Iio (0 : ℝ)) := ⟨-1,full.ge (by norm_num),by norm_num⟩
  let μ := ((tangentNegativeConjugate Q).probability t : Measure ((tangentNegativeFlow Q).Slice t))
  let : μ.IsOpenPosMeasure := (Measure.isOpenPosMeasure_iff_support_eq_univ _).mpr
    (Q.fullSupport ⟨t,t.2.1⟩)
  have iso : Isometry (A.phi t) := Isometry.of_dist_eq fun x y => by
    simpa [t,solitonScale] using (A.dist_eq t x y).symm
  rw [← A.map_phi_probability t]
  exact iso.continuous.isOpenPosMeasure_map (μ := μ) (fun x => ⟨A.phiInv t x,A.phi_phiInv t x⟩)

set_option maxHeartbeats 1400000 in
-- Full support and closed sublevels retain the same ball constant at exceptional model points.
/-- Assemble the exact trajectory witness for the same soliton action. Realization by
calibrated physical lifts on a set of full distinguished mass suffices. The drift field
then holds at every model point, with the same constant on each open ball. -/
def trajectoriesOfConullPhysicalLifts
    (dim : Module.finrank ℝ E = 4) (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn 4))
    (pole : Q.HasSingletonSlice 0) (future : Q.flow.IsFutureContinuous)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (complete : ∀ t, CompleteSpace (P.comparison.Space t))
    (sep : ∀ t, SeparableSpace (P.comparison.Space t)) (full : Q.times = Iic 0)
    {I : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel I (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (o : X) {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ m, (restrictFamily P.poleRows (Ioo a b) m).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun m => restrictFamily P.poleRows (Ioo a b) (m.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (pairs : ∀ i j, HeatKernelPairTendsto (K i) (K j)) (timewise : ∀ i, TimewiseTendsto (K i)) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let J := Icc (-3 : ℝ) (-(1 / 2))
    (∀ᵐ x ∂(A.potential : Measure X), ∃ c : ℝ → R.flow.regularPart,
      (∀ q ∈ J, P.HasPhysicalCharacteristicAt htimes σ W c q) ∧
      (∀ (q : ↥(Q.times ∩ Iio (0 : ℝ))), (q : ℝ) ∈ J →
        ∃ j, ∃ z : (K j).lim.Carrier, ∃ hq : (q : ℝ) ∈ interior (K j).lim.times,
          (c q).val = (K j).lim.toSpaceTime (z,⟨q,interior_subset hq⟩) ∧
          (K j).lim.slice ⟨q,interior_subset hq⟩ z = A.phiInv q x)) →
    ClosedLimitSolitonTrajectories Q := by
  intro R J realized
  let U := {x : X | ∃ c : ℝ → R.flow.regularPart,
    (∀ q ∈ J, P.HasPhysicalCharacteristicAt htimes σ W c q) ∧
    (∀ (q : ↥(Q.times ∩ Iio (0 : ℝ))), (q : ℝ) ∈ J →
      ∃ j, ∃ z : (K j).lim.Carrier, ∃ hq : (q : ℝ) ∈ interior (K j).lim.times,
        (c q).val = (K j).lim.toSpaceTime (z,⟨q,interior_subset hq⟩) ∧
        (K j).lim.slice ⟨q,interior_subset hq⟩ z = A.phiInv q x)}
  let : (A.potential : Measure X).IsOpenPosMeasure := soliton_probability_open_pos full A
  have dense : Dense U := (A.potential : Measure X).dense_of_ae realized
  refine
    { times := I
      space := X
      action := A
      center := o
      trajectorySet := univ
      dense := dense_univ
      drift := ?_ }
  intro k
  obtain ⟨D,bound⟩ := P.soliton_model_drift_of_covered_physical_lifts dim conc pole future
    h17 hthree hε good W anchor complete sep full A o U hb htimes σ hσ K pairs timewise
    (fun _ hx => hx) k
  refine ⟨D,?_⟩
  intro s t st hs ht x hx
  apply solitonModel_first_moment_on_closure A s t st (ball o (k : ℝ) ∩ U) _
    (bound s t st hs ht)
  exact isOpen_ball.inter_closure ⟨hx.1,dense x⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
