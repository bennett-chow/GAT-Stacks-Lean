/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSolitonModelDriftFromCalibratedLifts
import RicciFlow.VolumeDichotomy.ClosedUnitPotentialOnPhysicalMetricBalls

/-! # The drift field of the original Appendix B trajectories from genuine physical lifts -/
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

set_option maxHeartbeats 1400000 in
-- The time minus one chart is used only to identify the actual reference density.
/-- Actual covered calibrated lifts of the chosen action on the fixed negative band
supply its full Appendix B drift field. All constants on model balls, endpoint entropy
floors, kernel lower bounds and the passage to every time pair are derived. -/
theorem soliton_model_drift_of_covered_physical_lifts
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
    (o : X) (U : Set X) {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ m, (restrictFamily P.poleRows (Ioo a b) m).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun m => restrictFamily P.poleRows (Ioo a b) (m.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (pairs : ∀ i j, HeatKernelPairTendsto (K i) (K j)) (timewise : ∀ i, TimewiseTendsto (K i)) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let J := Icc (-3 : ℝ) (-(1 / 2))
    (∀ x ∈ U, ∃ c : ℝ → R.flow.regularPart,
      (∀ q ∈ J, P.HasPhysicalCharacteristicAt htimes σ W c q) ∧
      (∀ (q : ↥(Q.times ∩ Iio (0 : ℝ))), (q : ℝ) ∈ J →
        ∃ j, ∃ z : (K j).lim.Carrier, ∃ hq : (q : ℝ) ∈ interior (K j).lim.times,
          (c q).val = (K j).lim.toSpaceTime (z,⟨q,interior_subset hq⟩) ∧
          (K j).lim.slice ⟨q,interior_subset hq⟩ z = A.phiInv q x)) →
    ∀ k : ℕ, ∃ D : ℝ≥0, ∀ (s t : ↥(Q.times ∩ Iio (0 : ℝ))) (st : s ≤ t),
      (s : ℝ) ∈ Icc (-3) (-1) → (t : ℝ) ∈ Icc (-2) (-1) → ∀ x ∈ ball o k ∩ U,
        (∫⁻ z, edist (A.phiInv s x) z ∂Q.flow.kernel ⟨s,s.2.1⟩ ⟨t,t.2.1⟩ st (A.phiInv t x)) ≤
          (D * NNReal.sqrt (Real.toNNReal ((t : ℝ) - s)) : ℝ≥0∞) := by
  intro R J lifts
  let t : ↥(Q.times ∩ Iio (0 : ℝ)) := ⟨-1,full.ge (by norm_num),by norm_num⟩
  have onBand : (t : ℝ) ∈ J := by norm_num [t,J]
  apply P.soliton_model_drift_of_calibrated_lifts (by omega) conc hε good W anchor complete sep
    full A o U hb htimes σ hσ K pairs timewise
  intro k
  obtain ⟨M,ballCap⟩ := P.unit_distinguished_potential_bounded_on_physical_balls dim full pole
    conc future h17 hthree hε good W anchor (A.phiInv t o) (k : ℝ)
  refine ⟨M,?_⟩
  intro x hx
  obtain ⟨c,path,charts⟩ := lifts x hx.2
  refine ⟨c,?_,path,charts⟩
  obtain ⟨i,z,ht,point,model⟩ := charts t onBand
  have native := P.unit_potential_gradient_at_window_chart_image full hε good W anchor hb
    htimes σ hσ (K i) ht z
  dsimp only at native
  rw [dim] at native
  obtain ⟨p,chart,_⟩ := native
  have ball : dist (A.phiInv t x) (A.phiInv t o) ≤ (k : ℝ) := by
    rw [A.dist_eq t,A.phi_phiInv,A.phi_phiInv]
    simpa [t,solitonScale] using (Metric.mem_ball.mp hx.1).le
  have bound := ballCap p (by rwa [chart,model])
  rw [chart] at bound
  have density := P.original_window_calibrated_unit_potential_eq_distinguished full hb
    (htimes none) σ (K i) ht z W
  let hR : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
  let v := nonterminalDensity hR R.conjugate
  change -Real.log (v (c (-1)).val) - _ ≤ M
  change (c (-1)).val = _ at point
  rw [point]
  change -Real.log (pullFun (K i).lim id v (-1,z)) -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (0 - (-1))) - W =
      distinguishedUnitPotential (Module.finrank ℝ E) full
        ((K i).lim.slice ⟨-1,interior_subset ht⟩ z) - W at density
  have chartTime : (-1 : ℝ) ∈ (K i).lim.times := interior_subset ht
  simp only [SmoothConvergence.pullFun,dite_eq_left chartTime,id_eq,
    sub_neg_eq_add,zero_add,mul_one] at density
  rw [dim] at density ⊢
  linarith only [density,bound]

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
