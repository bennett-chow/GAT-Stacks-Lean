/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAffineDriftOnTheCompleteSoliton
import RicciFlow.VolumeDichotomy.ClosedCompleteUnitSlicePotential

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
/-- Actual covered calibrated lifts of the chosen action on a dense set on the fixed negative band
give a quantitative drift bound everywhere. The shifted square root of the physical
unit potential supplies the affine envelope at the prescribed basepoint. -/
theorem original_global_affine_drift_of_covered_physical_lifts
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
    (o : X) (U : Set X) (dense : Dense U) {a b : ℝ} (hb : b ≤ 0)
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
    ∃ a : ℝ, 0 ≤ a ∧ ∀ (s t : ↥(Q.times ∩ Iio (0 : ℝ))) (st : s ≤ t),
      (s : ℝ) ∈ Icc (-3) (-1) → (t : ℝ) ∈ Icc (-2) (-1) → ∀ x : X,
        (∫⁻ z, edist (A.phiInv s x) z ∂Q.flow.kernel ⟨s,s.2.1⟩ ⟨t,t.2.1⟩ st (A.phiInv t x)) ≤
          ENNReal.ofReal ((a + 16 * dist o x) * Real.sqrt ((t : ℝ) - s)) := by
  intro R J lifts
  let t : ↥(Q.times ∩ Iio (0 : ℝ)) := ⟨-1,full.ge (by norm_num),by norm_num⟩
  have onBand : (t : ℝ) ∈ J := by norm_num [t,J]
  obtain ⟨F,_,agree,floor,lip,_⟩ := P.original_unit_distinguished_potential_continuous_extension
    dim full pole conc future h17 hthree hε good W anchor
  let M := Real.sqrt (1 + (F (A.phiInv t o) - W))
  apply P.original_affine_distance_drift_of_calibrated_lifts (by omega) conc hε good W anchor
    complete sep full A o U dense M (Real.sqrt_nonneg _) hb htimes σ hσ K pairs timewise
  intro x hx
  obtain ⟨c,path,charts⟩ := lifts x hx
  refine ⟨c,?_,path,charts⟩
  obtain ⟨i,z,ht,point,model⟩ := charts t onBand
  have native := P.unit_potential_gradient_at_window_chart_image full hε good W anchor hb
    htimes σ hσ (K i) ht z
  dsimp only at native
  rw [dim] at native
  obtain ⟨p,chart,_⟩ := native
  have scale : dist (A.phiInv t x) (A.phiInv t o) = dist o x := by
    rw [A.dist_eq t,A.phi_phiInv,A.phi_phiInv]
    simp [t,solitonScale,dist_comm]
  have move := lip.dist_le_mul (A.phiInv t x) (A.phiInv t o)
  rw [NNReal.coe_one,one_mul,Real.dist_eq] at move
  have moveOnModel := move.trans_eq scale
  have bound : Real.sqrt (1 + (F (A.phiInv t x) - W)) ≤ M + dist o x := by
    have lead := le_abs_self (Real.sqrt (1 + (F (A.phiInv t x) - W)) - M)
    exact (sub_le_iff_le_add'.mp (lead.trans moveOnModel))
  have pos : 0 ≤ 1 + (F (A.phiInv t x) - W) := by linarith only [floor (A.phiInv t x)]
  have square := pow_le_pow_left₀ (Real.sqrt_nonneg _) bound 2
  rw [Real.sq_sqrt pos] at square
  have same := agree p
  rw [chart,model] at same
  have density := P.original_window_calibrated_unit_potential_eq_distinguished full hb
    (htimes none) σ (K i) ht z W
  let hR : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
  let v := nonterminalDensity hR R.conjugate
  change -Real.log (v (c (-1)).val) - _ - W ≤ (M + dist o x)^2
  change (c (-1)).val = _ at point
  rw [point]
  change -Real.log (pullFun (K i).lim id v (-1,z)) -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (0 - (-1))) - W =
      distinguishedUnitPotential (Module.finrank ℝ E) full
        ((K i).lim.slice ⟨-1,interior_subset ht⟩ z) - W at density
  have chartTime : (-1 : ℝ) ∈ (K i).lim.times := interior_subset ht
  simp only [SmoothConvergence.pullFun,dite_eq_left chartTime,id_eq,
    sub_neg_eq_add,zero_add,mul_one] at density
  rw [dim,model] at density
  rw [dim]
  linarith only [density,square,same]

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
