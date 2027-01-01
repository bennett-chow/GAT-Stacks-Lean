/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedUniformDriftOnSurvivingPhysicalTrajectories
import RicciFlow.VolumeDichotomy.ClosedSolitonDriftFromGoodTimes
import RicciFlow.VolumeDichotomy.ClosedTangentGeometryFromGoodClosedLimits

/-! # Drift of the selected soliton action from calibrated lifts at one reference slice -/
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

set_option maxHeartbeats 1600000 in
-- Identify both endpoint slices with the original action before removing the exceptional times.
/-- The drift field in the Appendix B trajectory contract follows from actual calibrated
lifts of the action on a single band. Only the time minus one potential is bounded on
each model ball. The conclusion covers every required time pair with one constant per ball. -/
theorem soliton_model_drift_of_calibrated_lifts
    (dim : 2 ≤ Module.finrank ℝ E) {H : ℝ≥0} (conc : Q.flow.IsHConcentrated H)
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
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := nonterminalDensity hI R.conjugate
    let J := Icc (-3 : ℝ) (-(1 / 2))
    let n := (Module.finrank ℝ E : ℝ)
    (∀ k : ℕ, ∃ M : ℝ, ∀ x ∈ ball o k ∩ U, ∃ c : ℝ → R.flow.regularPart,
      -Real.log (v (c (-1)).val) - n / 2 * Real.log (4 * Real.pi) ≤ M ∧
      (∀ q ∈ J, P.HasPhysicalCharacteristicAt htimes σ W c q) ∧
      (∀ (q : ↥(Q.times ∩ Iio (0 : ℝ))), (q : ℝ) ∈ J →
        ∃ j, ∃ z : (K j).lim.Carrier, ∃ hq : (q : ℝ) ∈ interior (K j).lim.times,
          (c q).val = (K j).lim.toSpaceTime (z,⟨q,interior_subset hq⟩) ∧
          (K j).lim.slice ⟨q,interior_subset hq⟩ z = A.phiInv q x)) →
    ∀ k : ℕ, ∃ D : ℝ≥0, ∀ (s t : ↥(Q.times ∩ Iio (0 : ℝ))) (st : s ≤ t),
      (s : ℝ) ∈ Icc (-3) (-1) → (t : ℝ) ∈ Icc (-2) (-1) → ∀ x ∈ ball o k ∩ U,
        (∫⁻ z, edist (A.phiInv s x) z ∂Q.flow.kernel ⟨s,s.2.1⟩ ⟨t,t.2.1⟩ st (A.phiInv t x)) ≤
          (D * NNReal.sqrt (Real.toNNReal ((t : ℝ) - s)) : ℝ≥0∞) := by
  intro R hI v J n lifts k
  obtain ⟨M,lift⟩ := lifts k
  obtain ⟨D,uniform⟩ := P.uniform_drift_on_surviving_physical_trajectories dim conc hε good W
    anchor 2 3 M (δ := 1 / 2) (by norm_num) complete sep
  obtain ⟨bad,null,drift⟩ := uniform hb htimes σ hσ
  refine ⟨D,?_⟩
  intro s t st sb tb x hx
  obtain ⟨c,ref,path,chart⟩ := lift x hx
  refine closedSoliton_all_time_drift_of_good_time_pairs A null D x ?_ s t st sb tb
  intro l r lr lb rb lg rg
  rcases lt_or_eq_of_le lr with ord | eq
  · have rb' : (r : ℝ) ∈ J := ⟨(by norm_num : (-3 : ℝ) ≤ -2).trans rb.1,rb.2⟩
    obtain ⟨i,p,ht,pole,idt⟩ := chart r rb'
    obtain ⟨j,y,hs,early,ids⟩ := chart l lb
    have one : (-1 : ℝ) ∈ J := by norm_num [J]
    have conserve := P.physical_characteristic_potential_equal_on_connected_set htimes σ W hε
      good hb hσ c isPreconnected_Icc path rb' one
    have cap : -Real.log (v (c r).val) - n / 2 * Real.log (4 * Real.pi * (0 - r)) ≤ M := by
      change -Real.log (v (c r).val) - n / 2 * Real.log (4 * Real.pi * (0 - r)) - W =
        -Real.log (v (c (-1)).val) - n / 2 * Real.log (4 * Real.pi * (0 - (-1))) - W at conserve
      simp only [sub_neg_eq_add,zero_add,mul_one] at conserve
      linarith only [ref,conserve]
    have sub : Icc (l : ℝ) (r : ℝ) ⊆ J := Icc_subset_Icc lb.1 rb'.2
    have covered (q : ℝ) (hq : q ∈ Icc (l : ℝ) (r : ℝ)) :
        ∃ m, ∃ z : (K m).lim.Carrier, ∃ hz : q ∈ interior (K m).lim.times,
          (c q).val = (K m).lim.toSpaceTime (z,⟨q,interior_subset hz⟩) := by
      have inJ := sub hq
      have neg : q < 0 := inJ.2.trans_lt (by norm_num)
      let u : ↥(Q.times ∩ Iio (0 : ℝ)) := ⟨q,full.ge (mem_Iic.mpr neg.le),neg⟩
      obtain ⟨m,z,hz,rep,_⟩ := chart u inJ
      exact ⟨m,z,hz,rep⟩
    have bound := drift K i j (pairs i) (timewise i) (timewise j) p y l r ord ht hs lg rg rb
      (by linarith only [lb.1,rb.2] : (r : ℝ) - l ≤ 3) c pole early cap
      (fun q hq => path q (sub hq)) covered
    rw [← idt,← ids]
    exact bound
  · subst r
    rw [(tangentNegativeFlow Q).kernel_refl,ProbabilityTheory.Kernel.id_apply]
    simp

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
