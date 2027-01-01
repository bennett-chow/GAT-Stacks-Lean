/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSelfsimilarQuantitativeTrajectoryDrift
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
/-- A quadratic envelope for the actual reference potential on a dense family gives
a global first-moment bound growing at most linearly in the model distance. The
same two coefficients work at every point, including points outside the native charts. -/
theorem original_affine_distance_drift_of_calibrated_lifts
    (dim : 2 ≤ Module.finrank ℝ E) {H : ℝ≥0} (conc : Q.flow.IsHConcentrated H)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (complete : ∀ t, CompleteSpace (P.comparison.Space t))
    (sep : ∀ t, SeparableSpace (P.comparison.Space t)) (full : Q.times = Iic 0)
    {I : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel I (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (o : X) (U : Set X) (dense : Dense U) (M : ℝ) (hM : 0 ≤ M) {a b : ℝ} (hb : b ≤ 0)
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
    (∀ x ∈ U, ∃ c : ℝ → R.flow.regularPart,
      -Real.log (v (c (-1)).val) - n / 2 * Real.log (4 * Real.pi) - W ≤ (M + dist o x)^2 ∧
      (∀ q ∈ J, P.HasPhysicalCharacteristicAt htimes σ W c q) ∧
      (∀ (q : ↥(Q.times ∩ Iio (0 : ℝ))), (q : ℝ) ∈ J →
        ∃ j, ∃ z : (K j).lim.Carrier, ∃ hq : (q : ℝ) ∈ interior (K j).lim.times,
          (c q).val = (K j).lim.toSpaceTime (z,⟨q,interior_subset hq⟩) ∧
          (K j).lim.slice ⟨q,interior_subset hq⟩ z = A.phiInv q x)) →
    ∃ a : ℝ, 0 ≤ a ∧ ∀ (s t : ↥(Q.times ∩ Iio (0 : ℝ))) (st : s ≤ t),
      (s : ℝ) ∈ Icc (-3) (-1) → (t : ℝ) ∈ Icc (-2) (-1) → ∀ x : X,
        (∫⁻ z, edist (A.phiInv s x) z ∂Q.flow.kernel ⟨s,s.2.1⟩ ⟨t,t.2.1⟩ st (A.phiInv t x)) ≤
          ENNReal.ofReal ((a + 16 * dist o x) * Real.sqrt ((t : ℝ) - s)) := by
  intro R hI v J n lifts
  obtain ⟨B,Bpos,uniform⟩ := P.original_quantitative_first_moment_on_physical_trajectories
    dim conc hε good W anchor complete sep
  obtain ⟨bad,null,drift⟩ := uniform hb htimes σ hσ
  let a := 8 * (Real.sqrt B + 2 * (M + 1))
  refine ⟨a, by dsimp only [a]; positivity, ?_⟩
  intro s t st sb tb x
  let w := M + dist o x + 1
  have wpos : 0 ≤ w := by dsimp only [w]; positivity
  let d := 8 * (Real.sqrt B + 2 * w)
  have dp : 0 ≤ d := by dsimp only [d]; positivity
  let D : ℝ≥0 := ⟨d,dp⟩
  have coeff : a + 16 * dist o x = d := by dsimp only [a,d,w]; ring
  have conversion (u v : ℝ) (h : u ≤ v) :
      ENNReal.ofReal (d * Real.sqrt (v-u)) =
        (D * NNReal.sqrt (Real.toNNReal (v-u)) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_mul dp]
    have eqn : (NNReal.sqrt (Real.toNNReal (v-u)) : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt (v-u)) := by
      rw [← ENNReal.ofReal_coe_nnreal,Real.coe_sqrt,Real.coe_toNNReal _ (sub_nonneg.mpr h)]
    exact congrArg₂ (· * ·) (ENNReal.ofReal_coe_nnreal (p := D)) eqn.symm
  rw [coeff,conversion _ _ st]
  have denseNear : x ∈ closure (ball x 1 ∩ U) := by
    exact dense.open_subset_closure_inter isOpen_ball (mem_ball_self zero_lt_one)
  refine solitonModel_first_moment_on_closure A s t st (ball x 1 ∩ U) _ ?_ x denseNear
  intro z hz
  obtain ⟨c,ref,path,chart⟩ := lifts z hz.2
  have near : dist x z ≤ 1 := by simpa only [dist_comm] using (mem_ball.mp hz.1).le
  have linear : M + dist o z ≤ w := by
    dsimp only [w]
    linarith only [dist_triangle o x z, near]
  have square : (M + dist o z)^2 ≤ w^2 := pow_le_pow_left₀ (by positivity) linear 2
  refine closedSoliton_all_time_drift_of_good_time_pairs A null D z ?_ s t st sb tb
  intro l r lr lb rb lg rg
  rcases lt_or_eq_of_le lr with ord | eq
  · have rb' : (r : ℝ) ∈ J := ⟨(by norm_num : (-3 : ℝ) ≤ -2).trans rb.1,rb.2⟩
    obtain ⟨i,p,ht,pole,idt⟩ := chart r rb'
    obtain ⟨j,y,hs,early,ids⟩ := chart l lb
    have one : (-1 : ℝ) ∈ J := by norm_num [J]
    have conserve := P.physical_characteristic_potential_equal_on_connected_set htimes σ W hε
      good hb hσ c isPreconnected_Icc path rb' one
    have cap : -Real.log (v (c r).val) - n / 2 * Real.log (4 * Real.pi * (0 - r)) - W ≤ w^2 := by
      change -Real.log (v (c r).val) - n / 2 * Real.log (4 * Real.pi * (0 - r)) - W =
        -Real.log (v (c (-1)).val) - n / 2 * Real.log (4 * Real.pi * (0 - (-1))) - W at conserve
      simp only [sub_neg_eq_add,zero_add,mul_one] at conserve
      linarith only [ref,conserve,square]
    have sub : Icc (l : ℝ) (r : ℝ) ⊆ J := Icc_subset_Icc lb.1 rb'.2
    have covered (q : ℝ) (hq : q ∈ Icc (l : ℝ) (r : ℝ)) :
        ∃ m, ∃ z : (K m).lim.Carrier, ∃ hz : q ∈ interior (K m).lim.times,
          (c q).val = (K m).lim.toSpaceTime (z,⟨q,interior_subset hz⟩) := by
      have inJ := sub hq
      have neg : q < 0 := inJ.2.trans_lt (by norm_num)
      let u : ↥(Q.times ∩ Iio (0 : ℝ)) := ⟨q,full.ge (mem_Iic.mpr neg.le),neg⟩
      obtain ⟨m,z,hz,rep,_⟩ := chart u inJ
      exact ⟨m,z,hz,rep⟩
    have bound := drift K i j (pairs i) (timewise i) (timewise j) p y l r ord ht hs lg rg
      c pole early (fun q hq => path q (sub hq)) covered
    let f := -Real.log (v (c r).val) - n / 2 * Real.log (4 * Real.pi * (0 - r)) - W
    have age : (1/2 : ℝ) ≤ 0 - (r : ℝ) := by linarith only [rb.2]
    have gap : (r : ℝ) - l ≤ 3 := by linarith only [lb.1,rb.2]
    have ratio : f / (0 - (r : ℝ)) ≤ 2 * w^2 := by
      apply (div_le_iff₀ (by linarith only [age])).mpr
      apply le_trans (show f ≤ w^2 from cap)
      nlinarith only [mul_le_mul_of_nonneg_right age (sq_nonneg w)]
    have cost : max 0 (f / (0 - (r : ℝ)) * ((r : ℝ) - l) / 3) ≤ 2 * w^2 := by
      apply max_le (by positivity)
      have mul := (mul_le_mul_of_nonneg_right ratio (sub_nonneg.mpr lr)).trans
        (mul_le_mul_of_nonneg_left gap (show 0 ≤ 2 * w^2 by positivity))
      linarith only [mul]
    have root : Real.sqrt (64 * (B + max 0 (f / (0 - (r : ℝ)) * ((r : ℝ) - l) / 3))) ≤ d := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨dp,?_⟩
      dsimp only [d]
      nlinarith only [cost, Real.sq_sqrt Bpos, sq_nonneg w, mul_nonneg (Real.sqrt_nonneg B) wpos]
    rw [← idt,← ids,← conversion _ _ lr]
    exact bound.trans (ENNReal.ofReal_mono (mul_le_mul_of_nonneg_right root (Real.sqrt_nonneg _)))
  · subst r
    rw [(tangentNegativeFlow Q).kernel_refl,ProbabilityTheory.Kernel.id_apply]
    simp

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
