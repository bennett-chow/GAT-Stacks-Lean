/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Statements.Section09

/-!
# Section 9, New Estimate 1: fixed-slice heat test chain on the slow branch

This module builds the decoupled proof chain for Section 9 of
`paper/generic-type-i.tex` (lines 4646--9063), on the statement layer
`GenericTypeI/Statements/Section09.lean` of snapshot `s19-7dbfce7`.

The chain has two clearly separated layers.

* **L2 (geometric construction layer).**  The material collar of the manuscript's
  `thm:slow-fixed-test` is constructed from the upstream Section 9 statement
  `LemSlowGoodSliceStatement` (late comparison charts with their Gaussian kernel
  convergence) together with the faithfully patched neck-region statement
  `LemSlowNeckRegionStatementFixed` (the frozen `LemSlowNeckRegionStatement` has no
  `zeta`-smallness hypothesis; see the docstring there) and one explicit cutoff input
  `Sec09GoodSliceCutoff` (the cutoff mass and heat-duality defect on the late chart,
  manuscript lines 8840--8925).  This produces `Sec09SlowCollarCutoffExists`.

* **L1 (analytic separation layer).**  From `Sec09SlowCollarCutoffExists` and the
  forward-heat-density input `Sec09ForwardHeatDensityProp` the semigroup identities for
  the conjugate heat kernel and of the terminal kernel measure prove the fixed-slice
  heat test `HasFixedSliceTypeITest`; hence `thmSlowFixedTest_of` proves
  `ThmSlowFixedTestStatement`.  The slow conjunct uses
  `slowEntropyLaw_hasTwoSidedCubicEntropy`; the two-sided conjunct is the direct
  implication.

The corollary `corNonrapidFixedTest_of` is proved from the analogous non-rapid collar
input `Sec09NonrapidCollarCutoffExists` and the same heat-density input; its second
conjunct (a Type II blow-up sequence forces rapid entropy decay) is proved
unconditionally by `rapidEntropyDecay_of_fixedSliceTypeITest`.

The explicit hypotheses of the file are the upstream statement `LemSlowGoodSliceStatement`,
the patched neck statement `LemSlowNeckRegionStatementFixed`, the cutoff input
`Sec09GoodSliceCutoff`, the two-sided collar input `Sec09TwoSidedCollarCutoffExists`, the
non-rapid collar input `Sec09NonrapidCollarCutoffExists`, and the analytic input
`Sec09ForwardHeatDensityProp`.  Everything else is proved here; no proof placeholders, new
assumptions, nonstandard decision procedures, or option overrides occur.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Topology
open DifferentialGeometry.SpaceOfMetrics
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness

universe u

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [BoundarylessManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M]

local instance slowFixedTestCloseLocalInst1 : MeasurableSpace M := borel M
local instance slowFixedTestCloseLocalInst2 : BorelSpace M := ⟨rfl⟩

/-! ## 1. Semigroup heat duality and the fixed-slice heat test -/

/-! ## 7. Semigroup heat duality, fixed-slice test, and `thm:slow-fixed-test` -/

/-- The slow entropy law implies the two-sided cubic entropy bound used in `thm:slow-fixed-test`
(manuscript lines 8588--8590). -/
theorem slowEntropyLaw_hasTwoSidedCubicEntropy
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M} {T : ℝ}
    {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel F.S K}
    (h : SlowEntropyLaw (F := F) (K := K) z) :
    HasTwoSidedCubicEntropy (F := F) (K := K) z := by
  obtain ⟨C, hC⟩ := h.1 (1 / 2) (by norm_num)
  have hlim : Tendsto (fun s : ℝ => C * s ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)))
  have hsmall : ∀ᶠ s : ℝ in atTop, C * s ^ (-(1 / 2) : ℝ) < 1 / 12 :=
    (tendsto_order.1 hlim).2 (1 / 12) (by norm_num)
  have hsmall2 : ∀ᶠ s : ℝ in atTop, C * s ^ (-(1 / 2) : ℝ) < 1 / 6 :=
    (tendsto_order.1 hlim).2 (1 / 6) (by norm_num)
  have hpos : ∀ᶠ s : ℝ in atTop, 0 < s := eventually_gt_atTop 0
  have hlow_event : ∀ᶠ s : ℝ in atTop,
      (1 / 12 : ℝ) ≤ s ^ 3 * entropyDeficit (S := F.S) (K := K) z s := by
    filter_upwards [hC, hsmall, hpos] with s hs hsmall_s hs_pos
    have hs' : |entropyDeficit (S := F.S) (K := K) z s - 1 / (6 * s ^ 3)| ≤
        C * s ^ (-(7 / 2) : ℝ) := by
      rw [show (-4 + 1 / 2 : ℝ) = -(7 / 2) by norm_num] at hs; exact hs
    have h1 : -(C * s ^ (-(7 / 2) : ℝ)) ≤
        entropyDeficit (S := F.S) (K := K) z s - 1 / (6 * s ^ 3) := (abs_le.mp hs').1
    have hs3 : 0 ≤ s ^ 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1 hs3
    have hpow : s ^ 3 * s ^ (-(7 / 2) : ℝ) = s ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_natCast s 3, ← Real.rpow_add hs_pos]; congr 1; norm_num
    have hid1 : s ^ 3 * (1 / (6 * s ^ 3)) = (1 / 6 : ℝ) := by
      field_simp [pow_ne_zero 3 hs_pos.ne']
    have hid2 : s ^ 3 * (C * s ^ (-(7 / 2) : ℝ)) = C * s ^ (-(1 / 2) : ℝ) := by
      calc s ^ 3 * (C * s ^ (-(7 / 2) : ℝ)) = C * (s ^ 3 * s ^ (-(7 / 2) : ℝ)) := by ring
        _ = C * s ^ (-(1 / 2) : ℝ) := by rw [hpow]
    have hmul' : -(C * s ^ (-(1 / 2) : ℝ)) ≤
        s ^ 3 * entropyDeficit (S := F.S) (K := K) z s - 1 / 6 := by
      calc -(C * s ^ (-(1 / 2) : ℝ)) = s ^ 3 * (-(C * s ^ (-(7 / 2) : ℝ))) := by rw [← hid2]; ring
        _ ≤ s ^ 3 * (entropyDeficit (S := F.S) (K := K) z s - 1 / (6 * s ^ 3)) := hmul
        _ = s ^ 3 * entropyDeficit (S := F.S) (K := K) z s - 1 / 6 := by rw [mul_sub, hid1]
    linarith
  have hup_event : ∀ᶠ s : ℝ in atTop,
      s ^ 3 * entropyDeficit (S := F.S) (K := K) z s ≤ (1 / 3 : ℝ) := by
    filter_upwards [hC, hsmall2, hpos] with s hs hsmall_s hs_pos
    have hs' : |entropyDeficit (S := F.S) (K := K) z s - 1 / (6 * s ^ 3)| ≤
        C * s ^ (-(7 / 2) : ℝ) := by
      rw [show (-4 + 1 / 2 : ℝ) = -(7 / 2) by norm_num] at hs; exact hs
    have h1 : entropyDeficit (S := F.S) (K := K) z s - 1 / (6 * s ^ 3) ≤
        C * s ^ (-(7 / 2) : ℝ) := (abs_le.mp hs').2
    have hs3 : 0 ≤ s ^ 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1 hs3
    have hpow : s ^ 3 * s ^ (-(7 / 2) : ℝ) = s ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_natCast s 3, ← Real.rpow_add hs_pos]; congr 1; norm_num
    have hid1 : s ^ 3 * (1 / (6 * s ^ 3)) = (1 / 6 : ℝ) := by
      field_simp [pow_ne_zero 3 hs_pos.ne']
    have hid2 : s ^ 3 * (C * s ^ (-(7 / 2) : ℝ)) = C * s ^ (-(1 / 2) : ℝ) := by
      calc s ^ 3 * (C * s ^ (-(7 / 2) : ℝ)) = C * (s ^ 3 * s ^ (-(7 / 2) : ℝ)) := by ring
        _ = C * s ^ (-(1 / 2) : ℝ) := by rw [hpow]
    have hmul' : s ^ 3 * entropyDeficit (S := F.S) (K := K) z s - 1 / 6 ≤
        C * s ^ (-(1 / 2) : ℝ) := by
      linarith [hmul, hid1, hid2,
        show s ^ 3 * (entropyDeficit (S := F.S) (K := K) z s - 1 / (6 * s ^ 3)) =
          s ^ 3 * entropyDeficit (S := F.S) (K := K) z s - s ^ 3 * (1 / (6 * s ^ 3)) by ring]
    linarith
  refine ⟨1 / 12, 1 / 3, by norm_num, ?_, ?_⟩
  · have hcob : IsCoboundedUnder (fun x1 x2 : ℝ => x2 ≤ x1) atTop
        (fun s : ℝ => s ^ 3 * entropyDeficit (S := F.S) (K := K) z s) :=
      isCoboundedUnder_ge_of_eventually_le atTop hup_event
    have hbdd : IsBoundedUnder (fun x1 x2 : ℝ => x2 ≤ x1) atTop
        (fun s : ℝ => s ^ 3 * entropyDeficit (S := F.S) (K := K) z s) :=
      isBoundedUnder_of_eventually_ge hlow_event
    refine (Filter.le_liminf_iff hcob hbdd).2 ?_
    intro y hy
    filter_upwards [hlow_event] with s hs; linarith
  · have hcob : IsCoboundedUnder (fun x1 x2 : ℝ => x1 ≤ x2) atTop
        (fun s : ℝ => s ^ 3 * entropyDeficit (S := F.S) (K := K) z s) :=
      isCoboundedUnder_le_of_eventually_le atTop hlow_event
    have hbdd : IsBoundedUnder (fun x1 x2 : ℝ => x1 ≤ x2) atTop
        (fun s : ℝ => s ^ 3 * entropyDeficit (S := F.S) (K := K) z s) :=
      isBoundedUnder_of_eventually_le hup_event
    refine (Filter.limsup_le_iff hcob hbdd).2 ?_
    intro y hy
    filter_upwards [hup_event] with s hs; linarith

omit [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ M] [CompactSpace M]
  [ConnectedSpace M] [BoundarylessManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M] in
/-- A separately continuous function `f : M × M → ℝ` on a compact smooth manifold is jointly
Borel measurable. Used for the conjugate heat kernel at the initial slice `u = 0`. -/
theorem measurable_of_separately_continuous
    {f : M → M → ℝ}
    (hf1 : ∀ y : M, Continuous (fun x => f x y))
    (hf2 : ∀ x : M, Continuous (fun y => f x y)) :
    Measurable (fun p : M × M => f p.1 p.2) := by
  by_cases hne : Nonempty M
  · classical
    have : Nonempty M := hne
    have : SecondCountableTopology M :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
    have : TopologicalSpace.MetrizableSpace M :=
      Manifold.metrizableSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M
    let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
    have : TopologicalSpace.SeparableSpace M :=
      TopologicalSpace.SecondCountableTopology.to_separableSpace
    obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq M
    let rad : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
    have hrad_pos : ∀ n : ℕ, 0 < rad n := fun n => by positivity
    have hex : ∀ (n : ℕ) (x : M), ∃ k : ℕ, x ∈ Metric.ball (q k) (rad n) := by
      intro n x
      obtain ⟨y, hy⟩ := Metric.mem_closure_iff.mp (hq.closure_eq ▸ Set.mem_univ x) (rad n)
        (hrad_pos n)
      obtain ⟨k, rfl⟩ := hy.1
      exact ⟨k, by simpa [Metric.mem_ball, dist_comm] using hy.2⟩
    let idx : ℕ → M → ℕ := fun n x => Nat.find (hex n x)
    have hidx_meas : ∀ n k : ℕ, MeasurableSet {x : M | idx n x = k} := by
      intro n k
      have hset : {x : M | idx n x = k} =
          Metric.ball (q k) (rad n) ∩
            ⋂ j ∈ Finset.range k, (Metric.ball (q j) (rad n))ᶜ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, idx]
        constructor
        · intro h
          refine ⟨?_, fun j hj => ?_⟩
          · rw [← h]; exact Nat.find_spec (hex n x)
          · intro hmem
            have := Nat.find_min' (hex n x) hmem
            have hjlt : j < k := Finset.mem_range.mp hj
            omega
        · rintro ⟨hk, hj⟩
          refine le_antisymm (Nat.find_min' (hex n x) hk) ?_
          by_contra hlt
          push Not at hlt
          exact hj (Nat.find (hex n x)) (Finset.mem_range.mpr hlt) (Nat.find_spec (hex n x))
      rw [hset]
      refine MeasurableSet.inter (Metric.isOpen_ball.measurableSet) ?_
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (Metric.isOpen_ball.measurableSet).compl
    let approx : ℕ → M × M → ℝ := fun n p => f (q (idx n p.1)) p.2
    have happrox_meas : ∀ n : ℕ, Measurable (approx n) := by
      intro n s hs
      have hpre : approx n ⁻¹' s =
          ⋃ k : ℕ, {x : M | idx n x = k} ×ˢ {y : M | f (q k) y ∈ s} := by
        ext ⟨x, y⟩
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq, approx]
        constructor
        · intro h
          exact ⟨idx n x, rfl, h⟩
        · rintro ⟨k, hk, hmem⟩
          rw [hk]
          exact hmem
      rw [hpre]
      exact MeasurableSet.iUnion fun k =>
        (hidx_meas n k).prod ((hf2 (q k)).measurable hs)
    have happrox_tendsto : ∀ p : M × M, Tendsto (fun n => approx n p) atTop (𝓝 (f p.1 p.2)) := by
      intro ⟨x, y⟩
      have hq_tendsto : Tendsto (fun n => q (idx n x)) atTop (𝓝 x) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn => ?_⟩
        have hball : x ∈ Metric.ball (q (idx n x)) (rad n) := Nat.find_spec (hex n x)
        have hdist : dist (q (idx n x)) x < rad n := by
          simpa [Metric.mem_ball, dist_comm] using hball
        have hrad_le : rad n ≤ 1 / ((N : ℝ) + 1) := by
          dsimp [rad]
          rw [one_div]
          gcongr
        exact lt_of_lt_of_le hdist (lt_of_le_of_lt hrad_le hN).le
      exact (hf1 y).continuousAt.tendsto.comp hq_tendsto
    exact measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr happrox_tendsto)
  · rw [not_nonempty_iff] at hne
    intro s _
    rw [Set.eq_empty_of_isEmpty (_ ⁻¹' s)]
    exact MeasurableSet.empty

omit [ConnectedSpace M] in
/-- Unconditional semigroup duality for a regular pole's conjugate heat kernel measure
(`0 ≤ u < vstar < t < T`):
`∫ z, ψ z dν_{p,t;u} = ∫ y, heatPropagate F.S K u vstar ψ y dν_{p,t;vstar}`. -/
theorem integral_heatPropagate_conjHeatKernelMeasure
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M} {T : ℝ}
    {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ}
    (hK : IsClosedRicciFlowHeatKernel (S := F.S) (K := K))
    {p : M} {u vstar t : ℝ}
    (hu0 : 0 ≤ u) (huv : u < vstar) (hvt : vstar < t) (htT : t < T)
    (ψ : M → ℝ) (hψ : Continuous ψ) :
    (∫ z, ψ z ∂conjHeatKernelMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t u) =
      ∫ y, heatPropagate (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K u vstar ψ y
        ∂conjHeatKernelMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t vstar := by
  have hu_car : u ∈ (RealTimeInterval.closedOpen 0 T F.time_pos).carrier := ⟨hu0, by linarith⟩
  have hv_car : vstar ∈ (RealTimeInterval.closedOpen 0 T F.time_pos).carrier :=
    ⟨le_trans hu0 huv.le, by linarith⟩
  have ht_car : t ∈ (RealTimeInterval.closedOpen 0 T F.time_pos).carrier :=
    ⟨le_trans (le_trans hu0 huv.le) hvt.le, htT⟩
  have hKptv_cont : Continuous (fun y => K p t y vstar) :=
    (hK.2.2.1.sliceSmooth_right p t ht_car vstar hv_car hvt).continuous
  have hKptv_nn : ∀ y, 0 ≤ K p t y vstar :=
    fun y => (hK.2.2.2.2.1 p t ht_car y vstar hv_car hvt).le
  have hKptu_cont : Continuous (fun z => K p t z u) :=
    (hK.2.2.1.sliceSmooth_right p t ht_car u hu_car (lt_trans huv hvt)).continuous
  have hKptu_nn : ∀ z, 0 ≤ K p t z u :=
    fun z => (hK.2.2.2.2.1 p t ht_car z u hu_car (lt_trans huv hvt)).le
  rw [integral_conjHeatKernelMeasure_of_lt F.S K (lt_trans huv hvt) hKptu_cont hKptu_nn]
  rw [integral_conjHeatKernelMeasure_of_lt F.S K hvt hKptv_cont hKptv_nn]
  let μu := riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
    (F.S.base.metric u)
  let μv := riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
    (F.S.base.metric vstar)
  have hfin_u : IsFiniteMeasure μu := by
    have : IsFiniteMeasureOnCompacts μu :=
      riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (F.S.base.metric u)
    exact ⟨isCompact_univ.measure_lt_top⟩
  have hfin_v : IsFiniteMeasure μv := by
    have : IsFiniteMeasureOnCompacts μv :=
      riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (F.S.base.metric vstar)
    exact ⟨isCompact_univ.measure_lt_top⟩
  have h_hp : ∀ y : M, heatPropagate (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K u vstar ψ y =
      ∫ z, ψ z * K y vstar z u ∂μu := by
    intro y
    unfold heatPropagate
    exact integral_conjHeatKernelMeasure_of_lt F.S K huv
      (hK.2.2.1.sliceSmooth_right y vstar hv_car u hu_car huv).continuous
      (fun z => (hK.2.2.2.2.1 y vstar hv_car z u hu_car huv).le) ψ
  simp_rw [h_hp, ← integral_mul_const]
  have hsemi : ∀ z : M, K p t z u = ∫ y, K p t y vstar * K y vstar z u ∂μv :=
    fun z => hK.2.2.2.2.2.2 p t ht_car z u hu_car vstar hv_car huv hvt
  have hLHS_eq :
      (∫ z, ψ z * K p t z u ∂μu) =
        ∫ z, (∫ y, (ψ z * K y vstar z u) * K p t y vstar ∂μv) ∂μu := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp
    rw [hsemi z, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    ring
  rw [hLHS_eq]
  have hK_joint_meas : Measurable (fun q : M × M => K q.1 vstar q.2 u) :=
    measurable_of_separately_continuous
      (fun z => (hK.2.2.1.sliceSmooth_left z u hu_car vstar hv_car huv).continuous)
      (fun y => (hK.2.2.1.sliceSmooth_right y vstar hv_car u hu_car huv).continuous)
  have hF_meas : Measurable (fun q : M × M => (ψ q.2 * K q.1 vstar q.2 u) * K p t q.1 vstar) :=
    ((hψ.measurable.comp measurable_snd).mul hK_joint_meas).mul
      (hKptv_cont.measurable.comp measurable_fst)
  obtain ⟨Mψ, hMψ⟩ : ∃ Mψ : ℝ, 0 ≤ Mψ ∧ ∀ z : M, |ψ z| ≤ Mψ := by
    by_cases hne : Nonempty M
    · obtain ⟨z0, _, hz0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        hψ.abs.continuousOn
      exact ⟨|ψ z0|, abs_nonneg _, fun z => hz0 (Set.mem_univ z)⟩
    · rw [not_nonempty_iff] at hne
      exact ⟨0, le_rfl, fun z => (hne.false z).elim⟩
  obtain ⟨MK, hMK⟩ : ∃ MK : ℝ, 0 ≤ MK ∧ ∀ y : M, K p t y vstar ≤ MK := by
    by_cases hne : Nonempty M
    · obtain ⟨y0, _, hy0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        hKptv_cont.continuousOn
      exact ⟨K p t y0 vstar, hKptv_nn y0, fun y => hy0 (Set.mem_univ y)⟩
    · rw [not_nonempty_iff] at hne
      exact ⟨0, le_rfl, fun y => (hne.false y).elim⟩
  have hK_nn : ∀ y z : M, 0 ≤ K y vstar z u :=
    fun y z => (hK.2.2.2.2.1 y vstar hv_car z u hu_car huv).le
  have hint_prod : Integrable
      (Function.uncurry fun z y : M => (ψ z * K y vstar z u) * K p t y vstar)
      (μu.prod μv) := by
    refine ⟨?_, ?_⟩
    · exact (((hψ.measurable.comp measurable_fst).mul
        (hK_joint_meas.comp (measurable_snd.prodMk measurable_fst))).mul
        (hKptv_cont.measurable.comp measurable_snd)).aestronglyMeasurable
    · have hbound : ∀ q : M × M,
          ‖(ψ q.1 * K q.2 vstar q.1 u) * K p t q.2 vstar‖ₑ ≤
            ENNReal.ofReal (Mψ * MK) * ENNReal.ofReal (K q.2 vstar q.1 u) := by
        intro ⟨z, y⟩
        rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_mul,
          abs_of_nonneg (hK_nn y z), abs_of_nonneg (hKptv_nn y)]
        rw [← ENNReal.ofReal_mul (mul_nonneg hMψ.1 hMK.1)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : |ψ z| * K y vstar z u ≤ Mψ * K y vstar z u :=
          mul_le_mul_of_nonneg_right (hMψ.2 z) (hK_nn y z)
        have h2 : |ψ z| * K y vstar z u * K p t y vstar ≤
            (Mψ * K y vstar z u) * MK :=
          mul_le_mul h1 (hMK.2 y) (hKptv_nn y) (mul_nonneg hMψ.1 (hK_nn y z))
        linarith
      have hlin_swap :
          (∫⁻ q : M × M, ENNReal.ofReal (K q.2 vstar q.1 u) ∂(μu.prod μv)) =
            ∫⁻ y, (∫⁻ z, ENNReal.ofReal (K y vstar z u) ∂μu) ∂μv := by
        rw [lintegral_prod_symm (fun q : M × M => ENNReal.ofReal (K q.2 vstar q.1 u))
          (ENNReal.measurable_ofReal.comp
            (hK_joint_meas.comp (measurable_snd.prodMk measurable_fst))).aemeasurable]
      have hinner_one : ∀ y : M,
          (∫⁻ z, ENNReal.ofReal (K y vstar z u) ∂μu) = 1 := by
        intro y
        have hcont_y : Continuous (fun z => K y vstar z u) :=
          (hK.2.2.1.sliceSmooth_right y vstar hv_car u hu_car huv).continuous
        have hint_y : Integrable (fun z => K y vstar z u) μu :=
          hcont_y.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_y
          (Filter.Eventually.of_forall (hK_nn y))]
        rw [hK.2.2.2.2.2.1 y vstar hv_car u hu_car huv, ENNReal.ofReal_one]
      have hfin_K : (∫⁻ q : M × M, ENNReal.ofReal (K q.2 vstar q.1 u) ∂(μu.prod μv)) < ⊤ := by
        rw [hlin_swap]
        simp_rw [hinner_one]
        simp
      calc (∫⁻ q : M × M, ‖(ψ q.1 * K q.2 vstar q.1 u) * K p t q.2 vstar‖ₑ ∂(μu.prod μv))
          ≤ ∫⁻ q : M × M,
              ENNReal.ofReal (Mψ * MK) * ENNReal.ofReal (K q.2 vstar q.1 u) ∂(μu.prod μv) :=
            lintegral_mono hbound
        _ = ENNReal.ofReal (Mψ * MK) *
              ∫⁻ q : M × M, ENNReal.ofReal (K q.2 vstar q.1 u) ∂(μu.prod μv) :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
              (hK_joint_meas.comp (measurable_snd.prodMk measurable_fst)))
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_K
  rw [integral_integral_swap hint_prod]

/-- Unconditional semigroup duality for a terminal kernel `z` (`0 ≤ u < vstar < T`):
`∫ y, ψ y dν_{z;u} = ∫ x, heatPropagate F.S K u vstar ψ x dν_{z;vstar}`. -/
theorem integral_heatPropagate_terminalKernel
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M} {T : ℝ}
    {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ}
    (hK : IsClosedRicciFlowHeatKernel (S := F.S) (K := K))
    (z : TerminalKernel F.S K) {u vstar : ℝ}
    (hu0 : 0 ≤ u) (huv : u < vstar) (hvT : vstar < T)
    (ψ : M → ℝ) (hψ : Continuous ψ) :
    (∫ y, ψ y ∂(z.measureVal u : Measure M)) =
      ∫ x, heatPropagate (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K u vstar ψ x
        ∂(z.measureVal vstar : Measure M) := by
  have hu_mem : u ∈ Set.Ico 0 T := ⟨hu0, by linarith⟩
  have hv_mem : vstar ∈ Set.Ico 0 T := ⟨le_trans hu0 huv.le, hvT⟩
  have hu_car : u ∈ (RealTimeInterval.closedOpen 0 T F.time_pos).carrier := hu_mem
  have hv_car : vstar ∈ (RealTimeInterval.closedOpen 0 T F.time_pos).carrier := hv_mem
  rw [z.measureVal_of_mem hu_mem, z.measureVal_of_mem hv_mem]
  have hcompat := z.isConjHeatProbFlow.compatible vstar hv_mem u hu_mem huv
  simp only [hu_mem, hv_mem, ↓reduceDIte] at hcompat
  rw [hcompat]
  let ν : M → Measure M := fun x =>
    conjHeatKernelMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K x vstar u
  let μv : Measure M := (z.measure ⟨vstar, hv_mem⟩ : Measure M)
  have hK_joint_meas : Measurable (fun q : M × M => K q.1 vstar q.2 u) :=
    measurable_of_separately_continuous
      (fun y => (hK.2.2.1.sliceSmooth_left y u hu_car vstar hv_car huv).continuous)
      (fun x => (hK.2.2.1.sliceSmooth_right x vstar hv_car u hu_car huv).continuous)
  have hν_meas : Measurable ν :=
    measurable_conjHeatKernelMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K vstar u
      hK_joint_meas
  have hν_prob : ∀ x : M, IsProbabilityMeasure (ν x) := fun x =>
    isProbabilityMeasure_conjHeatKernelMeasure_of_closed (S := F.S) (K := K) hK hv_mem hu_mem
      huv.le
  obtain ⟨Mψ, hMψ⟩ : ∃ Mψ : ℝ, 0 ≤ Mψ ∧ ∀ y : M, |ψ y| ≤ Mψ := by
    by_cases hne : Nonempty M
    · obtain ⟨y0, _, hy0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        hψ.abs.continuousOn
      exact ⟨|ψ y0|, abs_nonneg _, fun y => hy0 (Set.mem_univ y)⟩
    · rw [not_nonempty_iff] at hne
      exact ⟨0, le_rfl, fun y => (hne.false y).elim⟩
  -- Shift `ψ` by `+ Mψ` so the integrand is nonnegative, then use `Measure.lintegral_bind`.
  let φ : M → ℝ := fun y => ψ y + Mψ
  have hφ_cont : Continuous φ := hψ.add continuous_const
  have hφ_nn : ∀ y : M, 0 ≤ φ y := fun y => by
    have := neg_abs_le (ψ y)
    dsimp [φ]
    linarith [hMψ.2 y]
  have : IsProbabilityMeasure (conjHeatPropagate F.S K u vstar μv) :=
    isProbabilityMeasure_conjHeatPropagate F.S K u vstar μv hK_joint_meas hν_prob
  have hint_bind : Integrable φ (conjHeatPropagate F.S K u vstar μv) :=
    Integrable.of_bound hφ_cont.aestronglyMeasurable (2 * Mψ)
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn y)]
        dsimp [φ]; linarith [le_abs_self (ψ y), hMψ.2 y])
  have h_lhs : (∫ y, φ y ∂conjHeatPropagate F.S K u vstar μv) =
      (∫⁻ y, ENNReal.ofReal (φ y) ∂conjHeatPropagate F.S K u vstar μv).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hφ_nn)
      hφ_cont.aestronglyMeasurable
  have hlin : (∫⁻ y, ENNReal.ofReal (φ y) ∂conjHeatPropagate F.S K u vstar μv) =
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal (φ y) ∂ν x) ∂μv :=
    Measure.lintegral_bind hν_meas.aemeasurable
      (ENNReal.measurable_ofReal.comp hφ_cont.measurable).aemeasurable
  have hinner_eq : ∀ x : M,
      (∫⁻ y, ENNReal.ofReal (φ y) ∂ν x) = ENNReal.ofReal (∫ y, φ y ∂ν x) := by
    intro x
    have hint_x : Integrable φ (ν x) :=
      Integrable.of_bound hφ_cont.aestronglyMeasurable (2 * Mψ)
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn y)]
          dsimp [φ]; linarith [le_abs_self (ψ y), hMψ.2 y])
    exact (ofReal_integral_eq_lintegral_ofReal hint_x (Filter.Eventually.of_forall hφ_nn)).symm
  have h_outer_int : Integrable (fun x => ∫ y, φ y ∂ν x) μv := by
    have h_meas_int : Measurable (fun x => ∫ y, φ y ∂ν x) := by
      have h_lin : (fun x => (∫⁻ y, ENNReal.ofReal (φ y) ∂ν x).toReal) =
          fun x => ∫ y, φ y ∂ν x := by
        funext x
        rw [hinner_eq x, ENNReal.toReal_ofReal (integral_nonneg hφ_nn)]
      rw [← h_lin]
      exact ((Measure.measurable_lintegral
        (ENNReal.measurable_ofReal.comp hφ_cont.measurable)).comp hν_meas).ennreal_toReal
    refine Integrable.of_bound h_meas_int.aestronglyMeasurable (2 * Mψ)
      (Filter.Eventually.of_forall fun x => ?_)
    have hle : ∫ y, φ y ∂ν x ≤ 2 * Mψ := by
      have h1 : ∫ y, φ y ∂ν x ≤ ∫ _y, 2 * Mψ ∂ν x :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall hφ_nn) (integrable_const _)
          (Filter.Eventually.of_forall fun y => by dsimp [φ]; linarith [le_abs_self (ψ y), hMψ.2 y])
      simpa using h1
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hφ_nn)]
    exact hle
  have h_rhs : (∫ x, (∫ y, φ y ∂ν x) ∂μv) =
      (∫⁻ x, ENNReal.ofReal (∫ y, φ y ∂ν x) ∂μv).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => integral_nonneg hφ_nn) h_outer_int.1
  have hφ_eq : (∫ y, φ y ∂conjHeatPropagate F.S K u vstar μv) = ∫ x, (∫ y, φ y ∂ν x) ∂μv := by
    rw [h_lhs, hlin]
    simp_rw [hinner_eq]
    rw [h_rhs]
  have hψ_int_bind : Integrable ψ (conjHeatPropagate F.S K u vstar μv) :=
    hψ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hψ_int_ν : ∀ x : M, Integrable ψ (ν x) :=
    fun x => hψ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_lhs_split : (∫ y, φ y ∂conjHeatPropagate F.S K u vstar μv) =
      (∫ y, ψ y ∂conjHeatPropagate F.S K u vstar μv) + Mψ := by
    dsimp [φ]
    rw [integral_add hψ_int_bind (integrable_const Mψ)]
    simp
  have h_rhs_split : (∫ x, (∫ y, φ y ∂ν x) ∂μv) =
      (∫ x, (∫ y, ψ y ∂ν x) ∂μv) + Mψ := by
    have hinner : ∀ x : M, (∫ y, φ y ∂ν x) = (∫ y, ψ y ∂ν x) + Mψ := by
      intro x; dsimp [φ]
      rw [integral_add (hψ_int_ν x) (integrable_const Mψ)]
      simp
    simp_rw [hinner]
    have hψ_outer_int : Integrable (fun x => ∫ y, ψ y ∂ν x) μv := by
      have hsub : (fun x => ∫ y, ψ y ∂ν x) = fun x => (∫ y, φ y ∂ν x) - Mψ := by
        funext x; linarith [hinner x]
      rw [hsub]
      exact h_outer_int.sub (integrable_const Mψ)
    rw [integral_add hψ_outer_int (integrable_const Mψ)]
    simp
  have hfin : (∫ y, ψ y ∂conjHeatPropagate F.S K u vstar μv) = ∫ x, (∫ y, ψ y ∂ν x) ∂μv := by
    linarith
  simpa [heatPropagate, ν] using hfin

/-- Unconditional fixed-slice heat-test separation theorem (`paper/generic-type-i.tex`, lines
8884--8925): given for every earlier slice `u ∈ [0, T)` a late time `vstar ∈ (u, T)`, a region
`N_M ⊆ M` with `(T - t) * |Rm|(p, t) ≤ C_neck` on `N_M × (vstar, T)`, a continuous cutoff
`0 ≤ χ ≤ 1` supported in `N_M`, heat-duality bound `|∫ χ dν_{p,t;vstar} - χ p| ≤ E < 1/4`,
terminal-kernel lower bound `∫ χ dν_{z;vstar} ≥ 1 - E`, and a smooth `ψ ∈ C^∞(M)` with
`‖heatPropagate F.S K u vstar ψ - χ‖_∞ < 1/4 - E`, `HasFixedSliceTypeITest F K z` holds
unconditionally. -/
theorem hasFixedSliceTypeITest_of_collar_heat_duality
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M} {T : ℝ}
    {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel F.S K}
    (hK : IsClosedRicciFlowHeatKernel (S := F.S) (K := K))
    (hcollar : ∀ u : ℝ, 0 ≤ u → u < T →
      ∃ (vstar : ℝ) (_ : u < vstar) (_ : vstar < T)
        (N_M : Set M) (Cneck : ℝ) (χ : M → ℝ) (E : ℝ)
        (ψ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), M; ℝ⟯),
        0 ≤ E ∧ E < 1 / 4 ∧
        (∀ p ∈ N_M, ∀ t : ℝ, t ∈ Set.Ioo vstar T → (T - t) * flowCurvatureNorm F t p ≤ Cneck) ∧
        Continuous χ ∧ (∀ x : M, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x : M, x ∉ N_M → χ x = 0) ∧
        (∀ p : M, ∀ t : ℝ, t ∈ Set.Ioo vstar T →
          |(∫ y, χ y ∂conjHeatKernelMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t vstar) -
            χ p| ≤ E) ∧
        (1 - E ≤ ∫ y, χ y ∂(z.measureVal vstar : Measure M)) ∧
        (∀ x : M, |heatPropagate (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K u vstar ψ x - χ x| <
          1 / 4 - E)) :
    HasFixedSliceTypeITest F K z := by
  intro u hu0 huT
  obtain ⟨vstar, huv, hvT, N_M, Cneck, χ, E, ψ, _hE0, hE4, hneck, hχ_cont, _hχ_rng, hχ_supp,
    hduality, hz_mass, happrox⟩ := hcollar u hu0 huT
  let η : ℝ := 1 / 4 - E
  have hη_pos : 0 < η := by dsimp [η]; linarith
  let δ : ℝ := 1 / 2
  refine ⟨ψ, δ, by norm_num, vstar, ⟨huv, hvT⟩, Cneck, ?_⟩
  intro p t ht hclose
  have hv_mem : vstar ∈ Set.Ico 0 T := ⟨le_trans hu0 huv.le, hvT⟩
  have ht_mem : t ∈ Set.Ico 0 T := ⟨le_trans (le_trans hu0 huv.le) ht.1.le, ht.2⟩
  have : IsProbabilityMeasure
      (conjHeatKernelMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t vstar) :=
    isProbabilityMeasure_conjHeatKernelMeasure_of_closed (S := F.S) (K := K) hK ht_mem hv_mem
      ht.1.le
  have : IsProbabilityMeasure (z.measureVal vstar : Measure M) := by
    rw [z.measureVal_of_mem hv_mem]; infer_instance
  let Pψ : M → ℝ := heatPropagate (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K u vstar ψ
  have hu_car : u ∈ (RealTimeInterval.closedOpen 0 T F.time_pos).carrier := ⟨hu0, by linarith⟩
  have hv_car : vstar ∈ (RealTimeInterval.closedOpen 0 T F.time_pos).carrier :=
    ⟨le_trans hu0 huv.le, hvT⟩
  have hPψ_meas : Measurable Pψ := by
    let μu := riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (F.S.base.metric u)
    have hfin_u : IsFiniteMeasure μu := by
      have : IsFiniteMeasureOnCompacts μu :=
        riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (F.S.base.metric u)
      exact ⟨isCompact_univ.measure_lt_top⟩
    have hK_joint_meas : Measurable (fun q : M × M => K q.1 vstar q.2 u) :=
      measurable_of_separately_continuous
        (fun y => (hK.2.2.1.sliceSmooth_left y u hu_car vstar hv_car huv).continuous)
        (fun x => (hK.2.2.1.sliceSmooth_right x vstar hv_car u hu_car huv).continuous)
    have hK_nn : ∀ x y : M, 0 ≤ K x vstar y u :=
      fun x y => (hK.2.2.2.2.1 x vstar hv_car y u hu_car huv).le
    obtain ⟨Mψ, hMψ⟩ : ∃ Mψ : ℝ, 0 ≤ Mψ ∧ ∀ y : M, |ψ y| ≤ Mψ := by
      by_cases hne : Nonempty M
      · obtain ⟨y0, _, hy0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
          ψ.2.continuous.abs.continuousOn
        exact ⟨|ψ y0|, abs_nonneg _, fun y => hy0 (Set.mem_univ y)⟩
      · rw [not_nonempty_iff] at hne
        exact ⟨0, le_rfl, fun y => (hne.false y).elim⟩
    have hPψ_eq : Pψ = fun x =>
        (∫⁻ y, ENNReal.ofReal ((ψ y + Mψ) * K x vstar y u) ∂μu).toReal - Mψ := by
      funext x
      have h1 : Pψ x = ∫ y, ψ y * K x vstar y u ∂μu :=
        integral_conjHeatKernelMeasure_of_lt F.S K huv
          (hK.2.2.1.sliceSmooth_right x vstar hv_car u hu_car huv).continuous
          (hK_nn x) ψ
      have hcontK : Continuous (fun y => K x vstar y u) :=
        (hK.2.2.1.sliceSmooth_right x vstar hv_car u hu_car huv).continuous
      have hint1 : Integrable (fun y => ψ y * K x vstar y u) μu :=
        (ψ.2.continuous.mul hcontK).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun y => Mψ * K x vstar y u) μu :=
        (continuous_const.mul hcontK).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h_add : ∫ y, (ψ y + Mψ) * K x vstar y u ∂μu =
          (∫ y, ψ y * K x vstar y u ∂μu) + Mψ := by
        have hmul_eq : (fun y => (ψ y + Mψ) * K x vstar y u) =
            fun y => ψ y * K x vstar y u + Mψ * K x vstar y u := by
          funext y; ring
        rw [hmul_eq, integral_add hint1 hint2, integral_const_mul,
          hK.2.2.2.2.2.1 x vstar hv_car u hu_car huv, mul_one]
      have hnn_f : ∀ y, 0 ≤ (ψ y + Mψ) * K x vstar y u := fun y =>
        mul_nonneg (by linarith [neg_abs_le (ψ y), hMψ.2 y]) (hK_nn x y)
      have h_lin := integral_eq_lintegral_of_nonneg_ae (μ := μu) (Filter.Eventually.of_forall hnn_f)
        ((ψ.2.continuous.add continuous_const).mul hcontK).aestronglyMeasurable
      linarith
    rw [hPψ_eq]
    have hmeas_g : Measurable
        (fun q : M × M => ENNReal.ofReal ((ψ q.2 + Mψ) * K q.1 vstar q.2 u)) :=
      ENNReal.measurable_ofReal.comp
        (((ψ.2.continuous.measurable.comp measurable_snd).add measurable_const).mul
          hK_joint_meas)
    exact (hmeas_g.lintegral_prod_right'.ennreal_toReal).sub measurable_const
  have hPψ_int : ∀ (μ : Measure M) [IsProbabilityMeasure μ], Integrable Pψ μ := by
    intro μ _
    refine Integrable.of_bound hPψ_meas.aestronglyMeasurable (1 + η)
      (Filter.Eventually.of_forall fun x => ?_)
    have h1 := abs_sub_lt_iff.mp (happrox x)
    have h2 := _hχ_rng x
    change |Pψ x| ≤ 1 + η
    dsimp [Pψ, η] at *
    rw [abs_le]
    constructor <;> linarith
  by_cases hpN : p ∈ N_M
  · exact hneck p hpN t ht
  · exfalso
    have hχp : χ p = 0 := hχ_supp p hpN
    have hp_heat := hduality p t ht
    rw [hχp, sub_zero] at hp_heat
    have hp_chi_le :
        ∫ y, χ y ∂conjHeatKernelMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t vstar ≤ E :=
      le_trans (le_abs_self _) hp_heat
    have h_p_u :
        (∫ y, ψ y ∂conjHeatKernelMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t u) =
          ∫ y, Pψ y ∂conjHeatKernelMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t vstar :=
      integral_heatPropagate_conjHeatKernelMeasure hK hu0 huv ht.1 ht.2 ψ ψ.2.continuous
    have h_z_u :
        (∫ y, ψ y ∂(z.measureVal u : Measure M)) =
          ∫ y, Pψ y ∂(z.measureVal vstar : Measure M) :=
      integral_heatPropagate_terminalKernel hK z hu0 huv hvT ψ ψ.2.continuous
    have h_p_diff :
        ∫ y, Pψ y ∂conjHeatKernelMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t vstar ≤
          (∫ y, χ y ∂conjHeatKernelMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t vstar) +
            η := by
      have hχ_int : Integrable χ
          (conjHeatKernelMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t vstar) :=
        hχ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hmono := integral_mono (hPψ_int _) (hχ_int.add (integrable_const η))
        (fun y => by
          have := (abs_lt.mp (happrox y)).2
          change Pψ y ≤ χ y + η
          dsimp [Pψ, η] at *
          linarith)
      simp only [Pi.add_apply] at hmono
      rw [integral_add hχ_int (integrable_const η), integral_const, smul_eq_mul,
        probReal_univ, one_mul] at hmono
      exact hmono
    have h_z_diff :
        (∫ y, χ y ∂(z.measureVal vstar : Measure M)) - η ≤
          ∫ y, Pψ y ∂(z.measureVal vstar : Measure M) := by
      have hχ_int : Integrable χ (z.measureVal vstar : Measure M) :=
        hχ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hmono := integral_mono (hχ_int.sub (integrable_const η)) (hPψ_int _)
        (fun y => by
          have := (abs_lt.mp (happrox y)).1
          change χ y - η ≤ Pψ y
          dsimp [Pψ, η] at *
          linarith)
      simp only [Pi.sub_apply] at hmono
      rw [integral_sub hχ_int (integrable_const η), integral_const, smul_eq_mul,
        probReal_univ, one_mul] at hmono
      exact hmono
    rw [h_p_u, h_z_u] at hclose
    have hlow : 1 - E - η ≤ ∫ y, Pψ y ∂(z.measureVal vstar : Measure M) := by linarith
    have hup :
        ∫ y, Pψ y ∂conjHeatKernelMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t vstar ≤
          E + η := by linarith
    have hgap : δ ≤
        (∫ y, Pψ y ∂(z.measureVal vstar : Measure M)) -
          (∫ y, Pψ y ∂conjHeatKernelMeasure
            (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t vstar) := by
      dsimp [δ, η] at *; linarith
    have hneg : -(
        (∫ y, Pψ y ∂conjHeatKernelMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t vstar) -
          (∫ y, Pψ y ∂(z.measureVal vstar : Measure M))) =
        (∫ y, Pψ y ∂(z.measureVal vstar : Measure M)) -
          (∫ y, Pψ y ∂conjHeatKernelMeasure
            (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t vstar) := by
      ring
    rw [← hneg] at hgap
    linarith [neg_le_abs (
      (∫ y, Pψ y ∂conjHeatKernelMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t vstar) -
        (∫ y, Pψ y ∂(z.measureVal vstar : Measure M)))]


/-- Smooth forward-heat approximation density on the closed manifold `(M, F)`
(`paper/generic-type-i.tex`, lines 8896--8910): for any regular slice `0 ≤ u < vstar < T`,
the forward heat propagator `heatPropagate F.S K u vstar` maps `C^∞(M)` densely into
`(C(M, ℝ), ‖·‖_∞)`. -/
def Sec09ForwardHeatDensityProp : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ),
    IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
    ∀ (u vstar : ℝ), 0 ≤ u → u < vstar → vstar < T →
    ∀ (χ : M → ℝ) (η : ℝ), Continuous χ → 0 < η →
      ∃ ψ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), M; ℝ⟯,
        ∀ x : M, |heatPropagate (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K u vstar ψ x - χ x| < η

/-- Combining `Sec09ForwardHeatDensityProp` with any explicit collar/cutoff data
`(vstar, N_M, Cneck, χ, E)` on every slice `u ∈ [0, T)` unconditionally produces
`HasFixedSliceTypeITest F K z` via `hasFixedSliceTypeITest_of_collar_heat_duality`.
(Constructing `(vstar, N_M, Cneck, χ, E)` itself remains an open geometric/collar blocker.) -/
theorem hasFixedSliceTypeITest_of_collar_and_heat_density
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M} {T : ℝ}
    {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel F.S K}
    (hK : IsClosedRicciFlowHeatKernel (S := F.S) (K := K))
    (hDense : Sec09ForwardHeatDensityProp (M := M))
    (hcollar : ∀ u : ℝ, 0 ≤ u → u < T →
      ∃ (vstar : ℝ) (_ : u < vstar) (_ : vstar < T)
        (N_M : Set M) (Cneck : ℝ) (χ : M → ℝ) (E : ℝ),
        0 ≤ E ∧ E < 1 / 4 ∧
        (∀ p ∈ N_M, ∀ t : ℝ, t ∈ Set.Ioo vstar T → (T - t) * flowCurvatureNorm F t p ≤ Cneck) ∧
        Continuous χ ∧ (∀ x : M, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x : M, x ∉ N_M → χ x = 0) ∧
        (∀ p : M, ∀ t : ℝ, t ∈ Set.Ioo vstar T →
          |(∫ y, χ y ∂conjHeatKernelMeasure
            (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t vstar) - χ p| ≤ E) ∧
        (1 - E ≤ ∫ y, χ y ∂(z.measureVal vstar : Measure M))) :
    HasFixedSliceTypeITest F K z := by
  refine hasFixedSliceTypeITest_of_collar_heat_duality hK ?_
  intro u hu0 huT
  obtain ⟨vstar, huv, hvT, N_M, Cneck, χ, E, hE0, hE4, hneck, hχc, hχr, hχs, hdu, hz⟩ :=
    hcollar u hu0 huT
  obtain ⟨ψ, hψ⟩ := hDense g0 T F K hK u vstar hu0 huv hvT χ (1 / 4 - E) hχc (by linarith)
  exact ⟨vstar, huv, hvT, N_M, Cneck, χ, E, ψ,
    hE0, hE4, hneck, hχc, hχr, hχs, hdu, hz, hψ⟩

/-- Open geometric late collar-protection and heat-duality cutoff construction for
`thm:slow-fixed-test` (`paper/generic-type-i.tex`, lines 8594--8895): under
`HasTwoSidedCubicEntropy z`, constructs for each slice `u ∈ [0, T)` a later slice `vstar`,
protected region `N_M` with uniform Type I curvature bound `Cneck`, continuous cutoff
`χ : M → [0, 1]` vanishing outside `N_M`, and late conjugate-heat duality defect `E < 1/4`
(omitting `ψ`, `heatPropagate`, `IsSlowBranch`, and `HasFixedSliceTypeITest`). -/
def Sec09TwoSidedCollarCutoffExists : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K),
    maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 < ⊤ →
    T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal →
    IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
    HasCylindricalTangent F K z →
    HasTwoSidedCubicEntropy (F := F) (K := K) z →
      ∀ u : ℝ, 0 ≤ u → u < T →
        ∃ (vstar : ℝ) (_ : u < vstar) (_ : vstar < T)
          (N_M : Set M) (Cneck : ℝ) (χ : M → ℝ) (E : ℝ),
          0 ≤ E ∧ E < 1 / 4 ∧
          (∀ p ∈ N_M, ∀ t : ℝ, t ∈ Set.Ioo vstar T → (T - t) * flowCurvatureNorm F t p ≤ Cneck) ∧
          Continuous χ ∧ (∀ x : M, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x : M, x ∉ N_M → χ x = 0) ∧
          (∀ p : M, ∀ t : ℝ, t ∈ Set.Ioo vstar T →
            |(∫ y, χ y ∂conjHeatKernelMeasure
              (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t vstar) - χ p| ≤ E) ∧
          (1 - E ≤ ∫ y, χ y ∂(z.measureVal vstar : Measure M))

/-- Conditional proof of `ThmSlowFixedTestStatement` (`thm:slow-fixed-test`), deriving the
`HasTwoSidedCubicEntropy → HasFixedSliceTypeITest` conjunct from
`hasFixedSliceTypeITest_of_collar_and_heat_density` (`Sec09SlowCollarCutoffExists` +
`Sec09ForwardHeatDensityProp`) and closing the `IsSlowBranch → HasFixedSliceTypeITest` conjunct
unconditionally via `slowEntropyLaw_hasTwoSidedCubicEntropy`. -/
theorem thmSlowFixedTest_of_collar
    (hCollar : Sec09TwoSidedCollarCutoffExists (M := M))
    (hDense : Sec09ForwardHeatDensityProp (M := M)) :
    ThmSlowFixedTestStatement (M := M) := by
  intro g0 T F K z hfin hT hK htan
  have hcubic : HasTwoSidedCubicEntropy (F := F) (K := K) z → HasFixedSliceTypeITest F K z := by
    intro htwo
    exact hasFixedSliceTypeITest_of_collar_and_heat_density hK hDense
      (hCollar g0 T F K z hfin hT hK htan htwo)
  refine ⟨fun hslow => hcubic (slowEntropyLaw_hasTwoSidedCubicEntropy hslow.1), hcubic⟩

/-- Unconditional second half of `cor:nonrapid-fixed-test`: once `HasFixedSliceTypeITest F K z`
holds, any spacetime sequence `(p i, t i) → z` with Type II curvature blowup yields
`RapidEntropyDecay F K z` (by contradiction using terminal-kernel measure convergence on the
slice test function at `u = 0`). -/
theorem rapidEntropyDecay_of_fixedSliceTypeITest
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M} {T : ℝ}
    {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel F.S K}
    (hK : IsClosedRicciFlowHeatKernel (S := F.S) (K := K))
    (hfixed : HasFixedSliceTypeITest F K z)
    (p : ℕ → M) (t : ℕ → ℝ) (ht : ∀ i, t i ∈ Set.Ico 0 T)
    (ht_lim : Tendsto t atTop (𝓝 T))
    (hblow : ∀ C : ℝ, ∀ᶠ i : ℕ in atTop,
      C < (T - t i) * flowCurvatureNorm F (t i) (p i))
    (hconv : Tendsto (fun i : ℕ => Sum.inl (p i, (⟨t i, ht i⟩ : Set.Ico 0 T)))
      atTop (𝓝 (Sum.inr z))) :
    RapidEntropyDecay (F := F) (K := K) z := by
  by_contra hnot
  obtain ⟨ψ, δ, hδ, tstar, htstar, C, htest⟩ := hfixed 0 le_rfl F.time_pos
  have h0_mem : (0 : ℝ) ∈ Set.Ico 0 T := ⟨le_rfl, F.time_pos⟩
  have hslice_conv :=
    (SpacetimeWithTerminalKernels.tendsto_regular_to_terminal_iff_of_closed
      (S := F.S) (K := K) hK z p t ht).1 hconv |>.2 0 h0_mem
  have hψ_tendsto :
      Tendsto (fun i => ∫ y, ψ y ∂conjHeatKernelMeasure
          (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K (p i) (t i) 0)
        atTop (𝓝 (∫ y, ψ y ∂(z.measureVal 0 : Measure M))) := by
    let φ : BoundedContinuousFunction M ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨ψ, ψ.2.continuous⟩
    have hbc := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hslice_conv) φ
    rw [z.measureVal_of_mem h0_mem]
    simpa [φ] using hbc
  have hev_close :
      ∀ᶠ i in atTop,
        |(∫ y, ψ y ∂conjHeatKernelMeasure
            (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K (p i) (t i) 0) -
          (∫ y, ψ y ∂(z.measureVal 0 : Measure M))| < δ :=
    Metric.tendsto_atTop.mp hψ_tendsto δ hδ |> fun ⟨N, hN⟩ =>
      Filter.eventually_atTop.mpr ⟨N, fun i hi => by
        simpa [Real.dist_eq] using hN i hi⟩
  have hev_time : ∀ᶠ i in atTop, tstar < t i :=
    (tendsto_order.1 ht_lim).1 tstar htstar.2
  have hev_blow := hblow C
  obtain ⟨i, hci, hti, hbi⟩ := (hev_close.and (hev_time.and hev_blow)).exists
  have hle := htest (p i) (t i) ⟨hti, (ht i).2⟩ hci
  linarith

/-- Open geometric non-rapid collar-protection and heat-duality cutoff construction for
`cor:nonrapid-fixed-test` (`paper/generic-type-i.tex`, lines 8938--9062): under
`FailsRapidEntropyDecay z`, yields `(vstar, N_M, Cneck, χ, E)` on each regular slice `u ∈ [0, T)`
(omitting `ψ`, `heatPropagate`, `HasFixedSliceTypeITest`, and `RapidEntropyDecay`). -/
def Sec09NonrapidCollarCutoffExists : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K),
    maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 < ⊤ →
    T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal →
    IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
    HasCylindricalTangent F K z →
    FailsRapidEntropyDecay (F := F) (K := K) z →
      ∀ u : ℝ, 0 ≤ u → u < T →
        ∃ (vstar : ℝ) (_ : u < vstar) (_ : vstar < T)
          (N_M : Set M) (Cneck : ℝ) (χ : M → ℝ) (E : ℝ),
          0 ≤ E ∧ E < 1 / 4 ∧
          (∀ p ∈ N_M, ∀ t : ℝ, t ∈ Set.Ioo vstar T → (T - t) * flowCurvatureNorm F t p ≤ Cneck) ∧
          Continuous χ ∧ (∀ x : M, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x : M, x ∉ N_M → χ x = 0) ∧
          (∀ p : M, ∀ t : ℝ, t ∈ Set.Ioo vstar T →
            |(∫ y, χ y ∂conjHeatKernelMeasure
              (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t vstar) - χ p| ≤ E) ∧
          (1 - E ≤ ∫ y, χ y ∂(z.measureVal vstar : Measure M))

/-- Conditional proof of `CorNonrapidFixedTestStatement` (`cor:nonrapid-fixed-test`), deriving the
first conjunct (`HasFixedSliceTypeITest F K z`) via
`hasFixedSliceTypeITest_of_collar_and_heat_density` (`Sec09NonrapidCollarCutoffExists` +
`Sec09ForwardHeatDensityProp`) and proving the second conjunct unconditionally from it via
`rapidEntropyDecay_of_fixedSliceTypeITest`. -/
theorem corNonrapidFixedTest_of_collar
    (hCollar : Sec09NonrapidCollarCutoffExists (M := M))
    (hDense : Sec09ForwardHeatDensityProp (M := M)) :
    CorNonrapidFixedTestStatement (M := M) := by
  intro g0 T F K z hfin hT hK htan hfail
  have hfixed : HasFixedSliceTypeITest F K z :=
    hasFixedSliceTypeITest_of_collar_and_heat_density hK hDense
      (hCollar g0 T F K z hfin hT hK htan hfail)
  exact ⟨hfixed, fun p t ht ht_lim hblow hconv =>
    rapidEntropyDecay_of_fixedSliceTypeITest hK hfixed p t ht ht_lim hblow hconv⟩

/-- Unconditional pigeonhole interval selection on `[S/2, S]` (`paper/generic-type-i.tex`, lines
8944--8954): if `D` is antitone on `[S/2, S]` with `0 < D w < 1` and `D S ≥ S^(-p)`, then among
`m` disjoint subintervals of length `U` in `[S/2, S]`, some `[v - U, v]` satisfies
`D(v - U) ≤ D(v) * exp(p * log S / m)`. -/
theorem pigeonhole_antitone_log_drop
    {D : ℝ → ℝ} {S U p : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hS : 1 ≤ S) (hU : 0 ≤ U) (hfit : (m : ℝ) * U ≤ S / 2)
    (hD_pos : ∀ w ∈ Set.Icc (S / 2) S, 0 < D w ∧ D w ≤ 1)
    (_hD_anti : ∀ a b, S / 2 ≤ a → a ≤ b → b ≤ S → D b ≤ D a)
    (hDS : S ^ (-p) ≤ D S) :
    ∃ k : ℕ, k < m ∧
      let v : ℝ := S - (k : ℝ) * U
      S / 2 ≤ v - U ∧ v ≤ S ∧
        D (v - U) ≤ D v * Real.exp (p * Real.log S / (m : ℝ)) := by
  let vpt : ℕ → ℝ := fun k => S - (k : ℝ) * U
  have hvpt_mem : ∀ k : ℕ, k ≤ m → vpt k ∈ Set.Icc (S / 2) S := by
    intro k hk
    have hk_le : (k : ℝ) * U ≤ S / 2 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hU) hfit
    refine ⟨by dsimp [vpt]; linarith, by dsimp [vpt]; nlinarith [show (0 : ℝ) ≤ k by positivity]⟩
  have hS_pos : 0 < S := by linarith
  have hD_total : Real.log (D (vpt m)) - Real.log (D (vpt 0)) ≤ p * Real.log S := by
    have hD0_le1 : D (vpt 0) ≤ 1 := (hD_pos _ (hvpt_mem 0 (Nat.zero_le m))).2
    have hD0_pos : 0 < D (vpt 0) := (hD_pos _ (hvpt_mem 0 (Nat.zero_le m))).1
    have hDm_pos : 0 < D (vpt m) := (hD_pos _ (hvpt_mem m le_rfl)).1
    have hDm_le1 : D (vpt m) ≤ 1 := (hD_pos _ (hvpt_mem m le_rfl)).2
    have hlogDm_le0 : Real.log (D (vpt m)) ≤ 0 := Real.log_nonpos hDm_pos.le hDm_le1
    have hlogD0_ge : -p * Real.log S ≤ Real.log (D (vpt 0)) := by
      have hv0 : vpt 0 = S := by dsimp [vpt]; ring
      rw [hv0]
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hS_pos (-p)) hDS
      rw [Real.log_rpow hS_pos] at hlog
      exact hlog
    linarith
  have hsum_telescope :
      (∑ k ∈ Finset.range m, (Real.log (D (vpt (k + 1))) - Real.log (D (vpt k)))) =
        Real.log (D (vpt m)) - Real.log (D (vpt 0)) :=
    Finset.sum_range_sub (fun k => Real.log (D (vpt k))) m
  -- By pigeonhole, some `k < m` has `log(D(vpt (k+1))) - log(D(vpt k)) ≤ p * log S / m`.
  have hpig : ∃ k ∈ Finset.range m,
      Real.log (D (vpt (k + 1))) - Real.log (D (vpt k)) ≤ p * Real.log S / (m : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hsum_gt :
        (∑ k ∈ Finset.range m, (p * Real.log S / (m : ℝ))) <
          ∑ k ∈ Finset.range m, (Real.log (D (vpt (k + 1))) - Real.log (D (vpt k))) :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hm⟩ hnone
    have hconst : (∑ _k ∈ Finset.range m, (p * Real.log S / (m : ℝ))) = p * Real.log S := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hm_pos.ne']
    linarith
  obtain ⟨k, hk_mem, hk_le⟩ := hpig
  have hk_lt : k < m := Finset.mem_range.mp hk_mem
  refine ⟨k, hk_lt, ?_, ?_, ?_⟩
  · have hm_mem := hvpt_mem (k + 1) hk_lt
    have hv_eq : vpt k - U = vpt (k + 1) := by dsimp [vpt]; push_cast; ring
    rw [← hv_eq] at hm_mem
    exact hm_mem.1
  · exact (hvpt_mem k hk_lt.le).2
  · have hv_eq : vpt k - U = vpt (k + 1) := by dsimp [vpt]; push_cast; ring
    change D (vpt k - U) ≤ D (vpt k) * Real.exp (p * Real.log S / (m : ℝ))
    rw [hv_eq]
    have hDk_pos : 0 < D (vpt k) := (hD_pos _ (hvpt_mem k hk_lt.le)).1
    have hDk1_pos : 0 < D (vpt (k + 1)) := (hD_pos _ (hvpt_mem (k + 1) hk_lt)).1
    have hlog_div : Real.log (D (vpt (k + 1)) / D (vpt k)) ≤ p * Real.log S / (m : ℝ) := by
      rw [Real.log_div hDk1_pos.ne' hDk_pos.ne']
      exact hk_le
    have hexp := Real.exp_le_exp.mpr hlog_div
    rw [Real.exp_log (div_pos hDk1_pos hDk_pos)] at hexp
    exact (div_le_iff₀ hDk_pos).mp hexp |>.trans_eq (mul_comm _ _)

/-- Unconditional exponent check for `cor:nonrapid-fixed-test` (lines 8959--8962):
with `Z ≤ p U`, `Y = Z + 3 U / 4`, `d = min (1/20) (1 / (8 (p + 1)))`, we have
`(1 + d) Y ≤ Z + 7 U / 8` for all `U ≥ 0`. -/
lemma nonrapid_exponent_bound {Z U p : ℝ} (hp : 0 < p) (hU : 0 ≤ U) (hZ : Z ≤ p * U)
    (hZ0 : 0 ≤ Z) :
    let Y : ℝ := Z + 3 * U / 4
    let d : ℝ := min (1 / 20) (1 / (8 * (p + 1)))
    (1 + d) * Y ≤ Z + 7 * U / 8 := by
  intro Y d
  have hd_le : d ≤ 1 / (8 * (p + 1)) := min_le_right _ _
  have hd_nn : 0 ≤ d := le_min (by norm_num) (by positivity)
  have hY_le : Y ≤ (p + 1) * U := by dsimp [Y]; linarith
  have hY_nn : 0 ≤ Y := by dsimp [Y]; linarith
  have hdY : d * Y ≤ (1 / (8 * (p + 1))) * ((p + 1) * U) :=
    mul_le_mul hd_le hY_le hY_nn (by positivity)
  have hsimp : (1 / (8 * (p + 1))) * ((p + 1) * U) = U / 8 := by
    have hp1 : p + 1 ≠ 0 := by linarith
    field_simp [hp1]
  rw [hsimp] at hdY
  dsimp [Y] at hdY ⊢
  linarith

/-- Unconditional deduction of the preliminary decay `D(s) = O(s^{-2})` (`lines 9008--9016`)
from the selected-chart cubic inequality `a² ≤ C_p D_*^{1/2} S^{-1/3}` and `(32/3) a³ ≥ D_* / 2`. -/
theorem preliminary_quadratic_decay_of_cubic_lower {Dstar a Cp S : ℝ}
    (hDstar : 0 < Dstar) (ha : 0 < a) (hCp : 0 < Cp) (hS : 0 < S)
    (ha_ub : a ^ 2 ≤ Cp * Dstar ^ (1 / 2 : ℝ) * S ^ (-(1 / 3 : ℝ)))
    (hcub_lb : Dstar / 2 ≤ (32 / 3 : ℝ) * a ^ 3) :
    Dstar ≤ (64 / 3 * Cp ^ (3 / 2 : ℝ)) ^ 4 * S ^ (-2 : ℝ) := by
  have h_rhs_nn : 0 ≤ Cp * Dstar ^ (1 / 2 : ℝ) * S ^ (-(1 / 3 : ℝ)) := by positivity
  have ha3 : a ^ 3 ≤ (Cp * Dstar ^ (1 / 2 : ℝ) * S ^ (-(1 / 3 : ℝ))) ^ (3 / 2 : ℝ) := by
    have hpow := Real.rpow_le_rpow (sq_nonneg a) ha_ub (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have hid : (a ^ 2) ^ (3 / 2 : ℝ) = a ^ 3 := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]
      norm_num
    simpa [hid] using hpow
  have hsplit : (Cp * Dstar ^ (1 / 2 : ℝ) * S ^ (-(1 / 3 : ℝ))) ^ (3 / 2 : ℝ) =
      Cp ^ (3 / 2 : ℝ) * Dstar ^ (3 / 4 : ℝ) * S ^ (-(1 / 2 : ℝ)) := by
    rw [Real.mul_rpow (mul_nonneg hCp.le (Real.rpow_pos_of_pos hDstar _).le)
        (Real.rpow_pos_of_pos hS _).le,
      Real.mul_rpow hCp.le (Real.rpow_pos_of_pos hDstar _).le,
      ← Real.rpow_mul hDstar.le, ← Real.rpow_mul hS.le]
    congr 1
    · congr 1; norm_num
    · norm_num
  rw [hsplit] at ha3
  have hD_step :
      Dstar ≤ (64 / 3 : ℝ) * Cp ^ (3 / 2 : ℝ) * Dstar ^ (3 / 4 : ℝ) * S ^ (-(1 / 2 : ℝ)) := by
    linarith
  have hD_pos34 : 0 < Dstar ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hDstar _
  have hdiv : Dstar / Dstar ^ (3 / 4 : ℝ) ≤
      (64 / 3 : ℝ) * Cp ^ (3 / 2 : ℝ) * S ^ (-(1 / 2 : ℝ)) := by
    rw [div_le_iff₀ hD_pos34]
    linarith
  have hD14 : Dstar / Dstar ^ (3 / 4 : ℝ) = Dstar ^ (1 / 4 : ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hDstar.le]
    nth_rewrite 1 [← Real.rpow_one Dstar]
    rw [← Real.rpow_add hDstar]
    congr 1; norm_num
  rw [hD14] at hdiv
  have h4 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hDstar _).le hdiv
    (by norm_num : (0 : ℝ) ≤ 4)
  have hD_lhs : (Dstar ^ (1 / 4 : ℝ)) ^ (4 : ℝ) = Dstar := by
    rw [← Real.rpow_mul hDstar.le]; norm_num
  have h_rhs_simp : ((64 / 3 : ℝ) * Cp ^ (3 / 2 : ℝ) * S ^ (-(1 / 2 : ℝ))) ^ (4 : ℝ) =
      (64 / 3 * Cp ^ (3 / 2 : ℝ)) ^ 4 * S ^ (-2 : ℝ) := by
    rw [Real.mul_rpow (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hCp _).le)
        (Real.rpow_pos_of_pos hS _).le,
      ← Real.rpow_mul hS.le]
    congr 1
    · rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    · norm_num
  rw [hD_lhs, h_rhs_simp] at h4
  exact h4

/-! ## 9. The faithfully patched neck-region statement

The frozen `LemSlowNeckRegionStatement` (`GenericTypeI/Statements/Section09.lean`) quantifies
over an *arbitrary* `CylindricalChart` `C`, whose error field `C.zeta` is the exact difference
between the pulled-back metric and the quadratic model and is therefore unbounded for a wild
chart: any local diffeomorphism can be packaged by taking `zeta` to be the difference.  The
manuscript's proof of `lem:slow-neck-region` only uses charts produced by the slow-branch
construction, for which `C.zeta` is `C^4`-small.  The patched statement below records that
missing smallness hypothesis explicitly; the conclusion is unchanged. -/

/-- Faithfully patched `lem:slow-neck-region` (manuscript lines 6135--6140): the same
conclusion as `LemSlowNeckRegionStatement`, with the `zeta`-smallness hypothesis
`coeffCkNorm 4 C.zeta {|x| ≤ 8B} ≤ ofReal δz` that the frozen statement omits. -/
def LemSlowNeckRegionStatementFixed : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K)
    (B δ t_end a R : ℝ) (hR : 0 < R)
    (C : CylindricalChart (M := M) (normalizedMetricAt F t_end) a R hR)
    (N : Set Cyl) (N_M : Set M) (δz : ℝ),
    0 < B → 0 < δ → 0 < δz → 0 ≤ t_end → t_end < T → 8 * B ≤ R →
    HasCylindricalTangentOfKind F K z C.quotient →
    N = {p : Cyl | |p.2| ≤ 4 * B} →
    N_M = C.chart '' N →
    {p : Cyl | |p.2| < 8 * B} ⊆ C.chart.source →
    (∀ p : Cyl, |p.2| ≤ 4 * B → C.chart (C.quotient.act p) = C.chart p) →
    coeffCkNorm 4 C.zeta {p : Cyl | |p.2| ≤ 8 * B} ≤ ENNReal.ofReal δz →
    ∃ Cbound : ℝ, ∀ p : Cyl, p ∈ N →
      ∀ t : ℝ, t ∈ Set.Icc t_end T → t < T →
        IsSpatialDeltaNeck F t (C.chart p) δ (Real.sqrt (T - t)) ∧
          (T - t) * flowCurvatureNorm F t (C.chart p) ≤ Cbound

/-- The frozen `LemSlowNeckRegionStatement` implies the faithfully patched version (which has
one additional hypothesis). -/
theorem lemSlowNeckRegionStatementFixed_of_frozen
    (h : LemSlowNeckRegionStatement (M := M)) :
    LemSlowNeckRegionStatementFixed (M := M) := by
  intro g0 T F K z B δ t_end a R hR C N N_M δz hB hδ _hδz ht0 htT hBR htan hN hNM hsrc hquot
    _hzeta
  exact h g0 T F K z B δ t_end a R hR C N N_M hB hδ ht0 htT hBR htan hN hNM hsrc hquot

/-! ## 10. Construction of the material collar from `lem:slow-good-slice` -/

/-- For every regular slice `u < T` there is a late logarithmic time `s0` with
`T - e^{-s0} > u` and `e^{-s0} ≤ T`. -/
lemma exists_late_exp_neg {T u : ℝ} (hu0 : 0 ≤ u) (huT : u < T) :
    ∃ s0 : ℝ, 0 < s0 ∧ u < T - Real.exp (-s0) ∧ Real.exp (-s0) ≤ T := by
  have htu : 0 < T - u := by linarith
  let L : ℝ := Real.log (2 / (T - u))
  let s0 : ℝ := max 1 L + 1
  have hs0 : 0 < s0 := by dsimp [s0]; positivity
  have hlogpos : 0 < 2 / (T - u) := by positivity
  have hexpL : Real.exp (-(L + 1)) = (T - u) / 2 * Real.exp (-1) := by
    dsimp [L]
    rw [show -(Real.log (2 / (T - u)) + 1) =
      -Real.log (2 / (T - u)) + (-1) by ring]
    rw [Real.exp_add, Real.exp_neg, Real.exp_log hlogpos]
    field_simp
  have hle : Real.exp (-s0) ≤ Real.exp (-(L + 1)) := by
    apply Real.exp_le_exp.mpr
    dsimp [s0]
    nlinarith [le_max_right (1 : ℝ) L]
  have he1 : Real.exp (-1) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have hlt : Real.exp (-s0) < T - u := by
    nlinarith [hle, hexpL, he1, htu]
  refine ⟨s0, hs0, by linarith, by linarith [hlt, htu.le]⟩

/-- Monotonicity of the coefficient `C^k` norm in the underlying set. -/
theorem coeffCkNorm_mono {k : ℕ}
    {A : (z : Cyl) → TangentSpace CylModel z →L[ℝ] TangentSpace CylModel z →L[ℝ] ℝ}
    {K K' : Set Cyl} (h : K ⊆ K') :
    coeffCkNorm k A K ≤ coeffCkNorm k A K' := by
  unfold coeffCkNorm
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
  refine iSup_le (fun z => ?_)
  exact le_iSup (fun z' : K' =>
    ckNormOnChart k (coeffChartFun A (z' : Cyl) i j)
      (Metric.ball (extChartAt CylModel (z' : Cyl) (z' : Cyl)) 1)) ⟨(z : Cyl), h z.2⟩

/-- Explicit cutoff input for the material collar on the late comparison charts of
`lem:slow-good-slice` (manuscript lines 8840--8925): at a late chart `(hG.chart s)`, on the
material tube `N = {|x| ≤ 4 (R s / 8)}`, there is a continuous cutoff `χ : M → [0,1]` supported
in the image of `N`, whose terminal-kernel mass is at least `1 - E` and whose late
conjugate-heat duality defect is at most `E < 1/4`.  The mass is the Gaussian concentration
supplied by `hG.kernel_converges` and a Gaussian tail bound; the duality is the heat-kernel
localization estimate of the manuscript. -/
def Sec09GoodSliceCutoff : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K)
    (quot : CylinderQuotient) (hG : SlowGoodSliceFamily F K z quot) (s t_end : ℝ),
    IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
    0 < s → 0 < hG.a s → t_end = T - Real.exp (-s) → 0 ≤ t_end →
    ∃ (χ : M → ℝ) (E : ℝ),
      0 ≤ E ∧ E < 1 / 4 ∧ Continuous χ ∧ (∀ x : M, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x : M, x ∉ (hG.chart s).chart '' {p : Cyl | |p.2| ≤ 4 * (hG.R s / 8)} → χ x = 0) ∧
      (∀ p : M, ∀ t : ℝ, t ∈ Set.Ioo t_end T →
        |(∫ y, χ y ∂conjHeatKernelMeasure
          (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t t_end) - χ p| ≤ E) ∧
      (1 - E ≤ ∫ y, χ y ∂(z.measureVal t_end : Measure M))

/-- The material collar under the slow-branch hypothesis (`IsSlowBranch`), with the corrected
`vstar` and material region produced from `lem:slow-good-slice`. -/
def Sec09SlowCollarCutoffExists : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K),
    maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 < ⊤ →
    T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal →
    IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
    HasCylindricalTangent F K z →
    IsSlowBranch (F := F) (K := K) z →
      ∀ u : ℝ, 0 ≤ u → u < T →
        ∃ (vstar : ℝ) (_ : u < vstar) (_ : vstar < T)
          (N_M : Set M) (Cneck : ℝ) (χ : M → ℝ) (E : ℝ),
          0 ≤ E ∧ E < 1 / 4 ∧
          (∀ p ∈ N_M, ∀ t : ℝ, t ∈ Set.Ioo vstar T → (T - t) * flowCurvatureNorm F t p ≤ Cneck) ∧
          Continuous χ ∧ (∀ x : M, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x : M, x ∉ N_M → χ x = 0) ∧
          (∀ p : M, ∀ t : ℝ, t ∈ Set.Ioo vstar T →
            |(∫ y, χ y ∂conjHeatKernelMeasure
              (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t vstar) - χ p| ≤ E) ∧
          (1 - E ≤ ∫ y, χ y ∂(z.measureVal vstar : Measure M))

/-- L2 construction: `lem:slow-good-slice` (late comparison charts), the patched
`lem:slow-neck-region` and the cutoff input `Sec09GoodSliceCutoff` produce the material collar
of the slow branch on every prescribed regular slice. -/
theorem sec09SlowCollarCutoffExists_of_goodSlice
    (hGood : LemSlowGoodSliceStatement (M := M))
    (hNeck : LemSlowNeckRegionStatementFixed (M := M))
    (hCut : Sec09GoodSliceCutoff (M := M)) :
    Sec09SlowCollarCutoffExists (M := M) := by
  intro g0 T F K z hfin hT hK htan hslow u hu0 huT
  obtain ⟨quot, htangent⟩ := htan
  obtain ⟨hG⟩ := hGood g0 T F K z quot hfin hT hK htangent hslow
  obtain ⟨s1, hs1⟩ := eventually_atTop.mp hG.a_pos
  obtain ⟨s2, hs2⟩ := eventually_atTop.mp hG.radius_eq
  obtain ⟨s3, hs3⟩ := eventually_atTop.mp hG.zeta_ck
  obtain ⟨s0, hs0, hut, _hTe⟩ := exists_late_exp_neg hu0 huT
  let s : ℝ := max s0 (max s1 (max s2 s3))
  have hss : s0 ≤ s := le_max_left _ _
  have hs : 0 < s := lt_of_lt_of_le hs0 hss
  have hsa : s1 ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
  have ha : 0 < hG.a s := hs1 s hsa
  have hsz : s3 ≤ s :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hzck : coeffCkNorm 4 (hG.chart s).zeta {w : Cyl | |w.2| ≤ hG.R s} ≤
      ENNReal.ofReal hG.C := hs3 s hsz 4 (by norm_num)
  have hut' : u < T - Real.exp (-s) := by
    have hexp_le : Real.exp (-s) ≤ Real.exp (-s0) := Real.exp_le_exp.mpr (by linarith)
    linarith
  let t_end : ℝ := T - Real.exp (-s)
  have ht_end0 : 0 ≤ t_end := by
    have : Real.exp (-s) ≤ T := by
      have hexp_le : Real.exp (-s) ≤ Real.exp (-s0) := Real.exp_le_exp.mpr (by linarith)
      linarith
    dsimp [t_end]; linarith
  have ht_endT : t_end < T := by dsimp [t_end]; linarith [Real.exp_pos (-s)]
  let B : ℝ := hG.R s / 8
  have hB : 0 < B := by dsimp [B]; linarith [hG.R_pos s]
  have h8B : 8 * B = hG.R s := by dsimp [B]; ring
  have h4B : 4 * B = hG.R s / 2 := by dsimp [B]; ring
  have hBR : 8 * B ≤ hG.R s := le_of_eq h8B
  let N : Set Cyl := {p : Cyl | |p.2| ≤ 4 * B}
  let N_M : Set M := (hG.chart s).chart '' N
  have hsrc : {p : Cyl | |p.2| < 8 * B} ⊆ (hG.chart s).chart.source := by
    intro p hp
    refine (hG.chart s).source_contains p ?_
    have hp' : |p.2| < hG.R s := by rw [← h8B]; exact hp
    nlinarith [abs_nonneg p.2, sq_abs p.2, hp']
  have hquot : ∀ p : Cyl, |p.2| ≤ 4 * B →
      (hG.chart s).chart ((hG.chart s).quotient.act p) = (hG.chart s).chart p := by
    intro p hp
    refine (hG.chart s).chart.equivariant ?_
    refine (hG.chart s).source_contains p ?_
    have hle : |p.2| ≤ hG.R s := by rw [h4B] at hp; linarith [hG.R_pos s]
    nlinarith [abs_nonneg p.2, sq_abs p.2, hle, hG.R_pos s]
  have hzeta : coeffCkNorm 4 (hG.chart s).zeta {p : Cyl | |p.2| ≤ 8 * B} ≤
      ENNReal.ofReal (hG.C + 1) := by
    rw [h8B]
    exact le_trans hzck (ENNReal.ofReal_le_ofReal (by linarith [hG.C_pos]))
  let C' : CylindricalChart (M := M) (normalizedMetricAt F t_end) (hG.a s) (hG.R s)
      (hG.R_pos s) :=
    { quotient := (hG.chart s).quotient
      chart := (hG.chart s).chart
      source_contains := (hG.chart s).source_contains
      zeta := (hG.chart s).zeta
      expansion := by
        intro z hz v w
        simpa [t_end, normalizedMetricAt, ht_endT] using (hG.chart s).expansion z hz v w }
  have htangent' : HasCylindricalTangentOfKind F K z C'.quotient := by
    rw [show C'.quotient = quot from hG.chart_quotient s]
    exact htangent
  obtain ⟨Cbound, hCb⟩ :=
    hNeck g0 T F K z B 1 t_end (hG.a s) (hG.R s) (hG.R_pos s) C' N N_M
      (hG.C + 1) hB (by norm_num) (by linarith [hG.C_pos]) ht_end0 ht_endT hBR htangent'
      rfl rfl hsrc hquot hzeta
  obtain ⟨χ, E, hE0, hE4, hχc, hχr, hχs, hdu, hmass⟩ :=
    hCut g0 T F K z quot hG s t_end hK hs ha rfl ht_end0
  refine ⟨t_end, hut', ht_endT, N_M, Cbound, χ, E, hE0, hE4, ?_, hχc, hχr, hχs, hdu, hmass⟩
  intro p hp t ht
  obtain ⟨q, hqN, rfl⟩ := hp
  exact (hCb q hqN t ⟨le_of_lt ht.1, le_of_lt ht.2⟩ ht.2).2

/-! ## 12. Gap lemma for the accumulated-estimate statement layer

The frozen `HasSlowAccumulatedEstimate` concludes closeness on the enlarged tube
`{|x| ≤ l k + C₁√(λ_{k-1})}` while the one-block hypotheses are posed on
`{|x| < R (k-1)}`.  The manuscript's gap `L(1-√q) > d + C₁` (line 5815) puts the enlarged tube
inside the block-`(k-1)` domain; since `L = √(8 log(1/ε)) → ∞` as `ε → 0`, this gap can be
enforced by the statement's threshold `ε₀` for every fixed `C₁`.  The two lemmas below record
that implication and are the first step of a faithful proof of `LemSlowAccumulatedStatement`. -/

/-- The block scale identity `√(λ_k) = √q √(λ_{k-1})` for `λ_j = q^j`, `1 ≤ k`. -/
theorem schedule_sqrt_lam {q : ℝ} (hq : 0 < q) {lam : ℕ → ℝ}
    (hlam : ∀ j : ℕ, lam j = q ^ j) {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt (lam k) = Real.sqrt q * Real.sqrt (lam (k - 1)) := by
  have hkq : lam k = q * lam (k - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub, hlam (m + 1), hlam m, pow_succ]
    ring
  rw [hkq, Real.sqrt_mul hq.le]

/-- The manuscript gap `√(8 log(1/ε))(1-√q) > C₁ + d` puts the enlarged conclusion tube
`{|x| ≤ l k + C₁√(λ_{k-1})}` inside the block-`(k-1)` domain `{|x| < R (k-1)}`. -/
theorem targetTube_subset_blockR_of_gap
    {a ε qm qp q B₀ d C₁ : ℝ} {nbl k : ℕ} {lam l R t : ℕ → ℝ}
    (hs : IsSlowBlockSchedule a ε qm qp q B₀ d nbl lam l R t)
    (hk : 1 ≤ k)
    (hgap : Real.sqrt (8 * Real.log (1 / ε)) * (1 - Real.sqrt q) > C₁ + d) :
    ∀ w : Cyl, |w.2| ≤ l k + C₁ * Real.sqrt (lam (k - 1)) → |w.2| < R (k - 1) := by
  rcases hs with ⟨_ha, _ha10, _hε0, _hε1, hqm0, hqmq, _hqqp, _hqp1, _hB₀, _hd,
    _hqpow, hlam, _ht, hl, hR, _hRpos, _hRl⟩
  have hq : 0 < q := lt_of_lt_of_le hqm0 hqmq
  have hs0 : 0 < Real.sqrt (lam (k - 1)) := by
    have : 0 < lam (k - 1) := by rw [hlam]; positivity
    exact Real.sqrt_pos.2 this
  have hsqrt := schedule_sqrt_lam hq hlam hk
  have hlk : l k = B₀ + Real.sqrt (8 * Real.log (1 / ε)) * Real.sqrt q *
      Real.sqrt (lam (k - 1)) := by
    rw [hl k, hsqrt]
    ring
  have htarget : l k + C₁ * Real.sqrt (lam (k - 1)) =
      B₀ + (Real.sqrt (8 * Real.log (1 / ε)) * Real.sqrt q + C₁) *
        Real.sqrt (lam (k - 1)) := by
    rw [hlk]
    ring
  have hRk : R (k - 1) = B₀ + (Real.sqrt (8 * Real.log (1 / ε)) - d) *
      Real.sqrt (lam (k - 1)) := hR (k - 1)
  have hLd : Real.sqrt (8 * Real.log (1 / ε)) * Real.sqrt q + C₁ <
      Real.sqrt (8 * Real.log (1 / ε)) - d := by
    have hexp : Real.sqrt (8 * Real.log (1 / ε)) * (1 - Real.sqrt q) =
        Real.sqrt (8 * Real.log (1 / ε)) -
          Real.sqrt (8 * Real.log (1 / ε)) * Real.sqrt q := by ring
    have hgap' := hgap
    rw [hexp] at hgap'
    linarith
  intro w hw
  rw [htarget] at hw
  rw [hRk]
  have hstep : B₀ + (Real.sqrt (8 * Real.log (1 / ε)) * Real.sqrt q + C₁) *
        Real.sqrt (lam (k - 1)) <
      B₀ + (Real.sqrt (8 * Real.log (1 / ε)) - d) * Real.sqrt (lam (k - 1)) := by
    nlinarith [mul_lt_mul_of_pos_right hLd hs0]
  linarith


/-! ## 13. Chart-level collar data and the generic collar assembly

The hypotheses of the two-sided and non-rapid cases below are deliberately *chart-level*: they
provide a late comparison chart, its material tube, the source and quotient data and the `C^4`
`zeta` bound, but **not** the cutoff, the mass, the heat-duality defect or the curvature bound.
The collar package consumed by `hasFixedSliceTypeITest_of_collar_heat_duality` is then
constructed by `collarCutoffExists_of_chartAndCutoff` from those data, the patched neck lemma and
a separate cutoff input. -/

/-- Chart-level data for one material collar: a late comparison chart, its material tube
`N = {|x| ≤ 4B}`, source containment, quotient invariance, the tangent kind and the `C^4`
`zeta` bound.  It contains no cutoff, mass, duality or curvature bound. -/
structure Sec09CollarChartData
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M} {T : ℝ}
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K)
    (u : ℝ) : Type u where
  t_end : ℝ
  hut : u < t_end
  ht_end0 : 0 ≤ t_end
  ht_endT : t_end < T
  B : ℝ
  hB : 0 < B
  a : ℝ
  R : ℝ
  hR : 0 < R
  hBR : 8 * B ≤ R
  hR8 : R = 8 * B
  chart : CylindricalChart (M := M) (normalizedMetricAt F t_end) a R hR
  tangent : HasCylindricalTangentOfKind F K z chart.quotient
  source_contains : {p : Cyl | |p.2| < 8 * B} ⊆ chart.chart.source
  quotient : ∀ p : Cyl, |p.2| ≤ 4 * B → chart.chart (chart.quotient.act p) = chart.chart p
  δz : ℝ
  hδz : 0 < δz
  zeta_bound : coeffCkNorm 4 chart.zeta {p : Cyl | |p.2| ≤ 8 * B} ≤ ENNReal.ofReal δz

/-- The cutoff half on one chart-level collar: a continuous `χ : M → [0,1]` supported in the
image of the tube, with terminal mass `≥ 1 - E` and late conjugate-heat duality defect `≤ E`,
`E < 1/4` (manuscript lines 8840--8925). -/
def Sec09ChartCutoffData
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M} {T : ℝ}
    {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel F.S K} {u : ℝ}
    (D : Sec09CollarChartData F K z u) : Prop :=
  ∃ (χ : M → ℝ) (E : ℝ),
    0 ≤ E ∧ E < 1 / 4 ∧ Continuous χ ∧ (∀ x : M, 0 ≤ χ x ∧ χ x ≤ 1) ∧
    (∀ x : M, x ∉ D.chart.chart '' {p : Cyl | |p.2| ≤ 4 * D.B} → χ x = 0) ∧
    (∀ p : M, ∀ t : ℝ, t ∈ Set.Ioo D.t_end T →
      |(∫ y, χ y ∂conjHeatKernelMeasure
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t D.t_end) - χ p| ≤ E) ∧
    (1 - E ≤ ∫ y, χ y ∂(z.measureVal D.t_end : Measure M))

/-- Chart-level collar data plus a cutoff on every prescribed regular slice. -/
def Sec09ChartAndCutoff
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M} {T : ℝ}
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K) : Prop :=
  ∀ u : ℝ, 0 ≤ u → u < T →
    ∃ D : Sec09CollarChartData F K z u, Sec09ChartCutoffData D

/-- The collar package constructed from chart-level data, a cutoff and the patched neck
lemma.  No curvature bound, mass or duality is assumed: all three are derived. -/
theorem collarCutoffExists_of_chartAndCutoff
    (hNeck : LemSlowNeckRegionStatementFixed (M := M))
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M} {T : ℝ}
    {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel F.S K}
    (h : Sec09ChartAndCutoff F K z) :
    ∀ u : ℝ, 0 ≤ u → u < T →
      ∃ (vstar : ℝ) (_ : u < vstar) (_ : vstar < T)
        (N_M : Set M) (Cneck : ℝ) (χ : M → ℝ) (E : ℝ),
        0 ≤ E ∧ E < 1 / 4 ∧
        (∀ p ∈ N_M, ∀ t : ℝ, t ∈ Set.Ioo vstar T →
          (T - t) * flowCurvatureNorm F t p ≤ Cneck) ∧
        Continuous χ ∧ (∀ x : M, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x : M, x ∉ N_M → χ x = 0) ∧
        (∀ p : M, ∀ t : ℝ, t ∈ Set.Ioo vstar T →
          |(∫ y, χ y ∂conjHeatKernelMeasure
            (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) F.S K p t vstar) - χ p| ≤ E) ∧
        (1 - E ≤ ∫ y, χ y ∂(z.measureVal vstar : Measure M)) := by
  intro u hu0 huT
  obtain ⟨D, χ, E, hE0, hE4, hχc, hχr, hχs, hdu, hmass⟩ := h u hu0 huT
  have hsource : {p : Cyl | |p.2| < 8 * D.B} ⊆ D.chart.chart.source := D.source_contains
  obtain ⟨Cbound, hCb⟩ :=
    hNeck g0 T F K z D.B 1 D.t_end D.a D.R D.hR D.chart
      {p : Cyl | |p.2| ≤ 4 * D.B} (D.chart.chart '' {p : Cyl | |p.2| ≤ 4 * D.B}) D.δz
      D.hB (by norm_num) D.hδz D.ht_end0 D.ht_endT D.hBR D.tangent rfl rfl hsource D.quotient
      D.zeta_bound
  refine ⟨D.t_end, D.hut, D.ht_endT, D.chart.chart '' {p : Cyl | |p.2| ≤ 4 * D.B}, Cbound,
    χ, E, hE0, hE4, ?_, hχc, hχr, hχs, hdu, hmass⟩
  intro p hp t ht
  obtain ⟨q, hqN, rfl⟩ := hp
  exact (hCb q hqN t ⟨le_of_lt ht.1, le_of_lt ht.2⟩ ht.2).2

/-- Case predicate: chart-level collar data plus a cutoff in the slow-branch case. -/
def Sec09SlowChartAndCutoff : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K),
    maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 < ⊤ →
    T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal →
    IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
    HasCylindricalTangent F K z →
    IsSlowBranch (F := F) (K := K) z → Sec09ChartAndCutoff F K z

/-- Case predicate: chart-level collar data plus a cutoff in the two-sided-entropy case. -/
def Sec09TwoSidedChartAndCutoff : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K),
    maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 < ⊤ →
    T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal →
    IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
    HasCylindricalTangent F K z →
    HasTwoSidedCubicEntropy (F := F) (K := K) z → Sec09ChartAndCutoff F K z

/-- Case predicate: chart-level collar data plus a cutoff in the non-rapid case. -/
def Sec09NonrapidChartAndCutoff : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K),
    maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 < ⊤ →
    T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal →
    IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
    HasCylindricalTangent F K z →
    FailsRapidEntropyDecay (F := F) (K := K) z → Sec09ChartAndCutoff F K z

theorem sec09SlowCollarCutoffExists_of_chartAndCutoff
    (h : Sec09SlowChartAndCutoff (M := M))
    (hNeck : LemSlowNeckRegionStatementFixed (M := M)) :
    Sec09SlowCollarCutoffExists (M := M) := by
  intro g0 T F K z hfin hT hK htan hslow
  exact collarCutoffExists_of_chartAndCutoff hNeck (h g0 T F K z hfin hT hK htan hslow)

theorem sec09TwoSidedCollarCutoffExists_of_chartAndCutoff
    (h : Sec09TwoSidedChartAndCutoff (M := M))
    (hNeck : LemSlowNeckRegionStatementFixed (M := M)) :
    Sec09TwoSidedCollarCutoffExists (M := M) := by
  intro g0 T F K z hfin hT hK htan htwo
  exact collarCutoffExists_of_chartAndCutoff hNeck (h g0 T F K z hfin hT hK htan htwo)

theorem sec09NonrapidCollarCutoffExists_of_chartAndCutoff
    (h : Sec09NonrapidChartAndCutoff (M := M))
    (hNeck : LemSlowNeckRegionStatementFixed (M := M)) :
    Sec09NonrapidCollarCutoffExists (M := M) := by
  intro g0 T F K z hfin hT hK htan hfail
  exact collarCutoffExists_of_chartAndCutoff hNeck (h g0 T F K z hfin hT hK htan hfail)

/-! ## 14. The slow chart-level input, proved from `lem:slow-good-slice` -/

/-- Chart-level collar data on every prescribed regular slice, constructed from
`lem:slow-good-slice`.  The chart is rebuilt at `normalizedMetricAt F t_end` from the family's
chart at the late time `s`; the `zeta` bound is the family's `C^4` `zeta_ck` bound. -/
theorem sec09SlowChartAndCutoff_of_goodSlice
    (hGood : LemSlowGoodSliceStatement (M := M))
    (hCut : Sec09GoodSliceCutoff (M := M)) :
    Sec09SlowChartAndCutoff (M := M) := by
  intro g0 T F K z hfin hT hK htan hslow u hu0 huT
  obtain ⟨quot, htangent⟩ := htan
  obtain ⟨hG⟩ := hGood g0 T F K z quot hfin hT hK htangent hslow
  obtain ⟨s1, hs1⟩ := eventually_atTop.mp hG.a_pos
  obtain ⟨s3, hs3⟩ := eventually_atTop.mp hG.zeta_ck
  obtain ⟨s0, hs0, hut, _hTe⟩ := exists_late_exp_neg hu0 huT
  let s : ℝ := max s0 (max s1 s3)
  have hss : s0 ≤ s := le_max_left _ _
  have hs : 0 < s := lt_of_lt_of_le hs0 hss
  have hsa : s1 ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
  have ha : 0 < hG.a s := hs1 s hsa
  have hsz : s3 ≤ s := le_trans (le_max_right _ _) (le_max_right _ _)
  have hzck : coeffCkNorm 4 (hG.chart s).zeta {w : Cyl | |w.2| ≤ hG.R s} ≤
      ENNReal.ofReal hG.C := hs3 s hsz 4 (by norm_num)
  have hut' : u < T - Real.exp (-s) := by
    have hexp_le : Real.exp (-s) ≤ Real.exp (-s0) := Real.exp_le_exp.mpr (by linarith)
    linarith
  let t_end : ℝ := T - Real.exp (-s)
  have ht_end0 : 0 ≤ t_end := by
    have : Real.exp (-s) ≤ T := by
      have hexp_le : Real.exp (-s) ≤ Real.exp (-s0) := Real.exp_le_exp.mpr (by linarith)
      linarith
    dsimp [t_end]; linarith
  have ht_endT : t_end < T := by dsimp [t_end]; linarith [Real.exp_pos (-s)]
  let B : ℝ := hG.R s / 8
  have hB : 0 < B := by dsimp [B]; linarith [hG.R_pos s]
  have h8B : 8 * B = hG.R s := by dsimp [B]; ring
  have h4B : 4 * B = hG.R s / 2 := by dsimp [B]; ring
  have hBR : 8 * B ≤ hG.R s := le_of_eq h8B
  have hR8 : hG.R s = 8 * B := h8B.symm
  have hsrc : {p : Cyl | |p.2| < 8 * B} ⊆ (hG.chart s).chart.source := by
    intro p hp
    refine (hG.chart s).source_contains p ?_
    have hp' : |p.2| < hG.R s := by rw [← h8B]; exact hp
    nlinarith [abs_nonneg p.2, sq_abs p.2, hp']
  have hquot : ∀ p : Cyl, |p.2| ≤ 4 * B →
      (hG.chart s).chart ((hG.chart s).quotient.act p) = (hG.chart s).chart p := by
    intro p hp
    refine (hG.chart s).chart.equivariant ?_
    refine (hG.chart s).source_contains p ?_
    have hle : |p.2| ≤ hG.R s := by rw [h4B] at hp; linarith [hG.R_pos s]
    nlinarith [abs_nonneg p.2, sq_abs p.2, hle, hG.R_pos s]
  have hzeta : coeffCkNorm 4 (hG.chart s).zeta {p : Cyl | |p.2| ≤ 8 * B} ≤
      ENNReal.ofReal (hG.C + 1) := by
    rw [h8B]
    exact le_trans hzck (ENNReal.ofReal_le_ofReal (by linarith [hG.C_pos]))
  let C' : CylindricalChart (M := M) (normalizedMetricAt F t_end) (hG.a s) (hG.R s)
      (hG.R_pos s) :=
    { quotient := (hG.chart s).quotient
      chart := (hG.chart s).chart
      source_contains := (hG.chart s).source_contains
      zeta := (hG.chart s).zeta
      expansion := by
        intro z hz v w
        simpa [t_end, normalizedMetricAt, ht_endT] using (hG.chart s).expansion z hz v w }
  have htangent' : HasCylindricalTangentOfKind F K z C'.quotient := by
    rw [show C'.quotient = quot from hG.chart_quotient s]
    exact htangent
  let D : Sec09CollarChartData F K z u :=
    { t_end := t_end
      hut := hut'
      ht_end0 := ht_end0
      ht_endT := ht_endT
      B := B
      hB := hB
      a := hG.a s
      R := hG.R s
      hR := hG.R_pos s
      hBR := hBR
      hR8 := hR8
      chart := C'
      tangent := htangent'
      source_contains := hsrc
      quotient := hquot
      δz := hG.C + 1
      hδz := by linarith [hG.C_pos]
      zeta_bound := hzeta }
  refine ⟨D, ?_⟩
  exact hCut g0 T F K z quot hG s t_end hK hs ha rfl ht_end0

/-! ## 15. The non-rapid case via `lem:survivor-interval-chart` -/

/-- The survivor-interval data at a prescribed regular slice `u`: the quotient kind, the
logarithmic sequences, the interval parameters and a late-index threshold, together with the
integrability hypothesis of `lem:survivor-interval-chart`. -/
def Sec09SurvivorSelection
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M} {T : ℝ}
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K)
    (_quot : CylinderQuotient) (Cstar u : ℝ) : Prop :=
  ∃ (Y v : ℕ → ℝ) (d A : ℝ) (i0 : ℕ),
    0 < d ∧ d ≤ 1 / 10 ∧ 0 < A ∧
    Tendsto Y atTop atTop ∧
    Tendsto (fun i : ℕ => v i - Cstar * Real.log (2 + Y i)) atTop atTop ∧
    (∀ᶠ i : ℕ in atTop,
      ∫ s in (v i - Cstar * Real.log (2 + Y i))..(v i),
        solitonDefect (S := F.S) (K := K) z s ≤ Real.exp (-(1 + d) * Y i)) ∧
    (∀ i : ℕ, i0 ≤ i → u < T - Real.exp (-(v i - 1)))

/-- The non-rapid case from the upstream `lem:survivor-interval-chart`: the survivor chart at
the selected late index is rebuilt as chart-level collar data (with the `a = 0` model), and the
cutoff input supplies the mass/duality data on it. -/
theorem sec09NonrapidChartAndCutoff_of_survivor
    (hSurv : LemSurvivorIntervalChartStatement (M := M))
    (hSel : ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
      (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K)
      (quot : CylinderQuotient), HasCylindricalTangentOfKind F K z quot →
      maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 < ⊤ →
      T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal →
      IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
      FailsRapidEntropyDecay (F := F) (K := K) z →
      ∀ (Cstar u : ℝ), 0 < Cstar → 0 ≤ u → u < T →
        Sec09SurvivorSelection F K z quot Cstar u)
    (hCut : ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
      (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K),
      maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 < ⊤ →
      T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal →
      IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
      HasCylindricalTangent F K z →
      FailsRapidEntropyDecay (F := F) (K := K) z →
      ∀ u : ℝ, 0 ≤ u → u < T →
        ∀ D : Sec09CollarChartData F K z u, Sec09ChartCutoffData D) :
    Sec09NonrapidChartAndCutoff (M := M) := by
  intro g0 T F K z hfin hT hK htan hfail u hu0 huT
  obtain ⟨quot, hquot⟩ := htan
  obtain ⟨Cstar, hCstar, hmain⟩ :=
    hSurv g0 T F K z quot hfin hT hK hquot
  obtain ⟨Y, v, d, A, i0, hd, hd10, hA, hY, hv, hint, hlate⟩ :=
    hSel g0 T F K z quot hquot hfin hT hK hfail Cstar u hCstar hu0 huT
  obtain ⟨c, hc, hev⟩ := hmain d 4 A hd hd10 hA Y v hY hv hint
  obtain ⟨i, hi_ev, hi_ge⟩ :=
    (hev.and (eventually_atTop.2 ⟨i0, fun i hi => hlate i hi⟩)).exists
  obtain ⟨si, hsi_mem, _hsol, chart, hsrc, hequiv, hzeta, _hck⟩ := hi_ev
  have husi : u < T - Real.exp (-si) := by
    have hexp : Real.exp (-si) ≤ Real.exp (-(v i - 1)) :=
      Real.exp_le_exp.mpr (by linarith [hsi_mem.1])
    linarith [hi_ge]
  let R : ℝ := Real.sqrt ((4 + 2 * d) * Y i) + A
  have hR : 0 < R := by
    dsimp [R]
    linarith [Real.sqrt_nonneg ((4 + 2 * d) * Y i)]
  have ht_end0 : 0 ≤ T - Real.exp (-si) := by linarith [Real.exp_pos (-si)]
  have ht_endT : T - Real.exp (-si) < T := by linarith [Real.exp_pos (-si)]
  let B : ℝ := R / 8
  have hB : 0 < B := by dsimp [B]; linarith
  have h8B : 8 * B = R := by dsimp [B]; ring
  have h4B : 4 * B = R / 2 := by dsimp [B]; ring
  have hBR : 8 * B ≤ R := le_of_eq h8B
  have hR8 : R = 8 * B := h8B.symm
  let C' : CylindricalChart (M := M) (normalizedMetricAt F (T - Real.exp (-si))) 0 R hR :=
    { quotient := quot
      chart := chart
      source_contains := hsrc
      zeta := fun w => pullbackCoeff
        (g := normalizedMetricAt F (T - Real.exp (-si))) (chart : Cyl → M) w -
        slowModelCoeff 0 R hR w
      expansion := by
        intro z hz v w
        simp only [sub_apply]
        ring }
  have hsource : {p : Cyl | |p.2| < 8 * B} ⊆ C'.chart.source := by
    intro p hp
    refine hsrc p ?_
    have hp' : |p.2| < R := by rw [← h8B]; exact hp
    nlinarith [abs_nonneg p.2, sq_abs p.2, hp']
  have hq : ∀ p : Cyl, |p.2| ≤ 4 * B → C'.chart (C'.quotient.act p) = C'.chart p := by
    intro p hp
    refine hequiv p ?_
    have hle : |p.2| ≤ R := by rw [h4B] at hp; linarith
    nlinarith [abs_nonneg p.2, sq_abs p.2, hle]
  have hlt : T - Real.exp (-si) < T := by linarith [Real.exp_pos (-si)]
  have hnorm : normalizedMetricAt F (T - Real.exp (-si)) =
      normalizedMetric F (T - Real.exp (-si)) hlt := by
    simp [normalizedMetricAt, hlt]
  have hzetab : coeffCkNorm 4 C'.zeta {p : Cyl | |p.2| ≤ 8 * B} ≤
      ENNReal.ofReal (Real.exp (-c * Y i)) := by
    have hset : {p : Cyl | |p.2| ≤ 8 * B} = {p : Cyl | p.2 ^ 2 ≤ R ^ 2} := by
      ext p
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← h8B]
      constructor
      · intro hp; nlinarith [abs_nonneg p.2, sq_abs p.2, hp]
      · intro hp; nlinarith [abs_nonneg p.2, sq_abs p.2, hp]
    simpa [C', hnorm, hset, R] using hzeta
  let D : Sec09CollarChartData F K z u :=
    { t_end := T - Real.exp (-si)
      hut := husi
      ht_end0 := ht_end0
      ht_endT := ht_endT
      B := B
      hB := hB
      a := 0
      R := R
      hR := hR
      hBR := hBR
      hR8 := hR8
      chart := C'
      tangent := hquot
      source_contains := hsource
      quotient := hq
      δz := Real.exp (-c * Y i)
      hδz := Real.exp_pos _
      zeta_bound := hzetab }
  exact ⟨D, hCut g0 T F K z hfin hT hK ⟨quot, hquot⟩ hfail u hu0 huT D⟩

/-- The non-rapid collar package from `lem:survivor-interval-chart` and the cutoff input. -/
theorem sec09NonrapidCollarCutoffExists_of_survivor
    (hSurv : LemSurvivorIntervalChartStatement (M := M))
    (hSel : ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
      (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K)
      (quot : CylinderQuotient), HasCylindricalTangentOfKind F K z quot →
      maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 < ⊤ →
      T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal →
      IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
      FailsRapidEntropyDecay (F := F) (K := K) z →
      ∀ (Cstar u : ℝ), 0 < Cstar → 0 ≤ u → u < T →
        Sec09SurvivorSelection F K z quot Cstar u)
    (hCut : ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
      (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K),
      maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 < ⊤ →
      T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal →
      IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
      HasCylindricalTangent F K z →
      FailsRapidEntropyDecay (F := F) (K := K) z →
      ∀ u : ℝ, 0 ≤ u → u < T →
        ∀ D : Sec09CollarChartData F K z u, Sec09ChartCutoffData D)
    (hNeck : LemSlowNeckRegionStatementFixed (M := M)) :
    Sec09NonrapidCollarCutoffExists (M := M) :=
  sec09NonrapidCollarCutoffExists_of_chartAndCutoff
    (sec09NonrapidChartAndCutoff_of_survivor hSurv hSel hCut) hNeck

/-- L1/L2 headline: `thm:slow-fixed-test` from the upstream `lem:slow-good-slice`, the
patched `lem:slow-neck-region`, the two chart-level cutoff inputs and the forward-heat-density
input.  The two-sided collar package is constructed from `Sec09TwoSidedChartAndCutoff` and the
neck lemma; it is not assumed. -/
theorem thmSlowFixedTest_of
    (hGood : LemSlowGoodSliceStatement (M := M))
    (hNeck : LemSlowNeckRegionStatementFixed (M := M))
    (hCut : Sec09GoodSliceCutoff (M := M))
    (hTwo : Sec09TwoSidedChartAndCutoff (M := M))
    (hDense : Sec09ForwardHeatDensityProp (M := M)) :
    ThmSlowFixedTestStatement (M := M) := by
  intro g0 T F K z hfin hT hK htan
  refine ⟨fun hslow => ?_, fun htwo => ?_⟩
  · exact hasFixedSliceTypeITest_of_collar_and_heat_density hK hDense
      (sec09SlowCollarCutoffExists_of_goodSlice hGood hNeck hCut
        g0 T F K z hfin hT hK htan hslow)
  · exact hasFixedSliceTypeITest_of_collar_and_heat_density hK hDense
      (sec09TwoSidedCollarCutoffExists_of_chartAndCutoff hTwo hNeck
        g0 T F K z hfin hT hK htan htwo)

/-- The slow-branch conjunct of `thm:slow-fixed-test` alone, from the upstream
`lem:slow-good-slice`, the patched neck statement and the cutoff input. -/
theorem thmSlowFixedTest_slow_of_goodSlice
    (hGood : LemSlowGoodSliceStatement (M := M))
    (hNeck : LemSlowNeckRegionStatementFixed (M := M))
    (hCut : Sec09GoodSliceCutoff (M := M))
    (hDense : Sec09ForwardHeatDensityProp (M := M))
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M} {T : ℝ}
    {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel F.S K}
    (hfin : maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 < ⊤)
    (hT : T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal)
    (hK : IsClosedRicciFlowHeatKernel (S := F.S) (K := K))
    (htan : HasCylindricalTangent F K z) (hslow : IsSlowBranch (F := F) (K := K) z) :
    HasFixedSliceTypeITest F K z :=
  hasFixedSliceTypeITest_of_collar_and_heat_density hK hDense
    (sec09SlowCollarCutoffExists_of_goodSlice hGood hNeck hCut
      g0 T F K z hfin hT hK htan hslow)

/-- The two-sided-entropy conjunct of `thm:slow-fixed-test` alone, from the chart-level
two-sided input, the patched neck lemma and the forward-heat-density input. -/
theorem thmSlowFixedTest_twoSided_of_chartAndCutoff
    (hTwo : Sec09TwoSidedChartAndCutoff (M := M))
    (hNeck : LemSlowNeckRegionStatementFixed (M := M))
    (hDense : Sec09ForwardHeatDensityProp (M := M))
    {g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M} {T : ℝ}
    {F : FlowTo g0 T} {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel F.S K}
    (hfin : maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 < ⊤)
    (hT : T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal)
    (hK : IsClosedRicciFlowHeatKernel (S := F.S) (K := K))
    (htan : HasCylindricalTangent F K z)
    (htwo : HasTwoSidedCubicEntropy (F := F) (K := K) z) :
    HasFixedSliceTypeITest F K z :=
  hasFixedSliceTypeITest_of_collar_and_heat_density hK hDense
    (sec09TwoSidedCollarCutoffExists_of_chartAndCutoff hTwo hNeck
      g0 T F K z hfin hT hK htan htwo)

/-! ## 11. The non-rapid corollary -/

/-- L1/L2 corollary: `cor:nonrapid-fixed-test` from the chart-level non-rapid input, the
patched neck lemma and the forward-heat-density input; the collar package is constructed by
`sec09NonrapidCollarCutoffExists_of_chartAndCutoff`.  The second conjunct is proved
unconditionally. -/
theorem corNonrapidFixedTest_of
    (hChart : Sec09NonrapidChartAndCutoff (M := M))
    (hNeck : LemSlowNeckRegionStatementFixed (M := M))
    (hDense : Sec09ForwardHeatDensityProp (M := M)) :
    CorNonrapidFixedTestStatement (M := M) := by
  intro g0 T F K z hfin hT hK htan hfail
  have hfixed : HasFixedSliceTypeITest F K z :=
    hasFixedSliceTypeITest_of_collar_and_heat_density hK hDense
      (sec09NonrapidCollarCutoffExists_of_chartAndCutoff hChart hNeck
        g0 T F K z hfin hT hK htan hfail)
  exact ⟨hfixed, fun p t ht ht_lim hblow hconv =>
    rapidEntropyDecay_of_fixedSliceTypeITest hK hfixed p t ht ht_lim hblow hconv⟩



/-! ## 16. Decomposition of the patched neck lemma into its two geometric facts

The patched `LemSlowNeckRegionStatementFixed` has exactly two geometric conclusions: the
spatial neck property `IsSpatialDeltaNeck` and the uniform curvature bound `(T-t)|Rm| ≤ C`.
The two predicates below name these facts at the same level of generality, and
`lemSlowNeckRegionStatementFixed_of_inputs` proves the patched statement from them.  Neither
predicate is proved here: they are the geometric content of the manuscript's
`lem:slow-neck-region` (worldline integration of the scalar curvature lower bound and the
collar construction), and the report records them as named inputs. -/

/-- Geometric input: the spatial neck property on the material region, at the same generality
as the conclusion of `lem:slow-neck-region`. -/
def Sec09NeckPropertyInput : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K)
    (B δ t_end a R : ℝ) (hR : 0 < R)
    (C : CylindricalChart (M := M) (normalizedMetricAt F t_end) a R hR)
    (N : Set Cyl) (N_M : Set M) (δz : ℝ),
    0 < B → 0 < δ → 0 < δz → 0 ≤ t_end → t_end < T → 8 * B ≤ R →
    HasCylindricalTangentOfKind F K z C.quotient →
    N = {p : Cyl | |p.2| ≤ 4 * B} →
    N_M = C.chart '' N →
    {p : Cyl | |p.2| < 8 * B} ⊆ C.chart.source →
    (∀ p : Cyl, |p.2| ≤ 4 * B → C.chart (C.quotient.act p) = C.chart p) →
    coeffCkNorm 4 C.zeta {p : Cyl | |p.2| ≤ 8 * B} ≤ ENNReal.ofReal δz →
    ∀ p : Cyl, p ∈ N → ∀ t : ℝ, t ∈ Set.Icc t_end T → t < T →
      IsSpatialDeltaNeck F t (C.chart p) δ (Real.sqrt (T - t))

/-- Geometric input: the uniform `(T-t)|Rm|` bound on the material region, at the same
generality as the conclusion of `lem:slow-neck-region`. -/
def Sec09NeckCurvatureInput : Prop :=
  ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
    (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K)
    (B δ t_end a R : ℝ) (hR : 0 < R)
    (C : CylindricalChart (M := M) (normalizedMetricAt F t_end) a R hR)
    (N : Set Cyl) (N_M : Set M) (δz : ℝ),
    0 < B → 0 < δ → 0 < δz → 0 ≤ t_end → t_end < T → 8 * B ≤ R →
    HasCylindricalTangentOfKind F K z C.quotient →
    N = {p : Cyl | |p.2| ≤ 4 * B} →
    N_M = C.chart '' N →
    {p : Cyl | |p.2| < 8 * B} ⊆ C.chart.source →
    (∀ p : Cyl, |p.2| ≤ 4 * B → C.chart (C.quotient.act p) = C.chart p) →
    coeffCkNorm 4 C.zeta {p : Cyl | |p.2| ≤ 8 * B} ≤ ENNReal.ofReal δz →
    ∃ Cbound : ℝ, ∀ p : Cyl, p ∈ N → ∀ t : ℝ, t ∈ Set.Icc t_end T → t < T →
      (T - t) * flowCurvatureNorm F t (C.chart p) ≤ Cbound

/-- The patched neck statement from its two geometric facts.  This is the exact decomposition
of `LemSlowNeckRegionStatementFixed`; it does **not** assume the frozen statement. -/
theorem lemSlowNeckRegionStatementFixed_of_inputs
    (hprop : Sec09NeckPropertyInput (M := M))
    (hcurv : Sec09NeckCurvatureInput (M := M)) :
    LemSlowNeckRegionStatementFixed (M := M) := by
  intro g0 T F K z B δ t_end a R hR C N N_M δz hB hδ hδz ht0 htT hBR htan hN hNM hsrc hquot
    hzeta
  obtain ⟨Cbound, hCb⟩ :=
    hcurv g0 T F K z B δ t_end a R hR C N N_M δz hB hδ hδz ht0 htT hBR htan hN hNM hsrc
      hquot hzeta
  exact ⟨Cbound, fun p hp t ht htT' =>
    ⟨hprop g0 T F K z B δ t_end a R hR C N N_M δz hB hδ hδz ht0 htT hBR htan hN hNM hsrc
        hquot hzeta p hp t ht htT',
      hCb p hp t ht htT'⟩⟩

/-- The gap `√(8 log(1/ε))(1-√q) > C₁ + d` is attained by some `0 < ε < 1`, for every fixed
`C₁ ≥ 0`, `d > 0` and `0 < q < 1`.  This is the `ε₀` threshold of a faithful proof of
`LemSlowAccumulatedStatement`: it discharges the gap hypothesis of
`targetTube_subset_blockR_of_gap`. -/
theorem exists_eps_gap {C₁ d q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hC₁ : 0 ≤ C₁) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      Real.sqrt (8 * Real.log (1 / ε)) * (1 - Real.sqrt q) > C₁ + d := by
  have hq1' : Real.sqrt q < 1 := by
    have h := Real.sqrt_lt_sqrt (show 0 ≤ q by linarith) hq1
    simpa using h
  have hdiff : 0 < 1 - Real.sqrt q := by linarith
  let A : ℝ := (C₁ + d) / (1 - Real.sqrt q)
  have hA : 0 < A := by dsimp [A]; positivity
  let s : ℝ := max 1 (A ^ 2 / 8 + 1)
  have hs : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hsA : A ^ 2 < 8 * s := by
    have hle : A ^ 2 / 8 + 1 ≤ s := le_max_right _ _
    nlinarith
  have hsqrt : A < Real.sqrt (8 * s) := by
    rw [← Real.sqrt_sq hA.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg A) hsA
  let ε : ℝ := Real.exp (-s)
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hlog : Real.log (1 / ε) = s := by
    have hεeq : (1 : ℝ) / ε = Real.exp s := by
      dsimp [ε]
      rw [one_div, Real.exp_neg, inv_inv]
    rw [hεeq, Real.log_exp]
  refine ⟨ε, hε0, hε1, ?_⟩
  rw [hlog]
  have hAs : C₁ + d = A * (1 - Real.sqrt q) := by
    dsimp [A]
    field_simp [hdiff.ne']
  rw [hAs]
  exact mul_lt_mul_of_pos_right hsqrt hdiff

/-- `cor:nonrapid-fixed-test` from `lem:survivor-interval-chart`, the survivor selection, the
cutoff input, the patched neck lemma and the forward-heat-density input. -/
theorem corNonrapidFixedTest_of_survivor
    (hSurv : LemSurvivorIntervalChartStatement (M := M))
    (hSel : ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
      (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K)
      (quot : CylinderQuotient), HasCylindricalTangentOfKind F K z quot →
      maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 < ⊤ →
      T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal →
      IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
      FailsRapidEntropyDecay (F := F) (K := K) z →
      ∀ (Cstar u : ℝ), 0 < Cstar → 0 ≤ u → u < T →
        Sec09SurvivorSelection F K z quot Cstar u)
    (hCut : ∀ (g0 : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (T : ℝ)
      (F : FlowTo g0 T) (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K),
      maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0 < ⊤ →
      T = (maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g0).toReal →
      IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
      HasCylindricalTangent F K z →
      FailsRapidEntropyDecay (F := F) (K := K) z →
      ∀ u : ℝ, 0 ≤ u → u < T →
        ∀ D : Sec09CollarChartData F K z u, Sec09ChartCutoffData D)
    (hNeck : LemSlowNeckRegionStatementFixed (M := M))
    (hDense : Sec09ForwardHeatDensityProp (M := M)) :
    CorNonrapidFixedTestStatement (M := M) :=
  corNonrapidFixedTest_of
    (sec09NonrapidChartAndCutoff_of_survivor hSurv hSel hCut) hNeck hDense

end GenericTypeI
