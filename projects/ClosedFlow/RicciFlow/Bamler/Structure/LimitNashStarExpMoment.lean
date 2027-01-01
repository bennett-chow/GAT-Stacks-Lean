/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitNashStarFloor

/-! # The exponential moment of `f_x` on `ℛ*_s` at small scales

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (a),
l.5285–5290 (the second half of `eq_fxpinfty_bounds`), in the setting of Subsection 2.3.

`limitNashStarExpMoment` proves `LimitNashStarExpMomentStatement n` (`LimitNashKernelFloor.lean`).

1. `isOpen_smoothSlice`: below a later limit time, the slice `ℛ*_s` of the smooth set is open in
   the slice and lies in `ℛ_s` (`domain_below_of_export`, `lemma923_chart_uniform_bounded`).
2. `setLIntegral_exp_le_of_rows`: with uniform row bounds `∫ e^{f_k/2} dν_k ≤ B`
   (`rowNashBase_uniform`), the Fatou direction `setLIntegral_le_of_rows` applied to the
   continuous truncations `ψ_M(w) = min(e^{w/2}, M)` bounds `∫_G ψ_M(f_x) dν` by `B` on every
   compact `G ⊆ ℛ*_s`; inner regularity of `ν` on the Polish slice passes this to `ℛ*_s`, and
   monotone convergence in `M` gives `∫_{ℛ*_s} e^{f_x/2} dν ≤ B`.
3. Measurability comes from the continuity of `f_x` on `ℛ*_s`
   (`continuousAt_nashIntegrand_of_smooth`).

No null condition on `𝒮*` is used, nor box #6, the radius or Nash transfer, or `ℛ = ℛ*`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy
open scoped ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **`ℛ*_s` is open in the slice and lies in `ℛ_s`** below a later limit time. -/
theorem isOpen_smoothSlice {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    {s : ℝ} (hs : s ∈ L.limit.times) (t : L.limit.times) (hst : s < t) :
    IsOpen {y : L.flow.Slice ⟨s, hs⟩ | (⟨⟨s, hs⟩, y⟩ : L.flow.SpaceTime) ∈
        smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} ∧
      {y : L.flow.Slice ⟨s, hs⟩ | (⟨⟨s, hs⟩, y⟩ : L.flow.SpaceTime) ∈
        smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} ⊆
        regularSlice L.flow ⟨s, hs⟩ := by
  have hIl : ∀ t ∈ L.limit.times, ∃ r ∈ L.limit.times, r < t := by
    intro t ht
    rw [L.times_eq] at ht ⊢
    exact hS.leftOpen none t ht
  have hacc : IsLeftAccumulationTime L.limit.times s :=
    isLeftAccumulationTime_of_leftOpen (hS.ordConnected_times none) hIl hs
  have hincl := continuous_sliceInclusion L.flow ⟨s, hs⟩ hacc
  constructor
  · rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨-, U, hUo, hyU, -, hUs, -⟩ := domain_below_of_export hS hS.ordConnected_times hIn
      hS.regularPartsCompatible'
      (fun z hz hzl => lemma923_chart_uniform_bounded hS hS.ordConnected_times hIn
        hS.regularPartsCompatible' z hz hzl) _ hy
      ⟨t, L.limit.subset t.2, by simp; linarith⟩
    exact Filter.mem_of_superset ((hUo.preimage hincl).mem_nhds hyU) fun z hz => hUs hz
  · intro y hy
    exact (lemma923_chart_uniform_bounded hS hS.ordConnected_times hIn
      hS.regularPartsCompatible' _ hy ⟨t, L.limit.subset t.2, by simp; linarith⟩).1

/-- `e^a` is the supremum of its truncations `min(e^a, M)`, `M ∈ ℕ`. -/
theorem ofReal_exp_eq_iSup_min (a : ℝ) :
    ENNReal.ofReal (Real.exp a) = ⨆ M : ℕ, ENNReal.ofReal (min (Real.exp a) M) := by
  refine le_antisymm ?_ (iSup_le fun M => ENNReal.ofReal_le_ofReal (min_le_left _ _))
  obtain ⟨M, hM⟩ := exists_nat_ge (Real.exp a)
  exact le_iSup_of_le M (le_of_eq (by rw [min_eq_left hM]))

/-- **The exponential moment on `ℛ*_s` from uniform row bounds.** If for large `k` the rows have
`∫ e^{f_k/2} dν_k ≤ B`, then `∫_S e^{f_∞/2} dν ≤ B` for every measurable `S ⊆ ℛ_s ∩ ℛ*_s`. -/
theorem setLIntegral_exp_le_of_rows {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (t' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).times)
    (x' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.Slice (t' o))
    (hconv : L.C.PointConvergesWithin t' x' ∅)
    (τ : ℝ) (hτ : 0 < τ) (hbase : (t' none : ℝ) - τ ∈ L.limit.times) (B : ℝ)
    (hrow : ∀ᶠ k in atTop, ∀ hk : 0 < τ ∧
        ((t' (some k) : ℝ) - τ ∈ (pairFamily L.toSmoothSeq Tinf L.limit (some k)).times),
      NashBaseBounds (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow n
        ⟨t' (some k), x' (some k)⟩ τ hk B)
    (S : Set (L.flow.Slice ⟨_, hbase⟩)) (hSm : MeasurableSet S)
    (hSR : S ⊆ regularSlice L.flow ⟨_, hbase⟩)
    (hSs : ∀ y ∈ S, (⟨⟨_, hbase⟩, y⟩ : L.flow.SpaceTime) ∈
      smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible') :
    ∫⁻ y in S, ENNReal.ofReal
        (Real.exp (nashIntegrand L.flow n ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ y / 2))
      ∂nashBaseMeasure L.flow ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ ≤ ENNReal.ofReal B := by
  set ν := nashBaseMeasure L.flow ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ with hν
  set f := nashIntegrand L.flow n ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ with hf
  have := nashBaseMeasure_isFiniteMeasure L.flow ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩
  have hfc : ContinuousOn f S := fun y hy =>
    (continuousAt_nashIntegrand_of_smooth L hS hIn t' x' τ hτ hbase y (hSR hy)
      (hSs y hy)).continuousWithinAt
  have hfm : AEMeasurable f (ν.restrict S) := hfc.aemeasurable hSm
  -- each truncation `min(e^{f/2}, M)` is bounded by `B` on `S`
  have htr : ∀ M : ℕ, ∫⁻ y in S, ENNReal.ofReal (min (Real.exp (f y / 2)) M) ∂ν ≤
      ENNReal.ofReal B := by
    intro M
    have hrowM : ∀ᶠ k in atTop, ∀ hk : 0 < τ ∧
        ((t' (some k) : ℝ) - τ ∈ (pairFamily L.toSmoothSeq Tinf L.limit (some k)).times),
        ∫⁻ z, ENNReal.ofReal ((fun w => min (Real.exp (w / 2)) (M : ℝ)) (nashIntegrand
            (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow
            n ⟨t' (some k), x' (some k)⟩ τ hk z))
          ∂nashBaseMeasure (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow
            ⟨t' (some k), x' (some k)⟩ τ hk ≤ ENNReal.ofReal B := by
      filter_upwards [hrow] with k hk
      intro hk'
      obtain ⟨-, hi, hle⟩ := hk hk'
      refine le_trans (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun z => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal hle
    have hG : ∀ G : Set (L.flow.Slice ⟨_, hbase⟩), IsCompact G → G ⊆ S →
        ∫⁻ y in G, ENNReal.ofReal (min (Real.exp (f y / 2)) M) ∂ν ≤ ENNReal.ofReal B :=
      fun G hGc hGS => setLIntegral_le_of_rows
        (box210ChartVolumeLower_of_chartVolume box210ChartVolume) L hS hIn t' x' hconv τ hτ
        hbase (fun w => min (Real.exp (w / 2)) (M : ℝ)) (by fun_prop) _ hrowM G hGc
        (hGS.trans hSR) (fun y hy => hSs y (hGS hy))
    refine ENNReal.le_of_forall_pos_le_add fun e he _ => ?_
    have he' : (0 : ℝ) < e := he
    have hε : ENNReal.ofReal ((e : ℝ) / (M + 1)) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
    obtain ⟨G, hGS, hGc, hGμ⟩ := hSm.exists_isCompact_sdiff_lt (μ := ν) (measure_ne_top ν _) hε
    calc ∫⁻ y in S, ENNReal.ofReal (min (Real.exp (f y / 2)) M) ∂ν
        ≤ ∫⁻ y in G ∪ S \ G, ENNReal.ofReal (min (Real.exp (f y / 2)) M) ∂ν := by
          rw [union_sdiff_cancel hGS]
      _ ≤ ∫⁻ y in G, ENNReal.ofReal (min (Real.exp (f y / 2)) M) ∂ν +
          ∫⁻ y in S \ G, ENNReal.ofReal (min (Real.exp (f y / 2)) M) ∂ν :=
          lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal B + ∫⁻ _ in S \ G, ENNReal.ofReal M ∂ν := by
          gcongr with y
          · exact hG G hGc hGS
          · exact min_le_right _ _
      _ ≤ ENNReal.ofReal B + e := by
          gcongr
          rw [setLIntegral_const]
          calc ENNReal.ofReal M * ν (S \ G)
              ≤ ENNReal.ofReal M * ENNReal.ofReal ((e : ℝ) / (M + 1)) := by gcongr
            _ = ENNReal.ofReal (M * ((e : ℝ) / (M + 1))) := by
                rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            _ ≤ ENNReal.ofReal e := by
                refine ENNReal.ofReal_le_ofReal ?_
                rw [mul_div_assoc', div_le_iff₀ (by positivity)]
                nlinarith
            _ = e := ENNReal.ofReal_coe_nnreal
  -- monotone convergence in `M`
  have hmono : ∀ᵐ y ∂ν.restrict S, Monotone fun M : ℕ =>
      ENNReal.ofReal (min (Real.exp (f y / 2)) M) := Eventually.of_forall fun y M N hMN =>
    ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hMN))
  have hmeas : ∀ M : ℕ, AEMeasurable
      (fun y => ENNReal.ofReal (min (Real.exp (f y / 2)) M)) (ν.restrict S) := fun M =>
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((hfm.div_const 2).exp).min aemeasurable_const)
  calc ∫⁻ y in S, ENNReal.ofReal (Real.exp (f y / 2)) ∂ν
      = ∫⁻ y in S, ⨆ M : ℕ, ENNReal.ofReal (min (Real.exp (f y / 2)) M) ∂ν := by
        simp_rw [← ofReal_exp_eq_iSup_min]
    _ = ⨆ M : ℕ, ∫⁻ y in S, ENNReal.ofReal (min (Real.exp (f y / 2)) M) ∂ν :=
        lintegral_iSup' hmeas hmono
    _ ≤ ENNReal.ofReal B := iSup_le htr

/-- **`LimitNashStarExpMomentStatement n`** (Bamler III, `eq_fxpinfty_bounds`, second half). -/
theorem limitNashStarExpMoment (n : ℕ) [NeZero n] : LimitNashStarExpMomentStatement n := by
  intro Y₀ τ₀ Tinf L hS hIn x _
  let d : ∀ k : ℕ, (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow.SpaceTime := fun k =>
    ⟨⟨_, (hIn (some k)).nonempty.some_mem⟩,
      Classical.choice ((pairFamily L.toSmoothSeq Tinf L.limit (some k)).nonempty_slice _)⟩
  obtain ⟨xs, hxs⟩ := hS.exists_pointConvergesWithin_extend x d
  obtain ⟨a, ha, hax⟩ := hS.leftOpen none x.time (L.limit.subset x.time.2)
  have ha' : a ∈ L.limit.times := by rw [L.times_eq]; exact ha
  let t' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).times := fun o =>
    (extend (P := pairFamily L.toSmoothSeq Tinf L.limit) x xs o).time
  let x' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.Slice (t' o) :=
    fun o => (extend (P := pairFamily L.toSmoothSeq Tinf L.limit) x xs o).point
  have hconv : L.C.PointConvergesWithin t' x' ∅ := hxs
  have hat : a < (t' none : ℝ) := hax
  obtain ⟨B, -, hrow⟩ := rowNashBase_uniform L hS t' x' hconv ha' hat
  refine ⟨((x.time : ℝ) - a) / 2, by linarith, fun τ hτ hτlt hs => ?_⟩
  have hrowτ : ∀ᶠ k in atTop, ∀ hk : 0 < τ ∧
      ((t' (some k) : ℝ) - τ ∈ (pairFamily L.toSmoothSeq Tinf L.limit (some k)).times),
      NashBaseBounds (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow n
        ⟨t' (some k), x' (some k)⟩ τ hk B :=
    hrow.mono fun k hk => hk τ hτ hτlt.le
  obtain ⟨hSo, hSR⟩ := isOpen_smoothSlice L hS hIn hs x.time (sub_lt_self _ hτ)
  set S : Set (L.flow.Slice ⟨_, hs⟩) := {y | (⟨⟨_, hs⟩, y⟩ : L.flow.SpaceTime) ∈
    smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} with hSdef
  have hle := setLIntegral_exp_le_of_rows L hS hIn t' x' hconv τ hτ hs B hrowτ S
    hSo.measurableSet hSR (fun _ hy => hy)
  have hμ : (nashMeasure L.flow x τ hτ.le hs).restrict S =
      (nashBaseMeasure L.flow ⟨t' none, x' none⟩ τ ⟨hτ, hs⟩).restrict S := by
    unfold nashBaseMeasure nashMeasure
    exact (Measure.restrict_restrict_of_subset hSR).symm
  have hfc : ContinuousOn
      (nashIntegrand L.flow n ⟨t' none, x' none⟩ τ ⟨hτ, hs⟩) S := fun y hy =>
    (continuousAt_nashIntegrand_of_smooth L hS hIn t' x' τ hτ hs y (hSR hy) hy).continuousWithinAt
  rw [IntegrableOn, hμ]
  refine ⟨((hfc.div_const 2).rexp).aestronglyMeasurable hSo.measurableSet, ?_⟩
  refine (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun y => (Real.exp_pos _).le)).2 ?_
  exact hle.trans_lt ENNReal.ofReal_lt_top

end RicciFlow.Bamler.Structure
