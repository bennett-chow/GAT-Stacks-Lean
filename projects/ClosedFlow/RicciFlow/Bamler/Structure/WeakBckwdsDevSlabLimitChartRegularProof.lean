/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabWorldlineChartProof
import RicciFlow.Bamler.Structure.LimitRowChartTimesNontrivialProof
import RicciFlow.Bamler.MetricFlow.KernelAmbientApproximation
import RicciFlow.Bamler.MetricFlow.KernelTimeTransfer

/-! # (a-2-i) chart points of the slab limit are regular (J544)

Proof of the frozen `WeakBckwdsDevSlabLimitChartRegularStatement`
(`WeakBckwdsDevSlabWorldlineChartProof.lean`), Bamler III, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo` (lines 7186–7199), with Bamler II
Definitions 3.24, 3.32 (`H`-centres, natural topology) and 9.11 (regular points).

The statement needs no static structure of the limit: in an `H`-concentrated metric flow with
a full-support conjugate heat flow, every chart point at a time `s` with times of `I` on both
sides of `s` is regular.

* *Earlier time* (`RegularChart.exists_lt_time_of_isHConcentrated`): the argument of
  `RegularChart.exists_ne_time_of_isHConcentrated`. The chart image contains a parabolic ball
  `P(x; r)`; an `H`-centre of `x` at time `s - δ` lies in it.
* *Later time* (`RegularChart.exists_gt_time_of_isHConcentrated`): the ball
  `B = B̄(x, r/4)` has mass `m > 0` under `μ_s` (full support). By the reproduction formula
  `μ_s(B) = ∫ ν_{y;s}(B) dμ_t(y)` some `y` at a time `t ∈ (s, s + δ]` has
  `ν_{y;s}(B) ≥ m/2`, so `d_{W₁}(ν_{y;s}, δ_x) < r` (`H`-concentration,
  `wassersteinOnePrimal_kernel_dirac_lt_of_ball_mass`), and by `W₁`-monotonicity
  `(t, y) ∈ P(x; r)` lies in the chart image, at the chart time `t > s`.
* The chart times are an interval containing times on both sides of `s`, hence a neighbourhood
  of `s`, and `x` is regular (Definition 9.11).

For the slab limit, `ℛ.times = (-∞, 0]`, the flow is `Hₙ`-concentrated
(`CompactnessBounds.concentrated`) and the pair measure has full support; a chart time
`s∞ ∈ [-131, -1]` has times of `(-∞, 0]` on both sides.

No lemma proved through `LemWeakBckwdsPseudo`, (WC1), (WC2), (PW-*), (K′), (D), (D-K), (K1),
(K1-a), (SC) or (FX) is used; no row hypothesis enters beyond `IsLimitRowSlabLimit`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Generic metric-flow steps -/

/-- **A regular chart of a concentrated flow has an earlier chart time**: the argument of
`RegularChart.exists_ne_time_of_isHConcentrated`, recording `t < s`. -/
theorem RegularChart.exists_lt_time_of_isHConcentrated {I : Set ℝ} {F : MetricFlow.{u} I}
    {H : ℝ≥0} (hF : F.IsHConcentrated H) (c : F.RegularChart) {s : ℝ} (hs : s ∈ c.times)
    (hI : ∀ t ≤ s, t ∈ I) (q : c.Carrier) : ∃ t ∈ c.times, t < s := by
  set x : F.SpaceTime := c.toSpaceTime (q, ⟨s, hs⟩)
  have hx : (x.time : ℝ) = s := rfl
  obtain ⟨r, hr, hball⟩ :=
    (F.isOpen_natural_iff _).1 c.isOpen_range_toSpaceTime x ⟨(q, ⟨s, hs⟩), rfl⟩
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set δ : ℝ := (r : ℝ) ^ 2 / ((H : ℝ) + 1) with hδdef
  have hH : (0 : ℝ) ≤ H := H.2
  have hδ : 0 < δ := by positivity
  have hδr : δ ≤ (r : ℝ) ^ 2 := div_le_self (sq_nonneg _) (by linarith)
  have hHδ : (H : ℝ) * δ < (r : ℝ) ^ 2 := by
    rw [hδdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hr']
  have hr2 : ((r ^ 2 : ℝ≥0) : ℝ) = (r : ℝ) ^ 2 := NNReal.coe_pow r 2
  have hb : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I := hI _ (by rw [hx, hr2]; nlinarith)
  let τ : I := ⟨s - δ, hI _ (by linarith)⟩
  let b : I := ⟨(x.time : ℝ) - (r ^ 2 : ℝ≥0), hb⟩
  have hbτ : b ≤ τ := by
    change (x.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ s - δ
    rw [hx, hr2]
    linarith
  have hτx : τ ≤ x.time := by
    change s - δ ≤ (x.time : ℝ)
    rw [hx]
    linarith
  obtain ⟨z, hz⟩ := F.exists_isHCenter hF τ x.time hτx x.point
  have hy : (⟨τ, z⟩ : F.SpaceTime) ∈ F.parabolicBall x r hb := by
    refine ⟨hbτ, ?_, ?_⟩
    · change s - δ ≤ (x.time : ℝ) + (r ^ 2 : ℝ≥0)
      rw [hx, hr2]
      nlinarith
    · refine (F.wassersteinOnePrimal_kernel_mono_of_terminal_times b τ x.time τ hbτ hτx le_rfl
        x.point z).trans_lt ?_
      rw [kernelProbability_self_u, wassersteinOnePrimal_comm]
      refine (F.wassersteinOnePrimal_le_of_isHCenter τ x.time hτx hz).trans_lt ?_
      have htime : (x.time : ℝ) - (τ : ℝ) = δ := by
        change (x.time : ℝ) - (s - δ) = δ
        rw [hx]
        ring
      rw [htime, ENNReal.ofReal_lt_iff_lt_toReal (Real.sqrt_nonneg _) ENNReal.coe_ne_top,
        ENNReal.coe_toReal]
      rw [Real.sqrt_lt' hr']
      exact hHδ
  obtain ⟨⟨q', t'⟩, hyq⟩ := hball r hr le_rfl hb hy
  refine ⟨t', t'.2, ?_⟩
  have ht' : (t' : ℝ) = s - δ := congrArg (fun w : F.SpaceTime => (w.time : ℝ)) hyq
  rw [ht']
  linarith

/-- **A regular chart of a concentrated flow with a full-support conjugate heat flow has a
later chart time**, provided `I` has times arbitrarily close to `s` on the right. -/
theorem RegularChart.exists_gt_time_of_isHConcentrated {I : Set ℝ} {F : MetricFlow.{u} I}
    {H : ℝ≥0} (hF : F.IsHConcentrated H) (μ : F.ConjugateHeatFlow)
    (hsupp : ∀ τ, (μ.probability τ : Measure (F.Slice τ)).support = univ)
    (c : F.RegularChart) {s : ℝ} (hs : s ∈ c.times) (hI : ∀ t ≤ s, t ∈ I)
    (hlater : ∀ δ > 0, ∃ t ∈ I, s < t ∧ t ≤ s + δ) (q : c.Carrier) :
    ∃ t ∈ c.times, s < t := by
  set x : F.SpaceTime := c.toSpaceTime (q, ⟨s, hs⟩)
  have hx : (x.time : ℝ) = s := rfl
  obtain ⟨r, hr, hball⟩ :=
    (F.isOpen_natural_iff _).1 c.isOpen_range_toSpaceTime x ⟨(q, ⟨s, hs⟩), rfl⟩
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr2 : ((r ^ 2 : ℝ≥0) : ℝ) = (r : ℝ) ^ 2 := NNReal.coe_pow r 2
  have hb : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I := hI _ (by rw [hx, hr2]; nlinarith)
  -- the ball `B̄(x, r/4)` has positive `μ_s`-mass
  set B : Set (F.Slice x.time) := Metric.closedBall x.point ((r : ℝ) / 4) with hBdef
  set m : ℝ≥0∞ := (μ.probability x.time : Measure (F.Slice x.time)) B with hmdef
  have hm0 : 0 < m := by
    have hmem : x.point ∈ (μ.probability x.time : Measure (F.Slice x.time)).support := by
      rw [hsupp]
      exact mem_univ _
    exact (Measure.mem_support_iff_forall _).1 hmem B
      (Metric.closedBall_mem_nhds _ (by positivity))
  have hmtop : m ≠ ⊤ := measure_ne_top _ _
  set β : ℝ≥0∞ := m / 2 with hβdef
  have hβtop : β ≠ ⊤ := ENNReal.div_ne_top hmtop two_ne_zero
  have hβ0 : 0 < β.toReal :=
    ENNReal.toReal_pos (ENNReal.half_pos hm0.ne').ne' hβtop
  set c₀ : ℝ := β.toReal * ((r : ℝ) / 4) ^ 2 with hc₀def
  have hc₀ : 0 < c₀ := by positivity
  have hH : (0 : ℝ) ≤ H := H.2
  set δ : ℝ := min ((r : ℝ) ^ 2)
    (min (c₀ / (2 * ((H : ℝ) + 1))) ((r : ℝ) ^ 2 / (8 * ((H : ℝ) + 1)))) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨t, htI, hst, htδ⟩ := hlater δ hδ
  let T : I := ⟨t, htI⟩
  have hxT : x.time ≤ T := by
    change (x.time : ℝ) ≤ t
    rw [hx]
    exact hst.le
  have hts : (T : ℝ) - (x.time : ℝ) ≤ δ := by
    change t - (x.time : ℝ) ≤ δ
    rw [hx]
    linarith
  have hts0 : 0 ≤ (T : ℝ) - (x.time : ℝ) := by
    change 0 ≤ t - (x.time : ℝ)
    rw [hx]
    linarith
  have hHt : (H : ℝ) * ((T : ℝ) - (x.time : ℝ)) ≤ (H : ℝ) * δ :=
    mul_le_mul_of_nonneg_left hts hH
  have hHc : (H : ℝ) * δ < c₀ := by
    have h1 : δ ≤ c₀ / (2 * ((H : ℝ) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : (H : ℝ) * (c₀ / (2 * ((H : ℝ) + 1))) < c₀ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    exact (mul_le_mul_of_nonneg_left h1 hH).trans_lt h2
  have hHr : (H : ℝ) * δ < ((r : ℝ) / 2) ^ 2 := by
    have h1 : δ ≤ (r : ℝ) ^ 2 / (8 * ((H : ℝ) + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (H : ℝ) * ((r : ℝ) ^ 2 / (8 * ((H : ℝ) + 1))) < ((r : ℝ) / 2) ^ 2 := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [sq_pos_of_pos hr']
    exact (mul_le_mul_of_nonneg_left h1 hH).trans_lt h2
  -- a point `y` at time `t` with `ν_{y;s}(B) ≥ m/2`
  obtain ⟨y, hy⟩ : ∃ y : F.Slice T, β ≤ F.kernel x.time T hxT y B := by
    by_contra hcon
    push Not at hcon
    have hle : m ≤ β := by
      calc m = (F.kernel x.time T hxT ∘ₘ (μ.probability T : Measure (F.Slice T))) B := by
            rw [hmdef, ← μ.reproduction x.time T hxT]
        _ = ∫⁻ y, F.kernel x.time T hxT y B ∂(μ.probability T : Measure (F.Slice T)) :=
            Measure.bind_apply Metric.isClosed_closedBall.measurableSet (Kernel.aemeasurable _)
        _ ≤ ∫⁻ _, β ∂(μ.probability T : Measure (F.Slice T)) :=
            lintegral_mono fun y => (hcon y).le
        _ = β := by simp
    exact absurd hle (not_le.2 (ENNReal.half_lt_self hm0.ne' hmtop))
  have hsmall : ENNReal.ofReal ((H : ℝ) * ((T : ℝ) - (x.time : ℝ))) <
      β * ENNReal.ofReal ((r : ℝ) / 4) ^ 2 := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_toReal hβtop,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact (ENNReal.ofReal_lt_ofReal_iff hc₀).2 (hHt.trans_lt hHc)
  have hroot : Real.sqrt ((H : ℝ) * ((T : ℝ) - (x.time : ℝ))) < (r : ℝ) / 2 := by
    rw [Real.sqrt_lt' (by positivity)]
    exact hHt.trans_lt hHr
  have hW := F.wassersteinOnePrimal_kernel_dirac_lt_of_ball_mass hF x.time T hxT y x.point hr'
    hy hsmall hroot
  let b : I := ⟨(x.time : ℝ) - (r ^ 2 : ℝ≥0), hb⟩
  have hbx : b ≤ x.time := by
    change (x.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ x.time
    exact sub_le_self _ (NNReal.coe_nonneg _)
  have hyb : (⟨T, y⟩ : F.SpaceTime) ∈ F.parabolicBall x r hb := by
    refine ⟨hbx.trans hxT, ?_, ?_⟩
    · change t ≤ (x.time : ℝ) + (r ^ 2 : ℝ≥0)
      rw [hx, hr2]
      linarith [min_le_left ((r : ℝ) ^ 2)
        (min (c₀ / (2 * ((H : ℝ) + 1))) ((r : ℝ) ^ 2 / (8 * ((H : ℝ) + 1))))]
    · refine (F.wassersteinOnePrimal_kernel_le_dirac_intermediate b x.time T hbx hxT x.point
        y).trans_lt ?_
      rw [wassersteinOnePrimal_comm, ← ENNReal.ofReal_coe_nnreal]
      exact hW
  obtain ⟨⟨q', t'⟩, hyq⟩ := hball r hr le_rfl hb hyb
  refine ⟨t', t'.2, ?_⟩
  have ht' : (t' : ℝ) = t := congrArg (fun w : F.SpaceTime => (w.time : ℝ)) hyq
  rw [ht']
  exact hst

/-- **Chart points of a concentrated full-support flow are regular** at a time with times of
`I` on both sides (Bamler II Definition 9.11). -/
theorem RegularChart.isRegularPoint_of_isHConcentrated {I : Set ℝ} {F : MetricFlow.{u} I}
    {H : ℝ≥0} (hF : F.IsHConcentrated H) (μ : F.ConjugateHeatFlow)
    (hsupp : ∀ τ, (μ.probability τ : Measure (F.Slice τ)).support = univ)
    (c : F.RegularChart) {s : ℝ} (hs : s ∈ c.times) (hI : ∀ t ≤ s, t ∈ I)
    (hlater : ∀ δ > 0, ∃ t ∈ I, s < t ∧ t ≤ s + δ) (q : c.Carrier) :
    c.toSpaceTime (q, ⟨s, hs⟩) ∈ F.regularPart := by
  obtain ⟨t₁, ht₁, h₁⟩ := RegularChart.exists_lt_time_of_isHConcentrated hF c hs hI q
  obtain ⟨t₂, ht₂, h₂⟩ :=
    RegularChart.exists_gt_time_of_isHConcentrated hF μ hsupp c hs hI hlater q
  refine ⟨c, ?_, ⟨(q, ⟨s, hs⟩), rfl⟩⟩
  exact mem_nhdsWithin_of_mem_nhds
    (mem_of_superset (Icc_mem_nhds h₁ h₂) (c.ordConnected_times.out ht₁ ht₂))

/-! ## The frozen statement -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(a-2-i), proved**: chart points of the slab limit at a chart time `s∞ ∈ [-131, -1]` are
regular. -/
theorem weakBckwdsDevSlabLimitChartRegular :
    WeakBckwdsDevSlabLimitChartRegularStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim c slim hslim hslI x
  have hT : Rl.times = Iic 0 := hlim.2.1
  have hconc := (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated
  have hsI : ∀ τ ≤ slim, τ ∈ Rl.times := fun τ hτ => by
    rw [hT]
    exact mem_Iic.2 (by linarith [hslI.2])
  have hlater : ∀ δ > 0, ∃ τ ∈ Rl.times, slim < τ ∧ τ ≤ slim + δ := fun δ hδ =>
    ⟨slim + min δ 1, by rw [hT]; exact mem_Iic.2 (by linarith [min_le_right δ 1, hslI.2]),
      by linarith [lt_min hδ one_pos], by linarith [min_le_left δ 1]⟩
  exact RegularChart.isRegularPoint_of_isHConcentrated hconc Rl.conjugate Rl.fullSupport c
    hslim hsI hlater x

end RicciFlow.Bamler.Structure
