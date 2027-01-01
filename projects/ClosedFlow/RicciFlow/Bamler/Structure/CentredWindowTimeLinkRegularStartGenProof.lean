/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowTimeLinkGenSplit
import RicciFlow.Bamler.Structure.LimitNashLocalGaussian
import RicciFlow.Bamler.MetricFlow.KernelComparison
import RicciFlow.Bamler.MetricFlow.NaturalConvergence

/-! # (TL-a-Gen) the closed start of a regular chart is a regular time

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7131. Target: the child (TL-a-Gen)
`CentredWindowTimeLinkRegularStartStatementGen` (`CentredWindowTimeLinkGenSplit.lean:80`, J371),
job J384. It is proved here from the binders, with no regularity input: neither backward
pseudolocality nor Bamler II Theorem 9.31(c) is needed.

## Why a chart cannot start at a closed time inside the time domain

Condition (2) of a regular chart (`RegularChart.isOpenEmbedding`) makes the image of
`M' × I'` open in the natural topology (journal Definition 3.32). An open set around
`x ∈ 𝒳_t` contains every small parabolic ball `P*(x; r')`. In an `H`-concentrated flow,
whenever `t` is a left accumulation time of the time domain, every such ball contains a point
at an earlier time: take `s < t` with `H (t - s) < r'^2` and an `H`-centre `z ∈ 𝒳_s` of `x`;
then `d_{W_1}(ν_{x; t - r'^2}, ν_{z; t - r'^2}) ≤ d_{W_1}(ν_{x; s}, δ_z) ≤ √(H (t - s)) < r'`
(`wassersteinOnePrimal_kernel_mono_of_terminal_times`,
`wassersteinOnePrimal_dirac_kernel_le_of_isHCenter`). So `I'` has a time below `t`
(`regularChart_exists_time_lt_of_isHConcentrated`), and with `[t, -1/2] ⊆ I'` the interval `I'`
is a neighbourhood of `t`, which makes `c''(b, t)` regular.

For (TL-a-Gen) the limit `R` has `R.times = Iic 0` and is `H_n`-concentrated
(`IsLimitRowSlabLimit`, fields 2 and 4), and `t < -1/2 < 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Every small parabolic ball reaches into the past.** In an `H`-concentrated metric flow, if
`t(x)` is a left accumulation time of the time domain, then `P*(x; r)` contains a point at a time
`< t(x)`: an `H`-centre of `x` at a time `s` with `H (t - s) < r^2`. -/
theorem exists_mem_parabolicBall_time_lt {I : Set ℝ} {F : MetricFlow.{u} I} {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (x : F.SpaceTime) (r : ℝ≥0) (hr : 0 < r)
    (hb : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I) (hleft : IsLeftAccumulationTime I x.time) :
    ∃ y ∈ F.parabolicBall x r hb, (y.time : ℝ) < x.time := by
  have hr' : (0 : ℝ) < r := hr
  have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  have hH : (0 : ℝ) < (H : ℝ) + 1 := by linarith [H.coe_nonneg]
  obtain ⟨s₁, hs₁I, hs₁l, hs₁u⟩ := hleft ((r : ℝ) ^ 2 / ((H : ℝ) + 1)) (by positivity)
  have hdiv : (r : ℝ) ^ 2 / ((H : ℝ) + 1) ≤ (r : ℝ) ^ 2 :=
    div_le_self hr2.le (by linarith [H.coe_nonneg])
  let s₀' : I := ⟨(x.time : ℝ) - (r ^ 2 : ℝ≥0), hb⟩
  let s₁' : I := ⟨s₁, hs₁I⟩
  have h01 : s₀' ≤ s₁' := by
    change (x.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ≤ s₁
    push_cast
    linarith
  have h1t : s₁' ≤ x.time := by
    change s₁ ≤ (x.time : ℝ)
    linarith
  obtain ⟨z, hz⟩ := F.exists_isHCenter hF s₁' x.time h1t x.point
  refine ⟨⟨s₁', z⟩, ⟨h01, ?_, ?_⟩, hs₁u⟩
  · change s₁ ≤ (x.time : ℝ) + ((r ^ 2 : ℝ≥0) : ℝ)
    push_cast
    linarith
  · have hmono := F.wassersteinOnePrimal_kernel_mono_of_terminal_times s₀' s₁' x.time s₁' h01 h1t
      le_rfl x.point z
    rw [kernelProbability_self] at hmono
    have hc := wassersteinOnePrimal_dirac_kernel_le_of_isHCenter F s₁' x.time h1t x.point z z hz
    rw [edist_self, zero_add, ProbabilityMeasure.wassersteinOnePrimal_comm] at hc
    refine (hmono.trans hc).trans_lt ?_
    have hts : 0 ≤ (x.time : ℝ) - s₁ := by linarith
    have hprod : (H : ℝ) * ((x.time : ℝ) - s₁) < (r : ℝ) ^ 2 := by
      have h1 : (H : ℝ) * ((x.time : ℝ) - s₁) ≤ (H : ℝ) * ((r : ℝ) ^ 2 / ((H : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) H.coe_nonneg
      have h2 : (H : ℝ) * ((r : ℝ) ^ 2 / ((H : ℝ) + 1)) < (r : ℝ) ^ 2 := by
        rw [mul_div_assoc', div_lt_iff₀ hH]
        nlinarith [H.coe_nonneg]
      linarith
    have hnn : 0 ≤ (H : ℝ) * ((x.time : ℝ) - s₁) := mul_nonneg H.coe_nonneg hts
    change ENNReal.ofReal ((H : ℝ) * ((x.time : ℝ) - s₁)) ^ (1 / (2 : ℝ)) < ((r : ℝ≥0) : ℝ≥0∞)
    rw [ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num), ← Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hr', Real.sqrt_lt' hr']
    exact hprod

/-- **A regular chart has a time below each of its times at a left accumulation time** of an
`H`-concentrated flow: its image is open in the natural topology (condition (2)), and every
open set around a chart point reaches into the past (`exists_mem_parabolicBall_time_lt`). -/
theorem regularChart_exists_time_lt_of_isHConcentrated {I : Set ℝ} {F : MetricFlow.{u} I}
    {H : ℝ≥0} (hF : F.IsHConcentrated H) (φ : F.RegularChart) (b : φ.Carrier) {t : ℝ}
    (ht : t ∈ φ.times) (hleft : IsLeftAccumulationTime I t) : ∃ s ∈ φ.times, s < t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r, hr, hball⟩ := (F.isOpen_natural_iff _).1 φ.isOpen_range_toSpaceTime
    (φ.toSpaceTime (b, ⟨t, ht⟩)) ⟨_, rfl⟩
  obtain ⟨r', hr', hle, hb⟩ := F.exists_parabolicRadius_le (φ.toSpaceTime (b, ⟨t, ht⟩)) hleft r hr
  obtain ⟨y, hy, hyt⟩ := exists_mem_parabolicBall_time_lt hF (φ.toSpaceTime (b, ⟨t, ht⟩)) r' hr'
    hb hleft
  obtain ⟨p, hp⟩ := hball r' hr' hle hb hy
  have hge := hcon p.2 p.2.2
  rw [← hp] at hyt
  simp only [RegularChart.toSpaceTime_time] at hyt
  linarith

/-- **(TL-a-Gen) holds.** The limit `R` is `H_n`-concentrated with `R.times = Iic 0`
(`IsLimitRowSlabLimit`), so the chart `c''` has a time `s < t`
(`regularChart_exists_time_lt_of_isHConcentrated`); with `[t, -1/2] ⊆ I'` this makes `I'` a
neighbourhood of `t`, and `c''(b, t)` is regular (`RegularChart.isRegularPoint`). -/
theorem centredWindowTimeLinkRegularStartGen {n : ℕ} :
    CentredWindowTimeLinkRegularStartStatementGen.{u} E n := by
  intro _ _hP161 _hdim _h2n _ _A _X _y _s _p _B _δ _D _h _Y _hent _φ R _C hlim _hRm _κ _hκ _c₀ _q₀
    _hq₀ _hc₀d _hc₀t _hconv _κ' _hκ' _c _q _hq _yinf _hcd _hint _hx _hsm _hid _hzero _htie _hfib
    _hsurv _Lc _hreach _ψ _hψ _yS _hcl _hgr _hhe _ξ _hξ _u' _Ψ _htie' _hS _q' c'' b t ht h₁ htw
    _hIcc _hend
  have hT : R.times = Iic 0 := hlim.2.1
  have hF := (hlim.2.2.2.1 ∅ (empty_subset _)).concentrated
  have hleft : IsLeftAccumulationTime R.times t := fun ε hε =>
    ⟨t - ε / 2, by rw [hT]; exact mem_Iic.2 (by linarith [htw.2]), by linarith, by linarith⟩
  obtain ⟨s', hs', hst⟩ := regularChart_exists_time_lt_of_isHConcentrated hF c'' b ht hleft
  have hsub : Icc s' (-1 / 2) ⊆ c''.times := c''.ordConnected_times.out hs' h₁
  exact c''.isRegularPoint (b, ⟨t, ht⟩)
    (mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (Icc_mem_nhds hst htw.2) hsub))

/-- **(SR-3-Gen) over (TL-b-Gen) alone**: (TL-a-Gen) is proved
(`centredWindowTimeLinkRegularStartGen`). -/
theorem centredWindowTimeLinkGen_of_approach {n : ℕ}
    (hb : CentredWindowTimeLinkApproachStatementGen.{u} E n) :
    CentredWindowTimeLinkStatementGen.{u} E n :=
  centredWindowTimeLinkGen_of_children centredWindowTimeLinkRegularStartGen hb

end RicciFlow.Bamler.Structure
