/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedStarCoverTransportProof
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSetting
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel
import RicciFlow.Bamler.MetricFlow.RegularChartTimeRestriction
import RicciFlow.Bamler.MetricFlow.FlowIsometryRegularChart
import RicciFlow.Bamler.MetricFlow.FlowIsometryTopology

/-! # Children (RT-a) and (RT-b) of `NoncollapsedSpacetimeStarCoverFinite`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the reduction to `T_∞ > 1` by parabolic
rescaling in the setting of Subsection `subsec_setup_limit` (l.4471–4480); `P*` is
Definition 9.2 of Bamler II, parabolic rescaling is Lemma 3.4 of Bamler II.

* `noncollapsedStarCoverToRescale` proves the frozen child (RT-a)
  `NoncollapsedStarCoverToRescaleStatement` of `NoncollapsedStarCoverTransportProof.lean`, with
  no children: the time sets `L'.limit.times = (-λ² T_∞, 0)` and `λ² (-T_∞, 0)` agree, so the
  identification `ι.iso` is a flow isometry between restrictions to the full time set; regular
  points, `P*` and the cover are carried through it.
* `metricFlowStarCoverRescale_of_children` closes the frozen child (RT-b)
  `MetricFlowStarCoverRescaleStatement` over (RT-b-1) `MetricFlowRescaleStarNeighborhoodStatement`
  (`P*` under rescaling) and (RT-b-2) `MetricFlowRescaleRegularStatement` (regular points of the
  rescaled flow are regular in the original flow).
* `noncollapsedSpacetimeStarCoverFinite_of_rescaleChildren` gives (F) over Assumption 15.6 at
  `Δ = 4`, (W), (R1), (RT-b-1) and (RT-b-2).

No route through hstar (`NashRowStarCoverStatement'`), `NashTransferCoreStatement'`,
`NashRowOriginalRadius*`, `Lem_tdrrm`(g), `BoxesTwoSixteenEighteenSweep`, `NashRowStarCoverGlue` or
`Box*Closure` lemmas.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

open RowBridgeStarTransportOnAux

namespace NoncollapsedStarCoverRescaleAux

/-- `λ² (-T_∞, 0) ⊆ (-λ² T_∞, 0)` (the converse of `limitTimes_ofReal_sq_mul_subset`). -/
theorem parabolicTimes_subset_limitTimes_ofReal_sq_mul (Tinf : ℝ≥0∞) (lam : ℝ≥0)
    [NeZero lam] :
    parabolicTimes (limitTimes Tinf) lam 0 ⊆
      limitTimes (ENNReal.ofReal ((lam : ℝ) ^ 2) * Tinf) := by
  have hlam : 0 < (lam : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne lam))
  have hlam2 : 0 < (lam : ℝ) ^ 2 := by positivity
  have hc : ENNReal.ofReal ((lam : ℝ) ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hlam2).ne'
  intro t ht
  rw [mem_parabolicTimes, sub_zero] at ht
  obtain ⟨ht0, htT⟩ := ht
  refine ⟨?_, ?_⟩
  · by_contra h
    have := div_nonneg (not_lt.mp h) hlam2.le
    linarith
  · have he : ENNReal.ofReal (-t) =
        ENNReal.ofReal ((lam : ℝ) ^ 2) * ENNReal.ofReal (-(t / (lam : ℝ) ^ 2)) := by
      rw [← ENNReal.ofReal_mul hlam2.le, mul_neg, mul_div_cancel₀ t hlam2.ne']
    rw [he]
    exact (ENNReal.mul_lt_mul_iff_right hc ENNReal.ofReal_ne_top).mpr htT

end NoncollapsedStarCoverRescaleAux

open NoncollapsedStarCoverRescaleAux

/-- **Child (RT-a) `NoncollapsedStarCoverToRescaleStatement`, proved**: the star cover of `L'`
is carried through the identification `ι` to the rescaled limit flow. -/
theorem noncollapsedStarCoverToRescale : NoncollapsedStarCoverToRescaleStatement := by
  classical
  intro n _ Y₀ τ₀ Y₀' τ₀' Tinf L lam _ L' ι hL'
  -- the rescaled times lie in the times of `L'`
  have hsup : (L.limit.parabolicRescale lam 0).times ⊆ L'.limit.times := by
    intro t ht
    rw [L'.times_eq]
    have ht' : t ∈ parabolicTimes L.limit.times lam 0 := ht
    rw [L.times_eq] at ht'
    exact parabolicTimes_subset_limitTimes_ofReal_sq_mul Tinf lam ht'
  have hJ : L'.limit.times.OrdConnected := L'.ordConnected
  have hJl : ∀ r ∈ L'.limit.times, ∃ q ∈ L'.limit.times, q < r := by
    rw [L'.times_eq]
    exact limitTimes_leftOpen _
  have hleft : ∀ r : L'.limit.times, IsLeftAccumulationTime L'.limit.times r :=
    fun r => isLeftAccumulationTime_of_leftOpen hJ hJl r.2
  have hopenL : IsOpen (Subtype.val ⁻¹' L'.limit.times : Set L'.limit.times) := by
    have h : (Subtype.val ⁻¹' L'.limit.times : Set L'.limit.times) = univ :=
      eq_univ_of_forall fun t => t.2
    rw [h]
    exact isOpen_univ
  have hopenG : IsOpen (Subtype.val ⁻¹' L'.limit.times :
      Set (L.limit.parabolicRescale lam 0).times) := by
    have h : (Subtype.val ⁻¹' L'.limit.times : Set (L.limit.parabolicRescale lam 0).times) =
        univ := eq_univ_of_forall fun t => hsup t.2
    rw [h]
    exact isOpen_univ
  let eL := L'.flow.restrictSpaceTimeEquiv (subset_rfl : L'.limit.times ⊆ L'.limit.times)
  let eG := (L.limit.parabolicRescale lam 0).flow.restrictSpaceTimeEquiv ι.subset_rescale
  let E := ι.iso.spaceTimeEquiv.trans eG
  -- membership transport through `ι`
  have hmem : ∀ (v₀ v : (L'.flow.restrict
      (subset_rfl : L'.limit.times ⊆ L'.limit.times)).SpaceTime) (A Tm Tp : ℝ≥0)
      (hb : (v₀.time : ℝ) - Tm ∈ L'.limit.times),
      (E v).val ∈ (L.limit.parabolicRescale lam 0).flow.parabolicNeighborhood (E v₀).val
          A Tm Tp (ι.subset_rescale hb) ↔
        (eL v).val ∈ L'.flow.parabolicNeighborhood (eL v₀).val A Tm Tp hb :=
    fun v₀ v A Tm Tp hb =>
      (mem_restrictParabolicNeighborhood_iff (L.limit.parabolicRescale lam 0).flow
        ι.subset_rescale (ι.iso.spaceTimeEquiv v₀) (ι.iso.spaceTimeEquiv v) A Tm Tp hb).symm.trans
        ((ι.iso.mem_parabolicNeighborhood_iff v₀ v A Tm Tp hb).trans
          (mem_restrictParabolicNeighborhood_iff L'.flow subset_rfl v₀ v A Tm Tp hb))
  have hreg : ∀ v : (L'.flow.restrict (subset_rfl : L'.limit.times ⊆ L'.limit.times)).SpaceTime,
      (L.limit.parabolicRescale lam 0).flow.IsRegularPoint (E v).val ↔
        L'.flow.IsRegularPoint (eL v).val := fun v =>
    (isRegularPoint_restrict_iff ι.subset_rescale hJ hopenG hleft
        (ι.iso.spaceTimeEquiv v)).symm.trans
      ((ι.iso.isRegularPoint_iff v).trans
        (isRegularPoint_restrict_iff subset_rfl hJ hopenL hleft v))
  intro z₀ A Tm Tp hbase ε hε
  have hz₀ : (z₀.time : ℝ) ∈ L'.limit.times := hsup z₀.time.2
  obtain ⟨v₀, hv₀⟩ := E.surjective ⟨z₀, hz₀⟩
  obtain rfl : (E v₀).val = z₀ := congrArg Subtype.val hv₀
  have hb₀ : (v₀.time : ℝ) - Tm ∈ L'.limit.times := hsup hbase
  obtain ⟨rbar, Cst, hrbar, hcov⟩ := hL' (eL v₀).val A Tm Tp hb₀ ε hε
  refine ⟨rbar, Cst, hrbar, fun r hr hrr => ?_⟩
  obtain ⟨c, hcard, hc⟩ := hcov r hr hrr
  let push : L'.flow.SpaceTime → (L.limit.parabolicRescale lam 0).flow.SpaceTime :=
    fun q => (E (eL.symm ⟨q, q.time.2⟩)).val
  refine ⟨c.image push, (Nat.cast_le.mpr Finset.card_image_le).trans hcard, ?_⟩
  intro z hz hzS
  have hzW : (z.time : ℝ) ∈ L'.limit.times := hsup z.time.2
  obtain ⟨v, hv⟩ := E.surjective ⟨z, hzW⟩
  obtain rfl : (E v).val = z := congrArg Subtype.val hv
  have hz' := (hmem v₀ v A Tm Tp hb₀).mp hz
  have hzS' : (eL v).val ∉ L'.flow.regularPart := fun h => hzS ((hreg v).mpr h)
  obtain ⟨q, hq, hb, hzq⟩ := hc _ hz' hzS'
  obtain ⟨u, hu⟩ := eL.surjective ⟨q, q.time.2⟩
  obtain rfl : (eL u).val = q := congrArg Subtype.val hu
  refine ⟨(E u).val, Finset.mem_image.mpr ⟨(eL u).val, hq, ?_⟩, ι.subset_rescale hb,
    (hmem u v r (r ^ 2) (r ^ 2) hb).mpr hzq⟩
  simp only [push, Subtype.coe_eta, Equiv.symm_apply_apply]

/-! ## Child (RT-b): split into `P*` under rescaling and regularity under rescaling -/

namespace NoncollapsedStarCoverRescaleAux

/-- The original point of a point of the rescaled flow `F^{λ, t₀}`: time `(t' - t₀) / λ²`,
the same underlying slice point. -/
def parabolicPreSpaceTime {I : Set ℝ} (F : MetricFlow.{0} I) (lam : ℝ≥0) [NeZero lam]
    (t₀ : ℝ) (x : (F.parabolicRescale lam t₀).SpaceTime) : F.SpaceTime :=
  ⟨parabolicPreTime x.time, (F.parabolicRescaleEquiv lam t₀ x.time).symm x.point⟩

/-- Every point of `F` is the original point of a point of `F^{λ, t₀}`. -/
theorem parabolicPreSpaceTime_surjective {I : Set ℝ} (F : MetricFlow.{0} I) (lam : ℝ≥0)
    [NeZero lam] (t₀ : ℝ) : Function.Surjective (parabolicPreSpaceTime F lam t₀) := by
  rintro ⟨t, p⟩
  obtain ⟨t', rfl⟩ : ∃ t' : parabolicTimes I lam t₀, parabolicPreTime t' = t :=
    ⟨parabolicPostTime t, parabolicPreTime_postTime t⟩
  refine ⟨⟨t', F.parabolicRescaleEquiv lam t₀ t' p⟩, ?_⟩
  simp only [parabolicPreSpaceTime, MeasurableEquiv.symm_apply_apply]

end NoncollapsedStarCoverRescaleAux

/-- **Child (RT-b-1): `P*` under parabolic rescaling.** For points `x, y` of `F^{λ, 0}`,
`y ∈ P*(x; λA, λ²T₋, λ²T₊)` iff the original point of `y` lies in `P*(x̄; A, T₋, T₊)` of the
original point `x̄` of `x`.
In TeX: $P^*_{\mathcal X^{\lambda,0}}(x'; \lambda A, \lambda^2 T^-, \lambda^2 T^+) =
\lambda \cdot P^*_{\mathcal X}(x; A, T^-, T^+)$.
*Source:* Bamler II, Lemma 3.4 (parabolic rescaling: times `λ² t`, distances `λ d_t`, the same
kernels) and Definition 9.2 (`P*`).
*Why true:* the base `t_{x'} - λ² T₋` is the rescaled base `λ² (t_x - T₋)`; the time conditions
are those of `x̄, ȳ` multiplied by `λ²` (`parabolicPreTime_le_iff`); the kernels of `F^{λ, 0}`
are the original kernels pushed forward by the slice identifications
(`parabolicRescale_kernel_apply`), which multiply distances by `λ`, so `W₁` is multiplied by `λ`
(`ProbabilityMeasure.wassersteinOnePrimal_map_dilation`) and `λ W₁ < λ A ↔ W₁ < A`.
*Size:* 80–120 lines. -/
def MetricFlowRescaleStarNeighborhoodStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{0} I) (lam : ℝ≥0) [NeZero lam]
    (x y : (F.parabolicRescale lam 0).SpaceTime) (A Tm Tp A' Tm' Tp' : ℝ≥0),
    A' = lam * A → Tm' = lam ^ 2 * Tm → Tp' = lam ^ 2 * Tp →
    ∀ (hb' : (x.time : ℝ) - Tm' ∈ parabolicTimes I lam 0)
      (hb : ((parabolicPreSpaceTime F lam 0 x).time : ℝ) - Tm ∈ I),
      y ∈ (F.parabolicRescale lam 0).parabolicNeighborhood x A' Tm' Tp' hb' ↔
        parabolicPreSpaceTime F lam 0 y ∈
          F.parabolicNeighborhood (parabolicPreSpaceTime F lam 0 x) A Tm Tp hb

/-- **Child (RT-b-2): regular points of `F^{λ, 0}` are regular in `F`.**
In TeX: $\mathcal R_{\mathcal X^{\lambda, 0}} = \lambda \cdot \mathcal R_{\mathcal X}$ (one
inclusion).
*Source:* Bamler II, Lemma 3.4 and Definition 9.11 (regular points).
*Why true:* a regular chart of `F^{λ, 0}` at `x` with metrics `g'_{t'}` on `I'` gives a regular
chart of `F` at `x̄` with `g_t = λ⁻² g'_{λ² t}` on `λ⁻² I'` and the same slice maps composed with
the slice identifications: the Ricci flow, heat and conjugate heat equations are parabolically
invariant, `d_g = λ⁻¹ d_{g'}` matches the slice distances, `dg = λ^{-dim} dg'` (density
`λ^{dim} v'`), and `(t, x) ↦ (λ⁻² t, x)` is a homeomorphism of space-times for the natural
topologies, so the open-embedding condition holds.
*Size:* 200–300 lines (grep `parabolicRescale` chart lemmas; only `c = 1` exists, as
`CentredRegularRicciTransportProof.shiftChart`). -/
def MetricFlowRescaleRegularStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{0} I) (lam : ℝ≥0) [NeZero lam]
    (x : (F.parabolicRescale lam 0).SpaceTime),
    (F.parabolicRescale lam 0).IsRegularPoint x →
      F.IsRegularPoint (parabolicPreSpaceTime F lam 0 x)

/-- **Child (RT-b) over (RT-b-1) and (RT-b-2)**: a cover of `𝒮' ∩ P*(x₀; λA, λ²T₋, λ²T₊)` by
`≤ C' (λr)^{-d-ε}` sets `P*(q'; λr)` gives a cover of `𝒮 ∩ P*(x̄₀; A, T₋, T₊)` by as many sets
`P*(q̄'; r)`, with `r̄ = r̄' / λ` and `C = C' λ^{-d-ε}`. -/
theorem metricFlowStarCoverRescale_of_children
    (hP : MetricFlowRescaleStarNeighborhoodStatement) (hR : MetricFlowRescaleRegularStatement) :
    MetricFlowStarCoverRescaleStatement := by
  classical
  intro I F lam _ d hF z₀ A Tm Tp hbase ε hε
  have hlam : 0 < (lam : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne lam))
  have hlam2 : 0 < (lam : ℝ) ^ 2 := by positivity
  let pre := parabolicPreSpaceTime F lam 0
  have hpre : ∀ x, ((pre x).time : ℝ) = (x.time : ℝ) / (lam : ℝ) ^ 2 := fun x => by
    change ((x.time : ℝ) - 0) / (lam : ℝ) ^ 2 = _
    rw [sub_zero]
  have hmemT : ∀ (x : (F.parabolicRescale lam 0).SpaceTime) (T : ℝ≥0),
      (x.time : ℝ) - ((lam ^ 2 * T : ℝ≥0) : ℝ) ∈ parabolicTimes I lam 0 ↔
        ((pre x).time : ℝ) - T ∈ I := by
    intro x T
    have h : ((x.time : ℝ) - ((lam ^ 2 * T : ℝ≥0) : ℝ) - 0) / (lam : ℝ) ^ 2 =
        ((pre x).time : ℝ) - T := by
      rw [hpre, NNReal.coe_mul, NNReal.coe_pow, sub_zero, sub_div,
        mul_div_cancel_left₀ _ hlam2.ne']
    rw [mem_parabolicTimes, h]
  obtain ⟨x₀, rfl⟩ := parabolicPreSpaceTime_surjective F lam 0 z₀
  have hb₀ : (x₀.time : ℝ) - ((lam ^ 2 * Tm : ℝ≥0) : ℝ) ∈ parabolicTimes I lam 0 :=
    (hmemT x₀ Tm).mpr hbase
  obtain ⟨rbar, Cst, hrbar, hcov⟩ := hF x₀ (lam * A) (lam ^ 2 * Tm) (lam ^ 2 * Tp) hb₀ ε hε
  refine ⟨rbar / lam, Cst * (lam : ℝ) ^ (-d - ε), div_pos hrbar hlam, fun r hr hrr => ?_⟩
  have hr' : 0 < ((lam * r : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_mul]
    positivity
  have hrr' : ((lam * r : ℝ≥0) : ℝ) ≤ rbar := by
    rw [NNReal.coe_mul, mul_comm]
    exact (le_div_iff₀ hlam).mp hrr
  obtain ⟨c, hcard, hc⟩ := hcov (lam * r) hr' hrr'
  refine ⟨c.image pre, (Nat.cast_le.mpr Finset.card_image_le).trans
    (hcard.trans (le_of_eq ?_)), ?_⟩
  · rw [NNReal.coe_mul, Real.mul_rpow hlam.le r.coe_nonneg, mul_assoc]
  intro z hz hzS
  obtain ⟨y, rfl⟩ := parabolicPreSpaceTime_surjective F lam 0 z
  have hy := (hP F lam x₀ y A Tm Tp _ _ _ rfl rfl rfl hb₀ hbase).mpr hz
  have hyS : y ∉ (F.parabolicRescale lam 0).regularPart := fun h => hzS (hR F lam y h)
  obtain ⟨q, hq, hb, hyq⟩ := hc y hy hyS
  have hbq : ((pre q).time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ I :=
    (hmemT q (r ^ 2)).mp (by rw [← mul_pow]; exact hb)
  exact ⟨pre q, Finset.mem_image_of_mem _ hq, hbq,
    (hP F lam q y r (r ^ 2) (r ^ 2) (lam * r) ((lam * r) ^ 2) ((lam * r) ^ 2) rfl
      (mul_pow _ _ _) (mul_pow _ _ _) hb hbq).mp hyq⟩

/-- **Child (F) over Assumption 15.6 at `Δ = 4`, (W), (R1), (RT-b-1) and (RT-b-2)** ((TW) and
(RT-a) proved). -/
theorem noncollapsedSpacetimeStarCoverFinite_of_rescaleChildren
    (hcsr : CanonicalSplittingRegularityFourStatement)
    (hW : LimitRowSlabLimitOnStarCoverStatement)
    (hR1 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleExistsStatement n)
    (hP : MetricFlowRescaleStarNeighborhoodStatement) (hReg : MetricFlowRescaleRegularStatement) :
    NoncollapsedSpacetimeStarCoverFiniteStatement :=
  noncollapsedSpacetimeStarCoverFinite_of_transportChildren hcsr hW hR1
    noncollapsedStarCoverToRescale (metricFlowStarCoverRescale_of_children hP hReg)

end RicciFlow.Bamler.Structure
