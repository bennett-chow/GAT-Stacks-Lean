/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedSpacetimeStarCoverFiniteSplit

/-! # Children (TW) and (RT) of `NoncollapsedSpacetimeStarCoverFinite`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the identification `𝒳_{<0} = 𝒳^L` over a
finite window (l.7393, l.4484) with `𝒳_0 = {x_max}` (l.647–648); `P*` is Definition 9.2 of
Bamler II.

`rowBridgeStarTransportOn` proves the frozen child (TW) `RowBridgeStarTransportOnStatement` of
`NoncollapsedSpacetimeStarCoverFiniteSplit.lean`, with no children. It is the window port of the
proved (T) `rowBridgeStarTransport`:

* both flows are restricted to the window `(-S, 0)`, which is open, order connected and
  left-accumulating, so regularity is unchanged by the restrictions
  (`isRegularPoint_restrict_iff`) and by the flow isometry (`FlowIsometry.isRegularPoint_iff`);
* `P*` with base in the window is the same set in a restriction (by definition) and is carried by
  the flow isometry (`FlowIsometry.mem_parabolicNeighborhood_iff`);
* the region goes into `P*(x₀; A + A₂, T₋ + |t_{z₀}|, 0)` of the point `x₀` of `R` at time `0`
  by the two-centre inclusion, with `A₂` finite by `H_n`-concentration.

`noncollapsedSpacetimeStarCoverRescaleTransport_of_children` closes the frozen child (RT)
`NoncollapsedSpacetimeStarCoverRescaleTransportStatement` over (RT-a)
`NoncollapsedStarCoverToRescaleStatement` (the cover through the flow isometry `ι`) and (RT-b)
`MetricFlowStarCoverRescaleStatement` (the cover through a parabolic rescaling of a metric flow),
stated with the flow-level predicate `MetricFlowStarCoverAt`.
`noncollapsedSpacetimeStarCoverFinite_of_transportChildren` gives (F) over Assumption 15.6 at
`Δ = 4`, (W), (R1), (RT-a) and (RT-b).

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

namespace RowBridgeStarTransportOnAux

/-- Every point of an open interval is a left accumulation time of it. -/
theorem isLeftAccumulationTime_Ioo {a b : ℝ} (t : Ioo a b) :
    IsLeftAccumulationTime (Ioo a b) t := by
  intro ε hε
  have h1 : a < (t : ℝ) := t.2.1
  have h2 : (t : ℝ) < b := t.2.2
  have hm : 0 < min ε ((t : ℝ) - a) := lt_min hε (by linarith)
  have hm1 := min_le_left ε ((t : ℝ) - a)
  have hm2 := min_le_right ε ((t : ℝ) - a)
  exact ⟨(t : ℝ) - min ε ((t : ℝ) - a) / 2, ⟨by linarith, by linarith⟩, by linarith,
    by linarith⟩

/-- Regularity is unchanged by a restriction to an open interval. -/
theorem isRegularPoint_restrict_Ioo_iff {I : Set ℝ} {F : MetricFlow.{0} I} {a b : ℝ}
    (hJI : Ioo a b ⊆ I) (x : (F.restrict hJI).SpaceTime) :
    (F.restrict hJI).IsRegularPoint x ↔ F.IsRegularPoint (F.restrictSpaceTimeEquiv hJI x).val :=
  isRegularPoint_restrict_iff hJI ordConnected_Ioo (isOpen_Ioo.preimage continuous_subtype_val)
    isLeftAccumulationTime_Ioo x

/-- `P*` with base in a restriction is the `P*` of the flow. -/
theorem mem_restrictParabolicNeighborhood_iff {I J : Set ℝ} (F : MetricFlow.{0} I)
    (hJI : J ⊆ I) (x y : (F.restrict hJI).SpaceTime) (A Tm Tp : ℝ≥0)
    (hb : (x.time : ℝ) - Tm ∈ J) :
    y ∈ (F.restrict hJI).parabolicNeighborhood x A Tm Tp hb ↔
      (F.restrictSpaceTimeEquiv hJI y).val ∈
        F.parabolicNeighborhood (F.restrictSpaceTimeEquiv hJI x).val A Tm Tp (hJI hb) :=
  Iff.rfl

end RowBridgeStarTransportOnAux

open RowBridgeStarTransportOnAux

/-- **Child (TW) `RowBridgeStarTransportOnStatement`, proved**: singular points and
`P*`-neighbourhoods with bases in `(-S, 0)` are carried through the window identification; the
region goes into a `P*` of the point of `R` at time `0`. -/
theorem rowBridgeStarTransportOn : RowBridgeStarTransportOnStatement := by
  classical
  intro n _ Y₀ τ₀ Tinf L S R hR hH ι z₀ A Tm Tp hbase hSb
  have hLneg : ∀ t ∈ L.limit.times, t < 0 := fun t ht =>
    ((Set.ext_iff.mp L.times_eq t).mp ht).1
  let eL := L.flow.restrictSpaceTimeEquiv ι.subset_right
  let eR := R.flow.restrictSpaceTimeEquiv ι.subset_left
  let E := ι.iso.spaceTimeEquiv.trans eL
  -- membership transport through the window
  have hmem : ∀ (v₀ v : (R.flow.restrict ι.subset_left).SpaceTime) (A Tm Tp : ℝ≥0)
      (hb : (v₀.time : ℝ) - Tm ∈ Ioo (-S) 0),
      (E v).val ∈ L.flow.parabolicNeighborhood (E v₀).val A Tm Tp (ι.subset_right hb) ↔
        (eR v).val ∈ R.flow.parabolicNeighborhood (eR v₀).val A Tm Tp (ι.subset_left hb) :=
    fun v₀ v A Tm Tp hb =>
      (mem_restrictParabolicNeighborhood_iff L.flow ι.subset_right (ι.iso.spaceTimeEquiv v₀)
        (ι.iso.spaceTimeEquiv v) A Tm Tp hb).symm.trans
        ((ι.iso.mem_parabolicNeighborhood_iff v₀ v A Tm Tp hb).trans
          (mem_restrictParabolicNeighborhood_iff R.flow ι.subset_left v₀ v A Tm Tp hb))
  have hreg : ∀ v : (R.flow.restrict ι.subset_left).SpaceTime,
      L.flow.IsRegularPoint (E v).val ↔ R.flow.IsRegularPoint (eR v).val := fun v =>
    (isRegularPoint_restrict_Ioo_iff ι.subset_right (ι.iso.spaceTimeEquiv v)).symm.trans
      ((ι.iso.isRegularPoint_iff v).trans (isRegularPoint_restrict_Ioo_iff ι.subset_left v))
  -- the base point
  have hz₀neg : (z₀.time : ℝ) < 0 := hLneg _ z₀.time.2
  have hz₀W : (z₀.time : ℝ) ∈ Ioo (-S) 0 := ⟨by linarith [Tm.coe_nonneg], hz₀neg⟩
  obtain ⟨v₀, hv₀⟩ := E.surjective ⟨z₀, hz₀W⟩
  obtain rfl : (E v₀).val = z₀ := congrArg Subtype.val hv₀
  have hS0 : 0 < S := by linarith [Tm.coe_nonneg]
  have h0 : (0 : ℝ) ∈ R.times := by rw [hR]; exact ⟨by linarith, le_rfl⟩
  let x₀ : R.flow.SpaceTime := ⟨⟨0, h0⟩, (R.nonempty_slice ⟨0, h0⟩).some⟩
  have hx₀t : (x₀.time : ℝ) = 0 := rfl
  have hv₀neg : (v₀.time : ℝ) < 0 := v₀.time.2.2
  have hbW : (v₀.time : ℝ) - Tm ∈ Ioo (-S) 0 := ⟨hSb, by linarith [Tm.coe_nonneg]⟩
  -- the transport maps
  let Ψ : L.flow.SpaceTime → R.flow.SpaceTime := fun z =>
    if h : (z.time : ℝ) ∈ Ioo (-S) 0 then (eR (E.symm ⟨z, h⟩)).val else x₀
  let Θ : R.flow.SpaceTime → L.flow.SpaceTime := fun q =>
    if h : (q.time : ℝ) ∈ Ioo (-S) 0 then (E (eR.symm ⟨q, h⟩)).val else (E v₀).val
  have hΨ : ∀ v, Ψ (E v).val = (eR v).val := by
    intro v
    have h : (((E v).val.time : ℝ)) ∈ Ioo (-S) 0 := (E v).2
    simp only [Ψ, dite_eq_left h, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hΘ : ∀ v, Θ (eR v).val = (E v).val := by
    intro v
    have h : (((eR v).val.time : ℝ)) ∈ Ioo (-S) 0 := (eR v).2
    simp only [Θ, dite_eq_left h, Subtype.coe_eta, Equiv.symm_apply_apply]
  -- the second centre `x₀`
  let Tm₂ : ℝ≥0 := ⟨-(v₀.time : ℝ), by linarith⟩
  have hTm₂ : (Tm₂ : ℝ) = -(v₀.time : ℝ) := rfl
  have hb₂ : (x₀.time : ℝ) - Tm₂ ∈ R.times := by
    rw [hx₀t, hTm₂, zero_sub, neg_neg]
    exact ι.subset_left v₀.time.2
  have hle1 : (⟨(x₀.time : ℝ) - Tm₂, hb₂⟩ : R.times) ≤ x₀.time :=
    sub_le_self _ Tm₂.coe_nonneg
  have hle2 : (⟨(x₀.time : ℝ) - Tm₂, hb₂⟩ : R.times) ≤ (eR v₀).val.time := by
    change (x₀.time : ℝ) - Tm₂ ≤ (v₀.time : ℝ)
    rw [hx₀t, hTm₂]
    linarith
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℝ≥0, ProbabilityMeasure.wassersteinOnePrimal
      (R.flow.kernelProbability ⟨_, hb₂⟩ x₀.time hle1 x₀.point)
      (R.flow.kernelProbability ⟨_, hb₂⟩ (eR v₀).val.time hle2 (eR v₀).val.point) <
        (A₂ : ℝ≥0∞) := by
    have hd := R.flow.kernelProbability_wassersteinOnePrimal_ne_top hH ⟨_, hb₂⟩ x₀.time
      (eR v₀).val.time hle1 hle2 x₀.point (eR v₀).val.point
    obtain ⟨r, hr, -⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_top_iff_ne_top.mpr hd)
    exact ⟨r, hr⟩
  have hw₀ : (eR v₀).val ∈ R.flow.parabolicNeighborhood x₀ A₂ Tm₂ 0 hb₂ := by
    refine ⟨hle2, ?_, hA₂⟩
    change (v₀.time : ℝ) ≤ (x₀.time : ℝ) + ((0 : ℝ≥0) : ℝ)
    rw [hx₀t]
    simpa using hv₀neg.le
  have hbase' : (x₀.time : ℝ) - ((Tm + Tm₂ : ℝ≥0) : ℝ) ∈ R.times := by
    have h : (x₀.time : ℝ) - ((Tm + Tm₂ : ℝ≥0) : ℝ) = (v₀.time : ℝ) - Tm := by
      rw [hx₀t, NNReal.coe_add, hTm₂]
      ring
    rw [h]
    exact ι.subset_left hbW
  refine ⟨x₀, A + A₂, Tm + Tm₂, hbase', Ψ, Θ, hx₀t, ?_⟩
  intro z hz hzS
  have hzlow : (v₀.time : ℝ) - Tm ≤ z.time := by
    obtain ⟨h, -⟩ := hz
    exact h
  have hzW : (z.time : ℝ) ∈ Ioo (-S) 0 := ⟨by linarith [hbW.1], hLneg _ z.time.2⟩
  obtain ⟨v, hv⟩ := E.surjective ⟨z, hzW⟩
  obtain rfl : (E v).val = z := congrArg Subtype.val hv
  rw [hΨ v]
  have hvneg : (v.time : ℝ) < 0 := v.time.2.2
  have hz' : (eR v).val ∈ R.flow.parabolicNeighborhood (eR v₀).val A Tm Tp
      (ι.subset_left hbW) := (hmem v₀ v A Tm Tp hbW).mp hz
  refine ⟨?_, ?_, hvneg, ?_⟩
  · obtain ⟨hy, -, hWc⟩ := R.flow.parabolicNeighborhood_subset_of_mem_of_le (eR v₀).val x₀ A A₂
      Tm Tm₂ Tp 0 (A + A₂) (Tm + Tm₂) Tp le_rfl le_rfl (add_zero Tp).le
      (ι.subset_left hbW) hb₂ hbase' hw₀ hz'
    refine ⟨hy, ?_, hWc⟩
    change (v.time : ℝ) ≤ (x₀.time : ℝ) + ((0 : ℝ≥0) : ℝ)
    rw [hx₀t]
    simpa using hvneg.le
  · intro hR'
    exact hzS ((hreg v).mpr hR')
  · intro q r hq hb hmemq
    have hbR : (q.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ Ioc (-S) 0 := (Set.ext_iff.mp hR _).mp hb
    have hr2 : (0 : ℝ) ≤ ((r ^ 2 : ℝ≥0) : ℝ) := (r ^ 2).coe_nonneg
    have hqW : (q.time : ℝ) ∈ Ioo (-S) 0 := ⟨by linarith [hbR.1], hq⟩
    obtain ⟨u, hu⟩ := eR.surjective ⟨q, hqW⟩
    obtain rfl : (eR u).val = q := congrArg Subtype.val hu
    have hq' : (u.time : ℝ) < 0 := hq
    have hbu : (u.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ Ioo (-S) 0 := ⟨hbR.1, by linarith⟩
    have key : ∀ X : L.flow.SpaceTime, X = (E u).val →
        ∃ hb'' : (X.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ L.limit.times,
          (E v).val ∈ L.flow.parabolicNeighborhood X r (r ^ 2) (r ^ 2) hb'' := by
      rintro X rfl
      exact ⟨ι.subset_right hbu, (hmem u v r (r ^ 2) (r ^ 2) hbu).mpr hmemq⟩
    exact key _ (hΘ u)

/-! ## Child (RT): split into the flow-isometry half and the rescaling half -/

/-- **The star cover of one metric flow** with exponent `d` (the body of
`NoncollapsedSpacetimeStarCoverAt` for an arbitrary flow): for a region `P*(z₀; A, T₋, T₊)` and
`ε > 0` there are `r̄, C` with, for `r ∈ (0, r̄]`, at most `C r^{-d-ε}` points `q` whose
`P*(q; r)` cover the singular points of the region. `NoncollapsedSpacetimeStarCoverAt L` is
`MetricFlowStarCoverAt L.flow (n - 2)` by definition. -/
def MetricFlowStarCoverAt {I : Set ℝ} (F : MetricFlow.{0} I) (d : ℝ) : Prop :=
  ∀ (z₀ : F.SpaceTime) (A Tm Tp : ℝ≥0) (hbase : (z₀.time : ℝ) - Tm ∈ I) (ε : ℝ), 0 < ε →
    ∃ rbar Cst : ℝ, 0 < rbar ∧ ∀ r : ℝ≥0, 0 < (r : ℝ) → (r : ℝ) ≤ rbar →
      ∃ c : Finset F.SpaceTime,
        (c.card : ℝ) ≤ Cst * (r : ℝ) ^ (-d - ε) ∧
        ∀ z ∈ F.parabolicNeighborhood z₀ A Tm Tp hbase, z ∉ F.regularPart →
          ∃ q ∈ c, ∃ hb : (q.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ I,
            z ∈ F.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

/-- **Child (RT-a): the star cover through the identification `ι` of `L'` with the rescaled
limit.** If `L'` (lifespan `λ² T_∞`) is identified with `L.limit.parabolicRescale λ 0` and has the
star cover, the rescaled flow has the star cover with the same exponent `n - 2`.
In TeX: a flow isometry `𝒳' ≅ (𝒳^L)^{λ, 0}` carries `𝒮' ∩ P*(z'; A, T₋, T₊)` onto
`𝒮 ∩ P*(ι z'; A, T₋, T₊)` and `P*(q'; r)` onto `P*(ι q'; r)`.
*Source:* Definition 3.7 of Bamler II (flow isometries) and Definition 9.2 (`P*`).
*Why true:* the time sets agree: `L'.limit.times = limitTimes (λ² T_∞)` and the rescaled times are
`{t' | t' / λ² ∈ limitTimes T_∞}`, the same set (`ι.subset_rescale` is one inclusion). So
`ι.iso` is a flow isometry between the restrictions of both flows to the same full time set,
which is open, order connected and left-accumulating; regularity is unchanged by these
restrictions (`isRegularPoint_restrict_iff`) and by `ι.iso` (`FlowIsometry.isRegularPoint_iff`),
`P*` by definition and `FlowIsometry.mem_parabolicNeighborhood_iff`. Transport the region back
to `L'`, cover it there, and push the centres forward (`#ι(c) ≤ #c`), as in
`rowBridgeStarTransportOn`. *Size:* 100–150 lines (no new mathematics). -/
def NoncollapsedStarCoverToRescaleStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ Y₀' τ₀' : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (lam : ℝ≥0) [NeZero lam]
    (L' : NoncollapsedRFLimit n Y₀' τ₀' (ENNReal.ofReal ((lam : ℝ) ^ 2) * Tinf)),
    ParabolicRescaleIdentification L L' lam →
    NoncollapsedSpacetimeStarCoverAt L' →
    MetricFlowStarCoverAt (L.limit.parabolicRescale lam 0).flow ((n : ℝ) - 2)

/-- **Child (RT-b): the star cover through a parabolic rescaling.** If `F^{λ, 0}` has the star
cover with exponent `d`, so has `F`.
In TeX: a cover of `𝒮' ∩ P*(z₀'; λA, λ²T₋, λ²T₊)` by `≤ C' (λr)^{-d-ε}` sets `P*(q'; λr)` gives
a cover of `𝒮 ∩ P*(z₀; A, T₋, T₊)` by as many sets `P*(q; r)`, so `r̄ = r̄' / λ`,
`C = C' λ^{-d-ε}`.
*Source:* Bamler II, Lemma 3.4 (parabolic rescaling: times `λ² t`, distances `λ d_t`, the same
kernels), Definition 9.2 (`P*`), Definition 9.11 (regular points).
*Why true:* (P*) the base `λ² t_z - λ² T₋` is the rescaled base, kernels are transported by the
slice identifications and `W₁` scales by `λ` (`wassersteinOnePrimal_map_dilation`), so
`P*(z'; λA, λ²T₋, λ²T₊)` is the image of `P*(z; A, T₋, T₊)` (similarly for `P*(q; r)` with
`λr`); `(λr)^{-d-ε} = λ^{-d-ε} r^{-d-ε}` (`Real.mul_rpow`). (Reg) a regular chart of `F` at `z`
with metrics `g_t` on `I'` gives one of `F^{λ, 0}` at `z'` with `g'_{t'} = λ² g_{t'/λ²}` on
`λ² I'` and the same slice maps: the Ricci flow, heat and conjugate heat equations are
parabolically invariant, `d_{g'} = λ d_g`, `dg' = λ^{dim} dg` (density `λ^{-dim} v`), and the
open-embedding condition holds since `(t, x) ↦ (λ² t, x)` is a homeomorphism of space-times
(natural topologies); symmetrically with `λ⁻¹`.
*Size:* 250–400 lines (split first: (P*) and the constants, 80–120; (Reg) the chart rescaling,
200–300, the parabolic invariance of `IsRicciFlowOn`, `IsHeatOn`, `IsConjugateHeatOn`). -/
def MetricFlowStarCoverRescaleStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{0} I) (lam : ℝ≥0) [NeZero lam] (d : ℝ),
    MetricFlowStarCoverAt (F.parabolicRescale lam 0) d → MetricFlowStarCoverAt F d

/-- **Child (RT) over (RT-a) and (RT-b).** -/
theorem noncollapsedSpacetimeStarCoverRescaleTransport_of_children
    (ha : NoncollapsedStarCoverToRescaleStatement) (hb : MetricFlowStarCoverRescaleStatement) :
    NoncollapsedSpacetimeStarCoverRescaleTransportStatement := by
  intro n _ Y₀ τ₀ Y₀' τ₀' Tinf L lam _ L' ι hL'
  exact hb L.flow lam ((n : ℝ) - 2) (ha L lam L' ι hL')

/-- **Child (F) over Assumption 15.6 at `Δ = 4`, (W), (R1), (RT-a) and (RT-b)** ((TW) proved). -/
theorem noncollapsedSpacetimeStarCoverFinite_of_transportChildren
    (hcsr : CanonicalSplittingRegularityFourStatement)
    (hW : LimitRowSlabLimitOnStarCoverStatement)
    (hR1 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleExistsStatement n)
    (ha : NoncollapsedStarCoverToRescaleStatement) (hb : MetricFlowStarCoverRescaleStatement) :
    NoncollapsedSpacetimeStarCoverFiniteStatement :=
  noncollapsedSpacetimeStarCoverFinite_of_children hcsr hW rowBridgeStarTransportOn hR1
    (noncollapsedSpacetimeStarCoverRescaleTransport_of_children ha hb)

end RicciFlow.Bamler.Structure
