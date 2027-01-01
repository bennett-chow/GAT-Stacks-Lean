/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedSpacetimeStarCoverSplit
import RicciFlow.Bamler.MetricFlow.FlowIsometryRegularChart
import RicciFlow.Bamler.MetricFlow.FlowIsometryTopology
import RicciFlow.Bamler.MetricFlow.RegularChartTimeRestriction
import RicciFlow.Bamler.MetricFlow.KernelTransportFinite

/-! # Child (T) `RowBridgeStarTransport`: `𝒮` and `P*` through the row-bridge identification

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the identification `𝒳_{<0} = 𝒳^L` of the
reduction after Lemma 19.1 (l.7393, l.7476) with the extension `𝒳_0 = {x_max}` (l.647–648);
`P*` is Definition 9.2 of Bamler II.

`rowBridgeStarTransport` proves the frozen child (T) `RowBridgeStarTransportStatement` of
`NoncollapsedSpacetimeStarCoverSplit.lean` (`T_∞ = ∞`), with no children:

* `Ψ` is the inverse of the bridge isometry `ι.iso` followed by the inclusion of
  `R.flow.restrict ι.subset` into `R.flow`; `Θ q` is `ι.iso` of the restricted point when
  `t_q < 0` (`ι.neg_mem`).
* Singular points correspond: `FlowIsometry.isRegularPoint_iff` and `isRegularPoint_restrict_iff`
  (the times of `L` are `(-∞, 0)`, open in `R.times`, every time a left accumulation time).
* `P*` with negative base times corresponds exactly (`FlowIsometry.mem_parabolicNeighborhood_iff`;
  membership in `P*` of a time restriction is membership in `P*` of the flow by definition).
* The region `P*(z₀; A, T₋, T₊)` goes into `P*(x₀; A + A₂, T₋ - t_{z₀}, 0)` for the point `x₀`
  of `R` at time `0`, by the two-centre inclusion `parabolicNeighborhood_subset_of_mem_of_le`:
  `Ψ z₀ ∈ P*(x₀; A₂, -t_{z₀}, 0)` with `A₂ > d_{W₁}(ν_{x₀; t_{z₀}}, δ_{Ψ z₀})`, finite because
  `R` is `H_n`-concentrated (the `concentrated` field of `CompactnessBounds` in
  `IsLimitRowSlabLimit`; `kernelProbability_wassersteinOnePrimal_ne_top`). The upper time bound
  `0` holds because the times of `L` are negative.

No route through hstar (`NashRowStarCoverStatement'`), `NashTransferCoreStatement'`,
`NashRowOriginalRadius*`, `BoxesTwoSixteenEighteenSweep`, `NashRowStarCoverGlue` or
`Box*Closure` lemmas.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

namespace RowBridgeStarTransportAux

/-- For `T_∞ = ∞` the times of `L.limit` are `(-∞, 0)`. -/
theorem times_eq_Iio {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤) :
    L.limit.times = Iio 0 := by
  rw [L.times_eq]
  ext t
  simp [limitTimes]

/-- Regularity is unchanged by a restriction to the negative times. -/
theorem isRegularPoint_restrict_iff_of_eq_Iio {I J : Set ℝ} {F : MetricFlow.{0} I}
    (hJI : J ⊆ I) (hJ : J = Iio 0) (x : (F.restrict hJI).SpaceTime) :
    (F.restrict hJI).IsRegularPoint x ↔
      F.IsRegularPoint (F.restrictSpaceTimeEquiv hJI x).val := by
  subst hJ
  refine isRegularPoint_restrict_iff hJI ordConnected_Iio
    (isOpen_Iio.preimage continuous_subtype_val) (fun t ε hε => ?_) x
  have ht : (t : ℝ) < 0 := t.2
  exact ⟨(t : ℝ) - ε / 2, show (t : ℝ) - ε / 2 < 0 by linarith, by linarith, by linarith⟩

end RowBridgeStarTransportAux

open RowBridgeStarTransportAux

/-- **Child (T) `RowBridgeStarTransportStatement`, proved** (`T_∞ = ∞`): singular points and
`P*`-neighbourhoods are carried through the row-bridge identification; the region goes into a
`P*` of the point of `R` at time `0`, with the finite first moment from `H_n`-concentration. -/
theorem rowBridgeStarTransport : RowBridgeStarTransportStatement := by
  classical
  intro n _ Y₀ τ₀ L Y Z φ R C hZ ι z₀ A Tm Tp hbase
  have hH := (hZ.2.2.2.1 (Iic 0) subset_rfl).concentrated
  have hLt : L.limit.times = Iio 0 := times_eq_Iio L
  obtain ⟨h0, -⟩ := hZ.2.2.2.2.1
  let x₀ : R.flow.SpaceTime := ⟨⟨0, h0⟩, (R.nonempty_slice ⟨0, h0⟩).some⟩
  have hx₀t : (x₀.time : ℝ) = 0 := rfl
  let Ψ' : (R.flow.restrict ι.subset).SpaceTime → R.flow.SpaceTime :=
    fun w => (R.flow.restrictSpaceTimeEquiv ι.subset w).val
  obtain ⟨w₀, rfl⟩ := ι.iso.spaceTimeEquiv.surjective z₀
  have hw₀neg : (w₀.time : ℝ) < 0 := (Set.ext_iff.mp hLt _).mp w₀.time.2
  let Tm₂ : ℝ≥0 := ⟨-(w₀.time : ℝ), by linarith⟩
  have hTm₂ : (Tm₂ : ℝ) = -(w₀.time : ℝ) := rfl
  have hb₂ : (x₀.time : ℝ) - Tm₂ ∈ R.times := by
    rw [hx₀t, hTm₂, zero_sub, neg_neg]
    exact ι.subset w₀.time.2
  have hle1 : (⟨(x₀.time : ℝ) - Tm₂, hb₂⟩ : R.times) ≤ x₀.time :=
    sub_le_self _ Tm₂.coe_nonneg
  have hle2 : (⟨(x₀.time : ℝ) - Tm₂, hb₂⟩ : R.times) ≤ (Ψ' w₀).time := by
    change (x₀.time : ℝ) - Tm₂ ≤ (w₀.time : ℝ)
    rw [hx₀t, hTm₂]
    linarith
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℝ≥0, ProbabilityMeasure.wassersteinOnePrimal
      (R.flow.kernelProbability ⟨_, hb₂⟩ x₀.time hle1 x₀.point)
      (R.flow.kernelProbability ⟨_, hb₂⟩ (Ψ' w₀).time hle2 (Ψ' w₀).point) < (A₂ : ℝ≥0∞) := by
    have hd := R.flow.kernelProbability_wassersteinOnePrimal_ne_top hH ⟨_, hb₂⟩ x₀.time
      (Ψ' w₀).time hle1 hle2 x₀.point (Ψ' w₀).point
    obtain ⟨r, hr, -⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_top_iff_ne_top.mpr hd)
    exact ⟨r, hr⟩
  have hw₀ : Ψ' w₀ ∈ R.flow.parabolicNeighborhood x₀ A₂ Tm₂ 0 hb₂ := by
    refine ⟨hle2, ?_, hA₂⟩
    change (w₀.time : ℝ) ≤ (x₀.time : ℝ) + ((0 : ℝ≥0) : ℝ)
    rw [hx₀t]
    simpa using hw₀neg.le
  have hb₁ : ((Ψ' w₀).time : ℝ) - Tm ∈ R.times := ι.subset hbase
  have hbase' : (x₀.time : ℝ) - ((Tm + Tm₂ : ℝ≥0) : ℝ) ∈ R.times := by
    have h : (x₀.time : ℝ) - ((Tm + Tm₂ : ℝ≥0) : ℝ) = ((Ψ' w₀).time : ℝ) - Tm := by
      rw [hx₀t, NNReal.coe_add, hTm₂]
      change _ = (w₀.time : ℝ) - Tm
      ring
    rw [h]
    exact hb₁
  refine ⟨x₀, A + A₂, Tm + Tm₂, hbase', fun z => Ψ' (ι.iso.spaceTimeEquiv.symm z),
    fun q => if h : (q.time : ℝ) < 0 then
      ι.iso.spaceTimeEquiv ((R.flow.restrictSpaceTimeEquiv ι.subset).symm
        ⟨q, ι.neg_mem _ q.time.2 h⟩)
    else ι.iso.spaceTimeEquiv w₀, hx₀t, ?_⟩
  intro z hz hzS
  obtain ⟨w, rfl⟩ := ι.iso.spaceTimeEquiv.surjective z
  simp only [Equiv.symm_apply_apply]
  have hwneg : (w.time : ℝ) < 0 := (Set.ext_iff.mp hLt _).mp w.time.2
  have hz' : Ψ' w ∈ R.flow.parabolicNeighborhood (Ψ' w₀) A Tm Tp hb₁ :=
    (ι.iso.mem_parabolicNeighborhood_iff w₀ w A Tm Tp hbase).mp hz
  refine ⟨?_, ?_, hwneg, ?_⟩
  · obtain ⟨hy, -, hW⟩ := R.flow.parabolicNeighborhood_subset_of_mem_of_le (Ψ' w₀) x₀ A A₂
      Tm Tm₂ Tp 0 (A + A₂) (Tm + Tm₂) Tp le_rfl le_rfl (add_zero Tp).le hb₁ hb₂ hbase' hw₀ hz'
    refine ⟨hy, ?_, hW⟩
    change (w.time : ℝ) ≤ (x₀.time : ℝ) + ((0 : ℝ≥0) : ℝ)
    rw [hx₀t]
    simpa using hwneg.le
  · intro hreg
    exact hzS ((ι.iso.isRegularPoint_iff w).mpr
      ((isRegularPoint_restrict_iff_of_eq_Iio (F := R.flow) ι.subset hLt w).mpr hreg))
  · intro q r hq hb hmem
    set q' := (R.flow.restrictSpaceTimeEquiv ι.subset).symm ⟨q, ι.neg_mem _ q.time.2 hq⟩
    have hqq : (q'.time : ℝ) = q.time := rfl
    have hb' : (q'.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ L.limit.times :=
      ι.neg_mem _ hb (by rw [hqq]; linarith [(r ^ 2 : ℝ≥0).coe_nonneg])
    have key : ∀ X : L.flow.SpaceTime, X = ι.iso.spaceTimeEquiv q' →
        ∃ hb'' : (X.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ L.limit.times,
          ι.iso.spaceTimeEquiv w ∈ L.flow.parabolicNeighborhood X r (r ^ 2) (r ^ 2) hb'' := by
      rintro X rfl
      exact ⟨hb', (ι.iso.mem_parabolicNeighborhood_iff q' w r (r ^ 2) (r ^ 2) hb').mpr hmem⟩
    exact key _ (dite_eq_left hq)

/-! ## Consumers with (T) discharged -/

/-- **Child (i-a) over Assumption 15.6 at `Δ = 4` and (F)** ((T) proved). -/
theorem noncollapsedSpacetimeStarCover_of_csr_finite
    (hcsr : CanonicalSplittingRegularityFourStatement)
    (hF : NoncollapsedSpacetimeStarCoverFiniteStatement) :
    NoncollapsedSpacetimeStarCoverStatement :=
  noncollapsedSpacetimeStarCover_of_children hcsr rowBridgeStarTransport hF

/-- **Box 2.16′ binder `hMink`** over Assumption 15.6 at `Δ = 4`, (F), (i-b) and (ii). -/
theorem box216Mink_of_csr_finite (hcsr : CanonicalSplittingRegularityFourStatement)
    (hF : NoncollapsedSpacetimeStarCoverFiniteStatement)
    (hB : SingularSliceTimeTransportStatement) (hdiam : SingularSlicePStarDiamStatement) :
    Box216MinkowskiStatement :=
  box216Mink_of_starCoverChildren hcsr rowBridgeStarTransport hF hB hdiam

/-- **Boxes 2.18 / 2.18(e) binder `hmink`** over Assumption 15.6 at `Δ = 4`, (F), (i-b) and
(ii). -/
theorem box218Mink_of_csr_finite (hcsr : CanonicalSplittingRegularityFourStatement)
    (hF : NoncollapsedSpacetimeStarCoverFiniteStatement)
    (hB : SingularSliceTimeTransportStatement) (hdiam : SingularSlicePStarDiamStatement) :
    Box218MinkowskiStatement :=
  box218Mink_of_starCoverChildren hcsr rowBridgeStarTransport hF hB hdiam

end RicciFlow.Bamler.Structure
