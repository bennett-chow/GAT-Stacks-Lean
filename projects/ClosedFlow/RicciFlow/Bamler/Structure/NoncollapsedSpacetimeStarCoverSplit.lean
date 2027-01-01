/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SingularSliceStarCoverSplit
import RicciFlow.Bamler.Structure.RowBridgeShiftRouteProved
import RicciFlow.Bamler.Structure.Thm1528CoverViaPole
import RicciFlow.Bamler.Structure.Thm1528StarEmptyDimOneProof
import RicciFlow.Bamler.Structure.LimitRowWindowRadiusTransferProof
import RicciFlow.Bamler.Structure.Thm1528WindowChildrenClosed
import RicciFlow.Bamler.Structure.Thm1560WindowNullProof
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSubseqStarCoverUnif

/-! # Child (i-a) `NoncollapsedSpacetimeStarCover`: row bridge, Theorem 15.28(a), transport

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 15.28(a)
(`Thm_SS_dimension_bound_limit`, l.4988–4995) at `Δ = 4` (`Cor_working_ass_holds`, l.5996),
Lemma 15.16(b) (`Lem_tdrrm`, l.4741–4748), Lemma 19.1 and the reduction after it
(`Lem_slight_timeshift`, l.7380–7393).

`NoncollapsedSpacetimeStarCoverStatement` (child (i-a) of `SingularSliceStarCoverSplit.lean`,
frozen) is closed here, `noncollapsedSpacetimeStarCover_of_children`, over:

* `CanonicalSplittingRegularityFourStatement` (existing; the spine's `hcsr`, from hLim-Gen by
  `canonicalSplittingRegularityFour_of_hLimGen`). `Δ = 4` is needed: Assumption 15.6 at `Δ`
  gives the exponent `-n - 2 + Δ - ε`, and the frozen exponent is `-(n-2) - ε`; the proved
  `Δ = 2` (`canonicalSplittingRegularity_two_proved`) gives only `-n - ε`.
* (T) `RowBridgeStarTransportStatement` (Bamler III obligation, implementational): transport of
  `𝒮` and of `P*`-neighbourhoods through `RowBridgeIdentification` (`T_∞ = ∞`).
* (F) `NoncollapsedSpacetimeStarCoverFiniteStatement` (Bamler III obligation): the frozen
  statement for `T_∞ < ∞`, which waits for the `IsLimitRowSlabLimitOn` sibling.

Proved here, hypothesis-free apart from Assumption 15.6 at `Δ = 4`:

* `thm1528Cover_four_euclidean`: Theorem 15.28(a) at `Δ = 4` on `ℝⁿ` (`n ≥ 2`:
  `thm1528Cover_of_pole_le` with the proved `limitRowWindowRadiusTransfer`; `n = 1`:
  `thm1528Cover_dimOne`). This repeats `thm1528Cover_four` without importing its module.
* `rowLimitSingularStarCover_four`: on any limit-row slab limit `R`, `𝒮 ∩ P*(x₀; A, T, 0)` at
  negative times (`x₀` at time `0`) is covered by `≤ C r^{-(n-2)-ε}` sets `P*(q; r)` with `q` at
  negative times. Radius selection (`thm1528RadiusSelection`), a window `(-T - 1, 0)`
  (`exists_setting_restrict`), Theorem 15.28(a), and `𝒮 ⊆ 𝒮* = {r̃ = 0}`
  (`thm1528RadiusSingular_of_chartRealization`, `Lem_tdrrm`(b)).

No route through hstar (`NashRowStarCoverStatement'`), `NashTransferCoreStatement'`,
`NashRowOriginalRadius*`, `BoxesTwoSixteenEighteenSweep`, `NashRowStarCoverGlue` or
`Box*Closure` lemmas.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## Theorem 15.28(a) at `Δ = 4` on the limit `R` -/

/-- **Theorem 15.28(a) at `Δ = 4` on `ℝⁿ`**, every `n` (the cover statement carries Assumption
15.6 as its own hypothesis): `n ≥ 2` by `thm1528Cover_of_pole_le` (`4 ≤ n + 2`) with the proved
radius transfer, `n = 1` by `thm1528Cover_dimOne`, `n = 0` vacuous. -/
theorem thm1528Cover_four_euclidean (n : ℕ) :
    Thm1528CoverStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4 := by
  rcases n with _ | _ | n
  · intro _ hn
    exact absurd hn (NeZero.ne _)
  · exact thm1528Cover_dimOne
  · exact thm1528Cover_of_pole_le (by omega) limitRowWindowRadiusTransfer

/-- **`𝒮` of a limit-row slab limit is covered by `≲ r^{-(n-2)-ε}` sets `P*(q; r)`** (Theorem
15.28(a) at `Δ = 4` with `Lem_tdrrm`(b)). For `x₀` at time `0` and `P*(x₀; A, T, 0)`, every
singular point of the region at a negative time lies in `𝒮* = {r̃ = 0}` for the radius `r̃`
selected along a subsequence, on the window `(-T - 1, 0)` of a far tail; the cover of `𝒮*` has
centres in `𝒮*`, hence at negative times. -/
theorem rowLimitSingularStarCover_four {n : ℕ} [NeZero n]
    (hcsr : CanonicalSplittingRegularity.{0} n 4) {Y : ℝ}
    {Z : ℕ → LimitRow.{0} (EuclideanSpace ℝ (Fin n)) Y}
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{0} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) (x₀ : R.flow.SpaceTime) (hx₀ : (x₀.time : ℝ) = 0)
    (A Tm : ℝ≥0) (hbase : (x₀.time : ℝ) - Tm ∈ R.times) (ε : ℝ) (hε : 0 < ε) :
    ∃ rbar Cst : ℝ, 0 < rbar ∧ ∀ r : ℝ≥0, 0 < (r : ℝ) → (r : ℝ) ≤ rbar →
      ∃ c : Finset R.flow.SpaceTime, (∀ q ∈ c, (q.time : ℝ) < 0) ∧
        (c.card : ℝ) ≤ Cst * (r : ℝ) ^ (-((n : ℝ) - 2) - ε) ∧
        ∀ z ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase, z ∉ R.flow.regularPart →
          (z.time : ℝ) < 0 →
          ∃ q ∈ c, ∃ hb : (q.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ R.times,
            z ∈ R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb := by
  obtain ⟨rbar, Cst, hrbar, -, h⟩ :=
    thm1528Cover_four_euclidean n finrank_euclideanSpace_fin hcsr Y A Tm ε hε
  refine ⟨rbar, Cst, hrbar, fun r hr0 hr1 => ?_⟩
  obtain ⟨ψ, hψ, rad, hrad⟩ := thm1528RadiusSelection Y Z hlim φ R C hZ
  have hZ' := isLimitRowSlabLimit_subseq hZ hψ
  obtain ⟨N, hN⟩ := hZ'.exists_setting_restrict hlim (-(Tm : ℝ) - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hradN := hrad _ N hlt hS
  obtain ⟨c, hc, hcard, hcov⟩ := h Z hlim (φ ∘ ψ) R _ hZ' _ N hlt hS rad hradN
    (by linarith) x₀ hx₀ hbase r ⟨hr0, hr1⟩
  have hexp : -(n : ℝ) - 2 + ((4 : ℕ) : ℝ) - ε = -((n : ℝ) - 2) - ε := by push_cast; ring
  rw [hexp] at hcard
  refine ⟨c, fun q hq => (hc (Finset.mem_coe.2 hq)).1.2.1.2, hcard, ?_⟩
  intro z hz hzS hzneg
  have hzlo : (x₀.time : ℝ) - Tm ≤ z.time := by
    obtain ⟨hy, -⟩ := hz
    exact hy
  have hzt : (z.time : ℝ) ∈ Ioo (-(Tm : ℝ) - 1) 0 := ⟨by rw [hx₀] at hzlo; linarith, hzneg⟩
  have h0 : rad z = 0 :=
    thm1528RadiusSingular_of_chartRealization limitRowWindowChartRealization Y Z hlim
      (φ ∘ ψ) R _ hZ' _ N hlt hS rad hradN z hzS hzt
  exact hcov z ⟨⟨hzt, h0⟩, hz⟩

/-! ## The children -/

/-- **Child (T): transport of `𝒮` and of `P*` through the row-bridge identification
(`T_∞ = ∞`; Bamler III obligation, implementational).** For a limit-row slab limit `R` with
`RowBridgeIdentification L R` and a region `P*(z₀; A, T₋, T₊)` of `L`, there are a point `x₀`
of `R` at time `0`, `A'`, `T'` and time-preserving maps `Ψ : 𝒳^L → 𝒳^R`, `Θ : 𝒳^R → 𝒳^L` such
that every singular point `z` of the region goes to a singular point `Ψ z` of
`P*(x₀; A', T', 0)` at a negative time, and `Ψ z ∈ P*(q; r)` with `t_q < 0` gives
`z ∈ P*(Θ q; r)`.
*Source:* the identification `𝒳_{<0} = 𝒳^L` of the reduction after Lemma 19.1 (l.7393, l.7476)
with the extension `𝒳_0 = {x_max}` (l.647–648); `P*` (Definition 9.2 of Bamler II).
*Why true:* `Ψ` = inverse slice isometries of `ident.iso` followed by the inclusion of
`R.flow.restrict ident.subset`; `Θ q` = `ident.iso` of the restricted point (`t_q < 0` gives
`t_q ∈ L.limit.times = (-∞, 0)` by `ident.neg_mem`). Regularity: `FlowIsometry.isRegularPoint_iff`
and `isRegularPoint_restrict_iff_of_eq_Iio`. Kernels: `FlowIsometry.map_kernel` on the restricted
flow, and `W₁` is invariant under pushforward by isometries; all bases `t_q - r²` are negative,
hence times of `L`. `T' = T₋ - t_{z₀}` (so the bases agree, `-T' = t_{z₀} - T₋`) and
`A' = A + d_{W₁}(ν^R_{x₀;-T'}, ν^R_{Ψ z₀;-T'})` (triangle inequality); the last distance is
finite because `R` is `H_n`-concentrated (`IsLimitRowSlabLimit`, `CompactnessBounds`):
`d_{W₁}(ν_{x₀;b}, ν_{Ψ z₀;b}) ≤ ∫ d(w, Ψ z₀) dν_{x₀;t_{z₀}}(w)` by `W₁`-monotonicity, finite
by the variance bound.
*Size:* 150-250 (isometry pushforward of `W₁`, restriction of kernels, the finite moment). -/
def RowBridgeStarTransportStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤) (Y : ℝ)
    (Z : ℕ → LimitRow.{0} (EuclideanSpace ℝ (Fin n)) Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{0} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → RowBridgeIdentification L R →
    ∀ (z₀ : L.flow.SpaceTime) (A Tm Tp : ℝ≥0) (hbase : (z₀.time : ℝ) - Tm ∈ L.limit.times),
    ∃ (x₀ : R.flow.SpaceTime) (A' T' : ℝ≥0) (hbase' : (x₀.time : ℝ) - T' ∈ R.times)
      (Ψ : L.flow.SpaceTime → R.flow.SpaceTime) (Θ : R.flow.SpaceTime → L.flow.SpaceTime),
      (x₀.time : ℝ) = 0 ∧
      ∀ z ∈ L.flow.parabolicNeighborhood z₀ A Tm Tp hbase, z ∉ L.flow.regularPart →
        Ψ z ∈ R.flow.parabolicNeighborhood x₀ A' T' 0 hbase' ∧ Ψ z ∉ R.flow.regularPart ∧
        ((Ψ z).time : ℝ) < 0 ∧
        ∀ (q : R.flow.SpaceTime) (r : ℝ≥0), (q.time : ℝ) < 0 →
          ∀ hb : (q.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ R.times,
          Ψ z ∈ R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb →
          ∃ hb' : ((Θ q).time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ L.limit.times,
            z ∈ L.flow.parabolicNeighborhood (Θ q) r (r ^ 2) (r ^ 2) hb'

/-- **Child (F): the frozen statement for finite `T_∞` (Bamler III obligation).**
`NoncollapsedSpacetimeStarCoverStatement` for `T_∞ < ∞`.
*Source:* Theorem 15.28(a), l.4991–4995, whose setting (Subsection `subsec_setup_limit`,
l.4471–4480, `I_i = (-T_i, 0]`, `T_i → T_∞ ≤ ∞`) includes finite `T_∞`; `Δ = 4` by
`Cor_working_ass_holds`, l.5997.
*Why true:* the region `P*(z₀; A, T₋, T₊)` lies above the base time `t_{z₀} - T₋ > -T_∞`. Choose
`S ∈ (T₋ - t_{z₀}, T_∞)`. The window form of the bridge (`RowBridgeShiftWindowLimitStatement`,
J222/J234) gives rows with windows of length `> S` and a limit over `(-S, 0]`
(`IsLimitRowSlabLimitOn`) identified with `L` on `(-S, 0)` (`RowBridgeIdentificationOn`).
Theorem 15.28(a) only reads windows `(a, 0)` with `a > -S` (shift starts `< a`, no tolerance
`→ 0` needed), so the proof of `thm1528Cover_of_pole` runs over `IsLimitRowSlabLimitOn`; then
`𝒮 ⊆ 𝒮*` and the transport (T) on `(-S, 0)`, with `r̄² < S - (T₋ - t_{z₀})` so that the bases
`t_q - r²` of centres in the region are times of `L`.
*Size:* 400+ (the `IsLimitRowSlabLimitOn` siblings of the pole cover, radius selection and
`Lem_tdrrm`(b), plus the windowed transport); split next. -/
def NoncollapsedSpacetimeStarCoverFiniteStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    Tinf ≠ ⊤ →
    ∀ (z₀ : L.flow.SpaceTime) (A Tm Tp : ℝ≥0) (hbase : (z₀.time : ℝ) - Tm ∈ L.limit.times)
    (ε : ℝ), 0 < ε →
    ∃ rbar Cst : ℝ, 0 < rbar ∧ ∀ r : ℝ≥0, 0 < (r : ℝ) → (r : ℝ) ≤ rbar →
      ∃ c : Finset L.flow.SpaceTime,
        (c.card : ℝ) ≤ Cst * (r : ℝ) ^ (-((n : ℝ) - 2) - ε) ∧
        ∀ z ∈ L.flow.parabolicNeighborhood z₀ A Tm Tp hbase, z ∉ L.flow.regularPart →
          ∃ q ∈ c, ∃ hb : (q.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ L.limit.times,
            z ∈ L.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

/-! ## The glue -/

/-- **Child (i-a) over Assumption 15.6 at `Δ = 4`, (T) and (F).** For `T_∞ = ∞`: the proved row
bridge `noncollapsedRFLimitRowBridge` gives a limit-row slab limit `R` identified with `L`;
(T) moves the region into `P*(x₀; A', T', 0)` of `R`; `rowLimitSingularStarCover_four` covers
its singular points at negative times; `Θ` moves the cover back (`#Θ(c) ≤ #c`). For
`T_∞ < ∞`: (F). -/
theorem noncollapsedSpacetimeStarCover_of_children
    (hcsr : CanonicalSplittingRegularityFourStatement)
    (hT : RowBridgeStarTransportStatement)
    (hF : NoncollapsedSpacetimeStarCoverFiniteStatement) :
    NoncollapsedSpacetimeStarCoverStatement := by
  classical
  intro n _ Y₀ τ₀ Tinf L z₀ A Tm Tp hbase ε hε
  by_cases hinf : Tinf = ⊤
  · subst hinf
    obtain ⟨t', x', -, Y, σ, εs, hεs, hwin, hent, -, hεlim, φ, R, C, hZ, -, ⟨ident⟩⟩ :=
      noncollapsedRFLimitRowBridge n Y₀ τ₀ L
    have hlim : Tendsto (fun i => (L.bridgeRows Y σ t' x' εs hεs hwin hent i).tolerance)
        atTop (𝓝 0) := by
      simpa using hεlim
    obtain ⟨x₀, A', T', hbase', Ψ, Θ, hx₀, hΨ⟩ :=
      hT L Y _ φ R C hZ ident z₀ A Tm Tp hbase
    obtain ⟨rbar, Cst, hrbar, hcov⟩ :=
      rowLimitSingularStarCover_four (hcsr n) hlim hZ x₀ hx₀ A' T' hbase' ε hε
    refine ⟨rbar, Cst, hrbar, fun r hr0 hr1 => ?_⟩
    obtain ⟨c, hcneg, hcard, hcov'⟩ := hcov r hr0 hr1
    refine ⟨c.image Θ, ?_, ?_⟩
    · exact (by exact_mod_cast Finset.card_image_le : ((c.image Θ).card : ℝ) ≤ c.card).trans
        hcard
    · intro z hz hzS
      obtain ⟨hPz, hSz, hneg, htr⟩ := hΨ z hz hzS
      obtain ⟨q, hq, hb, hmem⟩ := hcov' (Ψ z) hPz hSz hneg
      obtain ⟨hb', hz'⟩ := htr q r (hcneg q hq) hb hmem
      exact ⟨Θ q, Finset.mem_image_of_mem Θ hq, hb', hz'⟩
  · exact hF L hinf z₀ A Tm Tp hbase ε hε

/-! ## The box binders -/

/-- **Box 2.16′ binder `hMink`** over Assumption 15.6 at `Δ = 4`, (T), (F), (i-b) and (ii). -/
theorem box216Mink_of_starCoverChildren (hcsr : CanonicalSplittingRegularityFourStatement)
    (hT : RowBridgeStarTransportStatement) (hF : NoncollapsedSpacetimeStarCoverFiniteStatement)
    (hB : SingularSliceTimeTransportStatement) (hdiam : SingularSlicePStarDiamStatement) :
    Box216MinkowskiStatement :=
  box216Mink_of_sliceGrandchildren (noncollapsedSpacetimeStarCover_of_children hcsr hT hF) hB
    hdiam

/-- **Boxes 2.18 / 2.18(e) binder `hmink`** over Assumption 15.6 at `Δ = 4`, (T), (F), (i-b)
and (ii). -/
theorem box218Mink_of_starCoverChildren (hcsr : CanonicalSplittingRegularityFourStatement)
    (hT : RowBridgeStarTransportStatement) (hF : NoncollapsedSpacetimeStarCoverFiniteStatement)
    (hB : SingularSliceTimeTransportStatement) (hdiam : SingularSlicePStarDiamStatement) :
    Box218MinkowskiStatement :=
  box218Mink_of_sliceGrandchildren (noncollapsedSpacetimeStarCover_of_children hcsr hT hF) hB
    hdiam

end RicciFlow.Bamler.Structure
