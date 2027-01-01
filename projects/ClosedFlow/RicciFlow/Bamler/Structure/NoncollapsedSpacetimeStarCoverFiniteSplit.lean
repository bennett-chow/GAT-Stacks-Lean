/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowBridgeStarTransportProof
import RicciFlow.Bamler.Structure.RowBridgeShiftWindowLimitProof
import RicciFlow.Bamler.Structure.BoxParabolicRescale

/-! # Child (F) `NoncollapsedSpacetimeStarCoverFinite`: the star cover for `T_∞ < ∞`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 15.28(a)
(`Thm_SS_dimension_bound_limit`, l.4988–4995) in the setting of Subsection `subsec_setup_limit`
(l.4471–4480, `I_i = (-T_i, 0]`, `T_i → T_∞ ≤ ∞`), at `Δ = 4` (`Cor_working_ass_holds`, l.5996),
with Lemma 15.16(b) (`Lem_tdrrm`, l.4741–4748); the reduction after Lemma 19.1 (l.7393) over a
finite window; the parabolic rescaling of Bamler II.

`noncollapsedSpacetimeStarCoverFinite_of_children` closes the frozen child (F)
`NoncollapsedSpacetimeStarCoverFiniteStatement` of `NoncollapsedSpacetimeStarCoverSplit.lean`
over:

* `CanonicalSplittingRegularityFourStatement` (existing; Assumption 15.6 at `Δ = 4`);
* the proved finite-window bridge `boxFiniteWindowShared` (J234), used at `S = S'`;
* (W) `LimitRowSlabLimitOnStarCoverStatement`: `rowLimitSingularStarCover_four` over
  `IsLimitRowSlabLimitOn` on `(-S, 0]`;
* (TW) `RowBridgeStarTransportOnStatement`: the window sibling of (T) through
  `RowBridgeIdentificationOn`;
* (R1) the existing `NoncollapsedRFLimitRescaleExistsStatement` (J251, `T_∞ ≤ 1` only);
* (RT) `NoncollapsedSpacetimeStarCoverRescaleTransportStatement`: the cover through a parabolic
  identification.

Route: for `1 < T_∞ < ∞` and a region with base time `t_{z₀} - T₋ > -T_∞`, choose
`S ∈ (max(1, T₋ - t_{z₀}), T_∞)`; the bridge gives a limit `R` over `(-S, 0]` of bridge rows of
window length `> S`, identified with `L` on `(-S, 0)`; (TW) carries the region into
`P*(x₀; A', T', 0)` of `R`, (W) covers it, `Θ` carries the cover back. For `T_∞ ≤ 1`, rescale
by `λ² = 2 / T_∞` (R1) and transport the cover back (RT).

No route through hstar (`NashRowStarCoverStatement'`), `NashTransferCoreStatement'` or its
consumers, `NashRowOriginalRadius*`, `Lem_tdrrm`(g), `BoxesTwoSixteenEighteenSweep`,
`NashRowStarCoverGlue` or `Box*Closure` lemmas.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- **The star cover of one limit `L`** (the body of `NoncollapsedSpacetimeStarCoverStatement`
for a fixed `L`): for a region `P*(z₀; A, T₋, T₊)` and `ε > 0` there are `r̄, C` with, for
`r ∈ (0, r̄]`, at most `C r^{-(n-2)-ε}` points `q` whose `P*(q; r)` cover `𝒮` of the region. -/
def NoncollapsedSpacetimeStarCoverAt {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) : Prop :=
  ∀ (z₀ : L.flow.SpaceTime) (A Tm Tp : ℝ≥0) (hbase : (z₀.time : ℝ) - Tm ∈ L.limit.times)
    (ε : ℝ), 0 < ε →
    ∃ rbar Cst : ℝ, 0 < rbar ∧ ∀ r : ℝ≥0, 0 < (r : ℝ) → (r : ℝ) ≤ rbar →
      ∃ c : Finset L.flow.SpaceTime,
        (c.card : ℝ) ≤ Cst * (r : ℝ) ^ (-((n : ℝ) - 2) - ε) ∧
        ∀ z ∈ L.flow.parabolicNeighborhood z₀ A Tm Tp hbase, z ∉ L.flow.regularPart →
          ∃ q ∈ c, ∃ hb : (q.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ L.limit.times,
            z ∈ L.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

/-! ## The children -/

/-- **Child (W): Theorem 15.28(a) at `Δ = 4` with `𝒮 ⊆ 𝒮*` on a window limit** (sibling of the
proved `rowLimitSingularStarCover_four` over `IsLimitRowSlabLimitOn` on `(-S, 0]`).
For limit rows `Z` of window length `ε_k⁻¹ > S` and an `𝔽`-limit `(φ, R, C)` of their slab pairs
over `(-S, 0]`, `x₀` at time `0` and a region `P*(x₀; A, T, 0)` with base `-T > -S`, the singular
points of the region at negative times are covered by `≤ C r^{-(n-2)-ε}` sets `P*(q; r)`,
`t_q < 0`, with bases `t_q - r²` in `(-S, 0]`.
In TeX: $\#\{x'_i\} \le C r^{-(n-2)-\varepsilon}$, $\mathcal S \cap P^*(x_0; A, -T)_{<0}
\subset \bigcup_i P^*(x'_i; r)$.
*Source:* Theorem 15.28(a), l.4991–4995, in the setting l.4471–4480 with `T_∞ = S` (the rows
restricted to `(-S, 0]`; the entropy bound at scale `1` of `LimitRow` gives (2.13) by
monotonicity); `Lem_tdrrm`(b), l.4741–4748, for `𝒮 ⊆ 𝒮* = {r̃_Rm = 0}`.
*Why true:* the proof of `rowLimitSingularStarCover_four` reads only windows `(a, 0)` with
`-S < a < -T` (shift starts `-ε_k⁻¹ < -S < a` for every `k`, so no tolerance `→ 0` is needed):
radius selection on a subsequence, the setting adapter on `(a, 0)`, the pole cover
(Proposition 15.26 via `thm1528Cover_of_pole_le`), recentring, and `r̃ = 0` on `𝒮` at window
times. Choosing `r̄² < (S - T) / 2` keeps the bases of the centres above `-S`.
*Size:* 400+ (split first: `IsLimitRowSlabLimitOn` siblings of `exists_setting_restrict`,
`thm1528RadiusSelection`, `thm1528FullSublevelCoverPole` / `thm1528Cover_of_pole` and
`thm1528RadiusSingular_of_chartRealization`, each over `limitRowWindow`-style window data). -/
def LimitRowSlabLimitOnStarCoverStatement : Prop :=
  ∀ {n : ℕ} [NeZero n], CanonicalSplittingRegularity.{0} n 4 →
  ∀ {Y : ℝ} (Z : ℕ → LimitRow.{0} (EuclideanSpace ℝ (Fin n)) Y) (S : ℝ),
    (∀ k, S < (Z k).tolerance⁻¹) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
      (C : MetricFlow.Correspondence.{0, 0}
        (fun o => (varyingFamily (I := fun k => Icc (Z (φ k)).shiftStart 0)
          (fun k => (Z (φ k)).slabPair) R o).flow) (Ioc (-S) 0)),
    IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C →
    ∀ (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 →
    ∀ (A Tm : ℝ≥0) (hbase : (x₀.time : ℝ) - Tm ∈ R.times) (ε : ℝ), 0 < ε →
    ∃ rbar Cst : ℝ, 0 < rbar ∧ ∀ r : ℝ≥0, 0 < (r : ℝ) → (r : ℝ) ≤ rbar →
      ∃ c : Finset R.flow.SpaceTime, (∀ q ∈ c, (q.time : ℝ) < 0) ∧
        (c.card : ℝ) ≤ Cst * (r : ℝ) ^ (-((n : ℝ) - 2) - ε) ∧
        ∀ z ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase, z ∉ R.flow.regularPart →
          (z.time : ℝ) < 0 →
          ∃ q ∈ c, ∃ hb : (q.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ R.times,
            z ∈ R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

/-- **Child (TW): transport of `𝒮` and `P*` through the window identification** (sibling of the
proved (T) `rowBridgeStarTransport` over `RowBridgeIdentificationOn L R S`, `R` over `(-S, 0]`).
For a region `P*(z₀; A, T₋, T₊)` of `L` with base `t_{z₀} - T₋ > -S` there are `x₀` of `R` at
time `0`, `A'`, `T'` and maps `Ψ`, `Θ` as in (T).
*Source:* the identification `𝒳_{<0} = 𝒳^L` on `(-S, 0)` (l.7393 over a finite window,
l.4484) with `𝒳_0 = {x_max}` (l.647–648); `P*` is Definition 9.2 of Bamler II.
*Why true:* every point of the region has time in `[t_{z₀} - T₋, 0) ⊆ (-S, 0)`. `Ψ` = the
inverse of `ι.iso` (a flow isometry between the restrictions of `R.flow` and `L.flow` to
`(-S, 0)`) followed by the inclusion of the restriction; `Θ q` = `ι.iso` of `q` when
`t_q ∈ (-S, 0)`. Regularity: `FlowIsometry.isRegularPoint_iff` and `isRegularPoint_restrict_iff`
on both sides (`(-S, 0)` is open in `(-S, 0]` and in `(-T_∞, 0)`). `P*` with bases in `(-S, 0)`:
`FlowIsometry.mem_parabolicNeighborhood_iff` (membership in `P*` of a restriction is
membership in `P*` of the flow). `T' = T₋ - t_{z₀}`, `A' = A + A₂` with
`A₂ > d_{W₁}(ν_{x₀; t_{z₀}}, δ_{Ψ z₀})`, finite by `H_n`-concentration, and the two-centre
inclusion `parabolicNeighborhood_subset_of_mem_of_le`, exactly as in J255.
*Size:* 150–250 (port of `rowBridgeStarTransport`). -/
def RowBridgeStarTransportOnStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (S : ℝ) (R : MetricFlowPair.{0} (Ioc (-S) 0)), R.times = Ioc (-S) 0 →
    R.flow.IsHConcentrated (bamlerHn n) → RowBridgeIdentificationOn L R S →
    ∀ (z₀ : L.flow.SpaceTime) (A Tm Tp : ℝ≥0) (hbase : (z₀.time : ℝ) - Tm ∈ L.limit.times),
    -S < (z₀.time : ℝ) - Tm →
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

/-- **Child (RT): the star cover through a parabolic identification.** If `L'` (lifespan
`λ² T_∞`) is parabolically identified with `L` at scale `λ` and has the star cover, so does `L`.
In TeX: a cover of `𝒮' ∩ P*(z₀'; λA, λ²T₋, λ²T₊)` by `≤ C' (λr)^{-(n-2)-ε}` sets
`P*(q'; λr)` gives a cover of `𝒮 ∩ P*(z₀; A, T₋, T₊)` by as many sets `P*(q; r)`.
*Source:* parabolic rescaling of metric flows (Bamler II, Section 3: `𝒳^{λ, 0}` has times
`λ² t`, distances `λ d_t`, the same kernels), Definition 9.2 of Bamler II for `P*`.
*Why true:* `ι.iso` composed with the rescaling identifies `L'.flow` with `L.flow`, times
`t' = λ² t`, slice distances `d' = λ d`, kernels unchanged; so `W₁` distances scale by `λ`, and
`P*(x'; λA, λ²T₋, λ²T₊)` corresponds to `P*(x; A, T₋, T₊)`; regular points correspond (regular
charts of the rescaled flow are those of `L` with `g' = λ² g`; `isRegularPoint_iff`). Given
`z₀, A, T₋, T₊, ε`, apply the cover of `L'` to the image region with the same `ε`; take
`r̄ = r̄' / λ`, `C = C' λ^{-(n-2)-ε}`, and map the centres back.
*Size:* 150–250 (parabolic-rescale transport of `regularPart` and `parabolicNeighborhood`; the
flow-isometry half is as in (T)). -/
def NoncollapsedSpacetimeStarCoverRescaleTransportStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ Y₀' τ₀' : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (lam : ℝ≥0) [NeZero lam]
    (L' : NoncollapsedRFLimit n Y₀' τ₀' (ENNReal.ofReal ((lam : ℝ) ^ 2) * Tinf)),
    ParabolicRescaleIdentification L L' lam →
    NoncollapsedSpacetimeStarCoverAt L' → NoncollapsedSpacetimeStarCoverAt L

/-! ## The glue -/

/-- **(F) for `1 < T_∞ < ∞`** over Assumption 15.6 at `Δ = 4`, (W) and (TW). The finite-window
bridge at `S = S' ∈ (max(1, T₋ - t_{z₀}), T_∞)` gives a window limit `R` of bridge rows of
window length `> S`, identified with `L` on `(-S, 0)`; (TW) moves the region into
`P*(x₀; A', T', 0)`, (W) covers its singular points at negative times, `Θ` moves the cover back
(`#Θ(c) ≤ #c`). -/
theorem noncollapsedSpacetimeStarCoverAt_of_one_lt
    (hcsr : CanonicalSplittingRegularityFourStatement)
    (hW : LimitRowSlabLimitOnStarCoverStatement) (hT : RowBridgeStarTransportOnStatement)
    {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hTop : Tinf ≠ ⊤) (h1 : 1 < Tinf.toReal) : NoncollapsedSpacetimeStarCoverAt L := by
  classical
  intro z₀ A Tm Tp hbase ε hε
  obtain ⟨-, hblt⟩ : (z₀.time : ℝ) - Tm ∈ limitTimes Tinf :=
    (Set.ext_iff.mp L.times_eq _).mp hbase
  have hTT : ENNReal.ofReal Tinf.toReal = Tinf := ENNReal.ofReal_toReal hTop
  have hlt : (Tm : ℝ) - z₀.time < Tinf.toReal := by
    have h := (ENNReal.ofReal_lt_ofReal_iff (by linarith : (0 : ℝ) < Tinf.toReal)).mp
      (hblt.trans_eq hTT.symm)
    linarith
  set S : ℝ := (max 1 ((Tm : ℝ) - z₀.time) + Tinf.toReal) / 2 with hSdef
  have hm1 : (1 : ℝ) ≤ max 1 ((Tm : ℝ) - z₀.time) := le_max_left _ _
  have hm2 : (Tm : ℝ) - z₀.time ≤ max 1 ((Tm : ℝ) - z₀.time) := le_max_right _ _
  have hmT : max 1 ((Tm : ℝ) - z₀.time) < Tinf.toReal := max_lt h1 hlt
  have hS1 : 1 < S := by rw [hSdef]; linarith
  have hSb : -S < (z₀.time : ℝ) - Tm := by rw [hSdef]; linarith
  have hSlt : ENNReal.ofReal S < Tinf := by
    calc ENNReal.ofReal S < ENNReal.ofReal Tinf.toReal :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by rw [hSdef]; linarith)
      _ = Tinf := hTT
  obtain ⟨t', x', -, Y, σ, εs, hεs, hwin, hent, -, hS', φ, R, C, hZ, ⟨ι⟩⟩ :=
    boxFiniteWindowShared n Y₀ τ₀ Tinf L S S hS1 le_rfl hSlt hSlt.le
  have hH : R.flow.IsHConcentrated (bamlerHn n) := by
    have h := (hZ.2.2.2.1 (Ioc (-S) 0) subset_rfl).concentrated
    rwa [finrank_euclideanSpace_fin] at h
  obtain ⟨x₀, A', T', hbase', Ψ, Θ, hx₀, hΨ⟩ :=
    hT L S R hZ.2.1 hH ι z₀ A Tm Tp hbase hSb
  obtain ⟨rbar, Cst, hrbar, hcov⟩ :=
    hW (hcsr n) (L.bridgeRows Y σ t' x' εs hεs hwin hent) S (fun k => hS' k) φ R C hZ x₀ hx₀
      A' T' hbase' ε hε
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

/-- **Child (F) over Assumption 15.6 at `Δ = 4`, (W), (TW), (R1) and (RT).** For `T_∞ < ∞`
rescale by `λ² = 2 / T_∞` (R1), so that `T'_∞ = 2 > 1`; the `1 < T_∞` case gives the cover of
`L'`, and (RT) carries it back to `L`. -/
theorem noncollapsedSpacetimeStarCoverFinite_of_children
    (hcsr : CanonicalSplittingRegularityFourStatement)
    (hW : LimitRowSlabLimitOnStarCoverStatement) (hT : RowBridgeStarTransportOnStatement)
    (hR1 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleExistsStatement n)
    (hRT : NoncollapsedSpacetimeStarCoverRescaleTransportStatement) :
    NoncollapsedSpacetimeStarCoverFiniteStatement := by
  intro n _ Y₀ τ₀ Tinf L hTop
  change NoncollapsedSpacetimeStarCoverAt L
  have hpos := L.toReal_Tinf_pos hTop
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ≥0, (lam : ℝ) ^ 2 = 2 / Tinf.toReal :=
    ⟨⟨Real.sqrt (2 / Tinf.toReal), Real.sqrt_nonneg _⟩, Real.sq_sqrt (by positivity)⟩
  have hne : lam ≠ 0 := by
    rintro rfl
    have h2 : (0 : ℝ) < 2 / Tinf.toReal := by positivity
    rw [← hlam] at h2
    simp at h2
  have : NeZero lam := ⟨hne⟩
  obtain ⟨L', ⟨ι⟩⟩ := hR1 n Y₀ τ₀ Tinf L lam
  have hT' : ENNReal.ofReal ((lam : ℝ) ^ 2) * Tinf = ENNReal.ofReal 2 := by
    rw [hlam]
    exact ofReal_two_div_mul hTop hpos
  refine hRT L lam L' ι (noncollapsedSpacetimeStarCoverAt_of_one_lt hcsr hW hT L' ?_ ?_)
  · rw [hT']
    exact ofReal_two_window.1
  · rw [hT']
    exact ofReal_two_window.2

/-! ## Consumers -/

/-- **Child (i-a) over Assumption 15.6 at `Δ = 4`, (W), (TW), (R1) and (RT)** ((T) proved). -/
theorem noncollapsedSpacetimeStarCover_of_finiteChildren
    (hcsr : CanonicalSplittingRegularityFourStatement)
    (hW : LimitRowSlabLimitOnStarCoverStatement) (hT : RowBridgeStarTransportOnStatement)
    (hR1 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleExistsStatement n)
    (hRT : NoncollapsedSpacetimeStarCoverRescaleTransportStatement) :
    NoncollapsedSpacetimeStarCoverStatement :=
  noncollapsedSpacetimeStarCover_of_csr_finite hcsr
    (noncollapsedSpacetimeStarCoverFinite_of_children hcsr hW hT hR1 hRT)

/-- **Box 2.16′ binder `hMink`** over Assumption 15.6 at `Δ = 4`, (W), (TW), (R1), (RT), (i-b)
and (ii). -/
theorem box216Mink_of_csr_finiteChildren (hcsr : CanonicalSplittingRegularityFourStatement)
    (hW : LimitRowSlabLimitOnStarCoverStatement) (hT : RowBridgeStarTransportOnStatement)
    (hR1 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleExistsStatement n)
    (hRT : NoncollapsedSpacetimeStarCoverRescaleTransportStatement)
    (hB : SingularSliceTimeTransportStatement) (hdiam : SingularSlicePStarDiamStatement) :
    Box216MinkowskiStatement :=
  box216Mink_of_csr_finite hcsr (noncollapsedSpacetimeStarCoverFinite_of_children hcsr hW hT hR1
    hRT) hB hdiam

/-- **Boxes 2.18 / 2.18(e) binder `hmink`** over Assumption 15.6 at `Δ = 4`, (W), (TW), (R1),
(RT), (i-b) and (ii). -/
theorem box218Mink_of_csr_finiteChildren (hcsr : CanonicalSplittingRegularityFourStatement)
    (hW : LimitRowSlabLimitOnStarCoverStatement) (hT : RowBridgeStarTransportOnStatement)
    (hR1 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleExistsStatement n)
    (hRT : NoncollapsedSpacetimeStarCoverRescaleTransportStatement)
    (hB : SingularSliceTimeTransportStatement) (hdiam : SingularSlicePStarDiamStatement) :
    Box218MinkowskiStatement :=
  box218Mink_of_csr_finite hcsr (noncollapsedSpacetimeStarCoverFinite_of_children hcsr hW hT hR1
    hRT) hB hdiam

end RicciFlow.Bamler.Structure
