/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSlabLimitOnStarCoverSplit
import RicciFlow.Bamler.Structure.Thm1528CoverViaPole
import RicciFlow.Bamler.Structure.Thm1528StarEmptyDimOneProof

/-! # Child (W3) `LimitRowSlabLimitOnCover`: Theorem 15.28(a) at `Δ = 4` on a window

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 15.28(a)
(`Thm_SS_dimension_bound_limit`, l.4991–4995) at `Δ = 4`, over Proposition 15.26
(`Prop_cover_sublevel_tdrrm`, l.4931–4935), in the setting of Subsection `subsec_setup_limit`
(l.4471–4480) with `I_∞ = (-S, 0]`.

`limitRowSlabLimitOnCover_of_children` proves the frozen child (W3)
`LimitRowSlabLimitOnCoverStatement E n` of `LimitRowSlabLimitOnStarCoverSplit.lean`, for every
`n`, as the window port of `thm1528Cover_of_pole` (`n ≥ 2`) and of `thm1528Cover_dimOne`
(`n = 1`, proved here: `limitRowSlabLimitOn_star_empty_of_finrank_le_one`).

The full-slab proof routes through two statements typed over `IsLimitRowSlabLimit`; their window
siblings are the two children here:

* (W3a) `LimitRowSlabLimitOnPoleSublevelCoverStatement`: Proposition 15.26 on a window limit for
  rows ending at their pole (sibling of `Thm1528FullSublevelCoverPoleStatement`, constants per
  limit);
* (W3b) `LimitRowSlabLimitOnPoleRadiusStatement`: a radius `r̃^tr` of the pole-truncated rows
  along a subsequence, on every window, vanishing on `𝒮* = {r̃ = 0}` (sibling of
  `thm1528RadiusSelection` for `LimitRow.poleTrunc` rows together with
  `thm1528_radius_zero_poleTrunc`).

The glue (`n ≥ 2`): cover `{r̃^tr ≤ r/3} ⊇ 𝒮*` by (W3a) and recentre each cell at a point of
`𝒮*` (factor `3` in `r`); `r² ≤ a + S` keeps the bases `t_{x'} - r²` in `(-S, 0]`.

No route through hstar (`NashRowStarCoverStatement'`), `NashTransferCoreStatement'` or its
consumers, `NashRowOriginalRadius*`, `Lem_tdrrm`(g), `BoxesTwoSixteenEighteenSweep`,
`NashRowStarCoverGlue` or `Box*Closure` lemmas.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (W3a): Proposition 15.26 on a window limit for rows ending at their pole** (sibling
of `Thm1528FullSublevelCoverPoleStatement`, constants chosen per limit). For rows ending at
their pole time (`IsGreatest (Z i).D.carrier (Z i).T`, the source's `I_i = (-T_i, 0]`) of window
length `ε_k⁻¹ > S`, an `𝔽`-limit `(φ, R, C)` over `(-S, 0]`, a radius `r̃` on every window
`(a, 0)`, `-S < a`, `T < S`, `x₀` at time `0` and `ε > 0`: for small `r`, at most
`C r^{-n-2+Δ-ε}` cells `P*(x'; r)` cover `{r̃ ≤ r} ∩ P*(x₀; A, T, 0)` below the top.
In TeX: $\{\tilde r_{\operatorname{Rm}} \le r\} \cap P^*(x_\infty; A, -T) \subset
\bigcup_{i \le N} P^*(x'_i; r)$, $N \le C r^{-n-2+\Delta-\varepsilon}$.
*Source:* Proposition 15.26, l.4931–4935, in the setting l.4471–4480 with `T_∞ = S`.
*Why true:* the proof of `thm1528FullSublevelCoverPole`: transport of the proved
original-sequence lemma `exists_continuous_eventual_originalRadius_sublevel_cover`, whose limit
time set is general (here `R.times = (-S, 0]`, `hpast` for `ε' = min ε √((S - T)/2)`; the
exponent loss is absorbed for `r ≤ 1`). Near `P*(x₀; A, T, 0)` (times `≥ -T > -S`) the slab
radius and the row radius agree on `{r̃ ≤ r}` once `r² < S - T`
(`pole_curvatureRadius_ge`, `pole_min_curvatureRadius_le` with `ρ² ≤ t - shiftStart`), which
replaces `shiftStart → -∞` of the full-slab proof (restrict the limit to a window above `-S`).
*Size:* 200–300 (port of `thm1528FullSublevelCoverPole`'s transport). -/
def LimitRowSlabLimitOnPoleSublevelCoverStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{0} n Δ → Δ ≤ n + 2 →
  ∀ {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y), (∀ i, IsGreatest (Z i).D.carrier (Z i).T) →
    ∀ S : ℝ, (∀ k, S < (Z k).tolerance⁻¹) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
        (Ioc (-S) 0)),
    IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C →
    ∀ rad : R.flow.SpaceTime → ℝ≥0∞,
      (∀ (a : ℝ) (M : ℕ), -S < a →
        Setting (limitRowWindowOn Z φ R M a) (limitRowWindowCorrespondenceOn Z φ R C M a)
          (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
        IsThm1528RadiusOn Z φ R C M a rad) →
    ∀ (A Tm : ℝ≥0), (Tm : ℝ) < S →
    ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 →
    ∀ hbase : (x₀.time : ℝ) - Tm ∈ R.times, ∀ ε : ℝ, 0 < ε →
    ∃ rbar Cst : ℝ, 0 < rbar ∧ ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) rbar →
      ∃ c : Finset R.flow.SpaceTime,
        (c.card : ℝ) ≤ Cst * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - ε) ∧
        ∀ z ∈ {z : R.flow.SpaceTime | (z.time : ℝ) < 0 ∧ rad z ≤ (r : ℝ≥0∞)} ∩
            R.flow.parabolicNeighborhood x₀ A Tm 0 hbase,
          ∃ q ∈ c, ∃ hb : (q.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ R.times,
            z ∈ R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

variable (E) in
/-- **Child (W3b): a pole-truncated radius on a window limit, vanishing on `𝒮*`** (sibling of
`thm1528RadiusSelection` applied to `LimitRow.poleTrunc` rows, together with
`thm1528_radius_zero_poleTrunc`). For limit rows of window length `> S`, an `𝔽`-limit
`(φ, R, C)` over `(-S, 0]`, a window `(a, 0)`, `-S < a`, with its `Setting` and a radius `r̃` on
it: along a subsequence `ψ`, with a correspondence `C'` (the reindexed `C`), the pole-truncated
rows form an `𝔽`-limit over `(-S, 0]`, carrying a radius `r̃^tr` on every window, and
`r̃ = 0 ⇒ r̃^tr = 0` at the times of `(a, 0)`.
*Source:* Lemma 15.16(a), l.4741–4748 (Claims 15.17–15.18), for the rows truncated at their
poles (`I_i = (-T_i, 0]`, l.4475); the comparison is the padding argument of the proof of
Theorem 15.28(a).
*Why true:* `poleTrunc` keeps the slab pair (definitionally), so `C` reindexed along `ψ` is a
limit of the truncated rows; the selection is (W2) for these rows (`thm1528RadiusSelection`'s
proof, one window at a time). For `z` at a time `t ∈ (a, 0)` with `r̃(z) = 0`, a window
sequence of the subsequence, padded (`pointConvergesWithin_padSubseq`), converges within the
window `(a, 0)` of `C`, so its row radii tend to `0`; with `ρ² = min (-t, t - a) / 2`,
`min (r^tr, ρ) ≤ r` eventually (`poleTrunc_min_curvatureRadius_le`, `shiftStart < -S < a`),
so `r̃^tr(z) = 0`.
*Size:* 150–250 (port of `thm1528_radius_zero_poleTrunc` over `limitRowWindowOn`, plus (W2)). -/
def LimitRowSlabLimitOnPoleRadiusStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y) (S : ℝ),
    (∀ k, S < (Z k).tolerance⁻¹) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
        (Ioc (-S) 0)),
    IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C → ∀ (a : ℝ) (M : ℕ), -S < a →
    Setting (limitRowWindowOn Z φ R M a) (limitRowWindowCorrespondenceOn Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ rad : R.flow.SpaceTime → ℝ≥0∞, IsThm1528RadiusOn Z φ R C M a rad →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ C' : MetricFlow.Correspondence.{0, 0}
          (fun o => (limitRowFamilyOn (fun i => (Z i).poleTrunc) (φ ∘ ψ) R o).flow)
          (Ioc (-S) 0),
        IsLimitRowSlabLimitOn (fun i => (Z i).poleTrunc) (φ ∘ ψ) (Ioc (-S) 0) R C' ∧
        ∃ rad' : R.flow.SpaceTime → ℝ≥0∞,
          (∀ (a' : ℝ) (M' : ℕ), -S < a' →
            Setting (limitRowWindowOn (fun i => (Z i).poleTrunc) (φ ∘ ψ) R M' a')
              (limitRowWindowCorrespondenceOn (fun i => (Z i).poleTrunc) (φ ∘ ψ) R C' M' a')
              (∅ ∩ Ioo a' 0) (bamlerHn (Module.finrank ℝ E)) →
            IsThm1528RadiusOn (fun i => (Z i).poleTrunc) (φ ∘ ψ) R C' M' a' rad') ∧
          ∀ z ∈ thm1528Star rad a, rad' z = 0

/-! ## Dimension one: `𝒮*` is empty -/

/-- **`𝒮*` is empty on a window in dimension `≤ 1`** (window sibling of
`thm1528StarEmptyLargeDelta_dimOne`): every row radius is `⊤`, and every window point is the
limit of a window family, so `r̃ = ⊤` at every window point. -/
theorem limitRowSlabLimitOn_star_empty_of_finrank_le_one [NeZero (Module.finrank ℝ E)]
    (hE : Module.finrank ℝ E ≤ 1) {Y : ℝ} {Z : ℕ → LimitRow.{0} E Y} {S : ℝ}
    (hS : ∀ k, S < (Z k).tolerance⁻¹) {φ : ℕ → ℕ} {R : MetricFlowPair.{0} (Ioc (-S) 0)}
    {C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
      (Ioc (-S) 0)}
    (hZ : IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C) {a : ℝ} {M : ℕ} (ha : -S < a)
    (hSet : Setting (limitRowWindowOn Z φ R M a) (limitRowWindowCorrespondenceOn Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {rad : R.flow.SpaceTime → ℝ≥0∞} (hrad : IsThm1528RadiusOn Z φ R C M a rad) :
    thm1528Star rad a = ∅ := by
  have hlt := (limitRowSlabLimitOnSetting Z S hS φ R C hZ a ha.le M).1
  ext z
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨hsw, h0⟩
  have hne : ∀ k, ((limitRowWindowOn Z φ R M a (some k)).times).Nonempty :=
    fun k => ⟨z.time, hSet.fullyDefined (some k)
      ⟨⟨((hlt k).trans hsw.1).le, hsw.2.le⟩, hsw⟩⟩
  obtain ⟨X, hX, hconv, -⟩ := hSet.converges.exists_pointConvergesWithin_of_full_times
    (hSet.ordConnected none) (fun k => hSet.fullyDefined (some k)) hne hSet.hConcentrated
    (limitRowWindowPointOn Z φ R M a z.time.2 hsw z.point)
  have h := hrad z hsw X hX hconv
  have htop : (fun k => curvatureRadius (Z (φ (k + M))).S
      (limitRowWindowRowPointOn Z φ R M a k (X (some k)))
      ((Z (φ (k + M))).T + (X (some k)).time)) = fun _ => (⊤ : ℝ≥0∞) :=
    funext fun k => limitRow_curvatureRadius_eq_top_of_finrank_le_one _ hE _ _
  rw [htop] at h
  have heq : (⊤ : ℝ≥0∞) = rad z := tendsto_nhds_unique tendsto_const_nhds h
  rw [h0] at heq
  exact ENNReal.top_ne_zero heq

/-! ## (W3) over (W3a) and (W3b) -/

/-- **(W3) Theorem 15.28(a) at `Δ = 4` on a window**, over (W3a) and (W3b). `n ≤ 1`: `𝒮*` is
empty. `n ≥ 2`: cover `{r̃^tr ≤ r/3} ⊇ 𝒮*` by (W3a) for the pole-truncated rows and the radius
`r̃^tr` of (W3b), then recentre each cell meeting `𝒮* ∩ P*(x₀; A, T, 0)` at one of its points
(as in `thm1528Cover_of_pole`); `r² ≤ a + S` keeps the new bases in `(-S, 0]`. -/
theorem limitRowSlabLimitOnCover_of_children (n : ℕ)
    (hcov : LimitRowSlabLimitOnPoleSublevelCoverStatement E n 4)
    (hpole : LimitRowSlabLimitOnPoleRadiusStatement E) :
    LimitRowSlabLimitOnCoverStatement E n := by
  intro _ hn hcsr Y Z S hS φ R C hZ a M ha hSet rad hrad A Tm haT x₀ hx₀ hbase ε hε
  classical
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · -- `n ≤ 1`: `𝒮*` is empty
    have hE : Module.finrank ℝ E ≤ 1 := by omega
    have hemp := limitRowSlabLimitOn_star_empty_of_finrank_le_one hE hS hZ ha hSet hrad
    refine ⟨1, 0, one_pos, fun r _ => ⟨∅, by simp, by simp, ?_⟩⟩
    rintro z ⟨hz, -⟩
    rw [hemp] at hz
    exact hz.elim
  have hmem : ∀ x : ℝ, x ∈ Ioc (-S) 0 → x ∈ R.times := fun x hx =>
    (Set.ext_iff.mp hZ.2.1 x).2 hx
  have hTmS : (Tm : ℝ) < S := by linarith
  have hsa : 0 < a + S := by linarith
  obtain ⟨ψ, -, C', hZt, rad', hrad', hzero⟩ := hpole Z S hS φ R C hZ a M ha hSet rad hrad
  obtain ⟨rb, Cs, hrb, h⟩ := hcov hn hcsr (by omega) (fun i => (Z i).poleTrunc)
    (fun i => (Z i).isGreatest_poleTrunc) S hS (φ ∘ ψ) R C' hZt rad' hrad' A Tm hTmS x₀ hx₀
    hbase ε hε
  refine ⟨min (3 * rb) (Real.sqrt (a + S)), Cs / (3 : ℝ) ^ (-((n : ℝ) - 2) - ε),
    lt_min (by positivity) (Real.sqrt_pos.mpr hsa), ?_⟩
  intro r hr
  have hr0 : 0 < (r : ℝ) := hr.1
  have hr3 : (r : ℝ) ≤ 3 * rb := hr.2.trans (min_le_left _ _)
  have hrS : (r : ℝ) ^ 2 ≤ a + S := by
    have h1 : (r : ℝ) ≤ Real.sqrt (a + S) := hr.2.trans (min_le_right _ _)
    calc (r : ℝ) ^ 2 ≤ Real.sqrt (a + S) ^ 2 := by gcongr
      _ = a + S := Real.sq_sqrt hsa.le
  -- bases of cells centred on `𝒮*` with radius `≤ r`
  have hbase' : ∀ y ∈ thm1528Star rad a, ∀ ρ : ℝ≥0, (ρ : ℝ) ≤ r →
      (y.time : ℝ) - ((ρ ^ 2 : ℝ≥0) : ℝ) ∈ R.times := by
    intro y hy ρ hρ
    have hρ2 : (ρ : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by gcongr
    have hy1 : a < (y.time : ℝ) := hy.1.1
    have hy2 : (y.time : ℝ) < 0 := hy.1.2
    refine hmem _ ⟨?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      nlinarith [sq_nonneg (ρ : ℝ)]
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, (s : ℝ) = (r : ℝ) / 3 := ⟨r / 3, by push_cast; ring⟩
  have hs0 : 0 < s := by rw [← NNReal.coe_pos, hs]; positivity
  obtain ⟨c, hcard, hcov⟩ := h s ⟨by rw [hs]; positivity, by rw [hs]; linarith⟩
  rw [show -(n : ℝ) - 2 + ((4 : ℕ) : ℝ) - ε = -((n : ℝ) - 2) - ε by push_cast; ring] at hcard
  let P := R.flow.parabolicNeighborhood x₀ A Tm 0 hbase
  let T : R.flow.SpaceTime → Set R.flow.SpaceTime := fun q =>
    {y | y ∈ thm1528Star rad a ∩ P ∧ ∃ hb : (q.time : ℝ) - ((s ^ 2 : ℝ≥0) : ℝ) ∈ R.times,
      y ∈ R.flow.parabolicNeighborhood q s (s ^ 2) (s ^ 2) hb}
  let f : R.flow.SpaceTime → R.flow.SpaceTime := fun q =>
    if hq : (T q).Nonempty then hq.some else q
  have hf : ∀ q, (T q).Nonempty → f q ∈ T q := fun q hq => by
    simp only [f, hq, ↓reduceDIte]
    exact hq.some_mem
  refine ⟨(c.filter fun q => (T q).Nonempty).image f, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    exact (hf q (Finset.mem_filter.mp hq).2).1.1
  · have h1 : (((c.filter fun q => (T q).Nonempty).image f).card : ℝ) ≤ c.card := by
      exact_mod_cast Finset.card_image_le.trans (Finset.card_filter_le _ _)
    refine h1.trans (hcard.trans (le_of_eq ?_))
    rw [hs, Real.div_rpow hr0.le (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  · intro z hz
    obtain ⟨hzs, hzP⟩ := hz
    have hz0' : rad' z = 0 := hzero z hzs
    have hzsl : z ∈ {z : R.flow.SpaceTime | (z.time : ℝ) < 0 ∧ rad' z ≤ (s : ℝ≥0∞)} ∩ P :=
      ⟨⟨hzs.1.2, by rw [hz0']; exact bot_le⟩, hzP⟩
    obtain ⟨q, hqc, hb, hzq⟩ := hcov z hzsl
    have hqT : (T q).Nonempty := ⟨z, ⟨hzs, hzP⟩, hb, hzq⟩
    obtain ⟨⟨hfs, -⟩, _hb', hfq⟩ := hf q hqT
    refine ⟨f q, Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hqc, hqT⟩),
      hbase' (f q) hfs r le_rfl, ?_⟩
    refine parabolicNeighborhood_subset_of_overlap_of_le R.flow q (f q) s s (s ^ 2) (s ^ 2)
      (s ^ 2) (s ^ 2) r (r ^ 2) (r ^ 2) ?_ ?_ ?_ hb
      (hbase' (f q) hfs s (by rw [hs]; linarith)) _
      ⟨f q, hfq, mem_parabolicNeighborhood_self R.flow (f q) s (s ^ 2) (s ^ 2) hs0 _⟩ hzq
    · rw [← NNReal.coe_le_coe]
      push_cast
      linarith
    · rw [← NNReal.coe_le_coe]
      push_cast
      rw [hs]
      nlinarith [sq_nonneg (r : ℝ)]
    · rw [← NNReal.coe_le_coe]
      push_cast
      rw [hs]
      nlinarith [sq_nonneg (r : ℝ)]

end RicciFlow.Bamler.Structure
