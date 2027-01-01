/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitPerLimitNull
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularity

/-! # The uniform subsequence cover of `𝒮*(κ)`, over source-step children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`. The leaf
`NoncollapsedRFLimitSubseqStarCoverUnifStatement` (`NoncollapsedRFLimitPerLimitNull.lean`) is
closed over three children, one per source step, in the Subsection 2.3 setting
(`Thm_more_general_F_limit`, l.666–671):

* `NoncollapsedRFLimitTdrrmStatement` (`Lem_tdrrm` (a), (b), l.4741–4748): one subsequence `κ`
  and a radius `r̃` on all of `𝒳_{<0}` that is the limit of the row curvature scales along `κ`
  (`IsSubseqCurvatureRadius`), with `r̃ = 0` on `𝒮*(κ)`;
* `CanonicalSplittingRegularityFourStatement` (`Cor_working_ass_holds`, l.5996, from
  `Prop_reg_codim_4`, l.5985): Assumption 15.6 at `Δ = 4` in every dimension, the exact
  hypothesis `hcsr` of the Box 2.16/2.18 closures;
* `NoncollapsedRFLimitSublevelCoverStatement` (`Prop_prelim_quanti_strat_XX` →
  `Prop_cover_sublevel_tdrrm`, l.4909–4945): under Assumption 15.6 at `Δ`, the sublevels
  `{r̃ ≤ r}` have countable-piece covers with `≤ C r^{-n-2+Δ-η}` centres in the sublevel.

Proved glue: `CanonicalSplittingRegularity.mono_delta` (the assumption at `Δ` gives it at every
smaller `Δ'`, `IsStronglySplit.mono_dimension`) and `setSliceCoverAt_of_radiusSublevelCover`,
the re-centring of 15.28(a) (l.4992–4995, l.5016): the sublevel cover at `r/2` of a superset of
`B ⊆ {r̃ = 0}` gives a cover of `B` with centres in `B` at radius `r`
(`parabolicNeighborhood_subset_reverse_of_le`, as in
`singularSliceCoverAt_of_setSliceCoverAt`).

Box #6, `bamStruct_thm_2_5*`, `Cor_RRstar_RR`, `Box210NullEveryStatement`,
`NoncollapsedRFLimitStarCoverStatement`, `NoncollapsedRFLimitSubseqSmoothSubsetStatement` and
`ℛ = ℛ*` are not used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal NNReal

universe u
namespace RicciFlow.Bamler.Structure

/-! ## The working assumption -/

/-- **Assumption 15.6 is monotone in `Δ`.** The alternatives at a smaller `Δ'` ask for MORE
split directions, so they imply those at `Δ` (`IsStronglySplit.mono_dimension`), with the
same tolerance `ε`. -/
theorem CanonicalSplittingRegularity.mono_delta {n Δ Δ' : ℕ}
    (h : CanonicalSplittingRegularity.{u} n Δ) (hΔ : Δ' ≤ Δ) :
    CanonicalSplittingRegularity.{u} n Δ' := by
  intro Y
  obtain ⟨ε, hε, hh⟩ := h Y
  refine ⟨ε, hε, ?_⟩
  intro M _ _ _ _ _ D S hi hreg hflow K hK p T r hr hwin hN halt
  refine hh M D S hi hreg hflow K hK p T r hr hwin hN ?_
  have h1 : (n : ℤ) + 3 - Δ ≤ (n : ℤ) + 3 - Δ' := by
    have : (Δ' : ℤ) ≤ Δ := by exact_mod_cast hΔ
    linarith
  have h2 : (n : ℤ) + 1 - Δ ≤ (n : ℤ) + 1 - Δ' := by
    have : (Δ' : ℤ) ≤ Δ := by exact_mod_cast hΔ
    linarith
  rcases halt with hs | ⟨hst, hs⟩
  · exact Or.inl (hs.mono_dimension h1)
  · exact Or.inr ⟨hst, hs.mono_dimension h2⟩

/-- **Child: Assumption 15.6 holds for `Δ = 4`** (`Cor_working_ass_holds`, l.5996), in every
dimension, for compact rows in `Type`. This is verbatim the hypothesis `hcsr` of
`Box216Closure`, `Box216ClosurePrime`, `Box218Closure` and `Box218eClosure`.

*Why true.* `Prop_reg_codim_4` (l.5985–5990): for `ε ≤ ε̄(Y)`, `𝒩_{x₀,t₀}(r²) ≥ -Y` and
`(x₀, t₀)` strongly `(n-1, ε, r)`-split, or strongly `(n-3, ε, r)`-split and `(ε, r)`-static,
give `r_Rm(x₀, t₀) ≥ ε r`; these are the two alternatives of `Aspt_working_ass` at `Δ = 4`
(`n + 3 - 4 = n - 1`, `n + 1 - 4 = n - 3`). Its proof is the `§16–17` cone engine (Cor 17.2 and
`Prop_eps_reg_codim_4_weaker`). -/
def CanonicalSplittingRegularityFourStatement : Prop :=
  ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{0} n 4

/-! ## The curvature scale in the limit along a subsequence -/

/-- **`r̃_Rm` along `κ`** (`Lem_tdrrm` (a), l.4743–4744): for every family of points converging
within the reindexed correspondence `𝔉 ∘ κ` (the empty time-wise set), the row curvature scales
`r_Rm(x'_{κ k})` converge to `r̃(x'_∞)`. Every limit point lies in `𝒳_{<0}`. -/
def IsSubseqCurvatureRadius {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (κ : ℕ → ℕ)
    (rad : L.flow.SpaceTime → ℝ≥0∞) : Prop :=
  ∀ X : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit (o.map κ)).flow.SpaceTime,
    (L.C.reindex (Option.map κ)).PointConvergesWithin (fun o => (X o).time)
      (fun o => (X o).point) ∅ →
    Tendsto (fun k => L.rowRadius (κ k) (X (some k))) atTop (𝓝 (rad (X none)))

/-- **Child: `Lem_tdrrm` in the Subsection 2.3 setting** (l.4741–4748, (a) and (b)), applied
to the original sequence: there are a strictly increasing `κ` and `r̃ : 𝒳_{<0} → [0, ∞]` such
that `r_Rm → r̃` along `κ` for converging points, and `r̃ = 0` on `𝒮*(κ)`, the complement of the
smooth-convergence set of the subsequence.

*Why true.* The proof of `Lem_tdrrm` (Claim 15.17, l.4772ff.): a diagonal argument over a
countable dense set of `𝒳_{<0}` and the uniform `1`-Lipschitz/time-derivative bounds of
`r_Rm` (l.4752–4753) give `κ` with pointwise convergence (a); if `x ∈ 𝒮*(κ)` had
`r̃(x) > 0`, the uniform curvature bounds on `P(xᵢ; r̃(x)/2)` would make `x` a point of smooth
convergence along `κ` (`Cl_rrm_RRstar_conv` (a), l.4772–4779), so (b). The transfer to the open
intervals `(-T_i, 0)` is `Thm_more_general_F_limit` (l.666). -/
def NoncollapsedRFLimitTdrrmStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial),
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ rad : L.flow.SpaceTime → ℝ≥0∞,
      IsSubseqCurvatureRadius L κ rad ∧
      ∀ z : L.flow.SpaceTime,
        z ∉ smoothSet (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map κ))
          (L.C.reindex (Option.map κ)) ∅
          (fun o => hS.ordConnected_times (o.map κ)) (fun o => hIn (o.map κ))
          (fun o => hS.regularPartsCompatible' (o.map κ)) → rad z = 0

/-! ## The sublevel cover -/

/-- **The sublevel cover of `Prop_cover_sublevel_tdrrm` at the time `t`** (l.4931–4935): pieces
`U A` exhausting the slice `𝒳_t`, each above a time `a + σ` with `a ∈ I`, such that for every
`η > 0` there are `r₀, C₀` with: for `r ∈ (0, r₀]`, `{rad ≤ r} ∩ U A` is covered by the
neighbourhoods `P*(q; r)` of at most `C₀ r^{-n-2+Δ-η}` centres `q ∈ {rad ≤ r} ∩ U A`. -/
def RadiusSublevelSliceCoverAt {I : Set ℝ} (F : MetricFlow.{u} I) (rad : F.SpaceTime → ℝ≥0∞)
    (n Δ : ℕ) (t : I) : Prop :=
  ∃ U : ℕ → Set F.SpaceTime,
    (∀ x : F.Slice t, ∃ A, (⟨t, x⟩ : F.SpaceTime) ∈ U A) ∧
    ∀ A, ∃ a σ : ℝ, a ∈ I ∧ 0 < σ ∧ (∀ z ∈ U A, a + σ ≤ (z.time : ℝ)) ∧
      ∀ η : ℝ, 0 < η → ∃ r₀ C₀ : ℝ, 0 < r₀ ∧ 0 ≤ C₀ ∧
        ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
          ∃ c : Finset F.SpaceTime, (c : Set F.SpaceTime) ⊆ {z | rad z ≤ r} ∩ U A ∧
            (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - η) ∧
            ∀ z ∈ U A, rad z ≤ r →
              ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I,
                z ∈ F.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

/-- **Child: `Prop_cover_sublevel_tdrrm` in the Subsection 2.3 setting, under Assumption 15.6
at `Δ`** (`Prop_prelim_quanti_strat_XX`, l.4909–4925, and `Prop_cover_sublevel_tdrrm`,
l.4931–4945), for `3 ≤ Δ ≤ n + 2` (so `k = n + 2 - Δ ∈ {0, …, n - 1}`, the range of
`Prop_prelim_quanti_strat_XX`), for every subsequence `κ` and every `r̃` along it.

*Why true.* Fix `t` and `-T ∈ (-T_∞, t)`; the pieces are `U A = P*(x_max; A, -T) ∩ 𝒳_{<0}`,
`A ∈ ℕ`, which exhaust `𝒳_t` (finite `W₁`-distances) and lie above `-T = a + σ` with
`a = -T - σ ∈ I` for small `σ` (left-open times). For `η > 0`, Proposition 15.26 with
`ε = min(η, ε̄)` gives `r̄, C` (decreasing `η` only strengthens `r^{-n-2+Δ-η}` for `r ≤ 1`):
points outside `𝒮̃^{ε, n+2-Δ}_{σ', ε}` have `r̃ ≥ c σ'` by Assumption 15.6
(l.4939–4943), so `{r̃ ≤ r} ⊆ 𝒮̃^{ε, n+2-Δ}_{c^{-1} r, ε}`, covered by `C r^{-n-2+Δ-ε}`
neighbourhoods (Prop 15.25(b), HK basic covering, l.4945). The transfer from the Section 15
setting to the open intervals `(-T_i, 0)` is `Thm_more_general_F_limit` (l.666). -/
def NoncollapsedRFLimitSublevelCoverStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (Δ : ℕ), CanonicalSplittingRegularity.{0} n Δ → 3 ≤ Δ → Δ ≤ n + 2 →
    ∀ (κ : ℕ → ℕ), StrictMono κ → ∀ rad : L.flow.SpaceTime → ℝ≥0∞,
      IsSubseqCurvatureRadius L κ rad →
      ∀ t : L.limit.times, RadiusSublevelSliceCoverAt L.flow rad n Δ t

/-! ## Re-centring onto a subset of `{r̃ = 0}` -/

/-- **The re-centring of Theorem 15.28(a)** (l.4992–4995, l.5016): a sublevel cover of `rad`
gives the cover of any `B ⊆ {rad = 0}` with centres in `B`. A centre `q` whose `P*(q; r/2)`
meets `B ∩ U A` is replaced by a point `q'` of that intersection and
`P*(q; r/2) ⊆ P*(q'; r)`; the count is that at `r/2`, so the constant is `C₀ / 2^e`, and `r₀`
shrinks to `min r₀ √σ` so that `t(q') - r² ≥ a`. -/
theorem setSliceCoverAt_of_radiusSublevelCover {I : Set ℝ} (F : MetricFlow.{u} I)
    (hI : OrdConnected I) (B : Set F.SpaceTime) (rad : F.SpaceTime → ℝ≥0∞)
    (hB : ∀ z ∈ B, rad z = 0) {n Δ : ℕ} (t : I) {η : ℝ} (hη : 0 < η)
    (hηΔ : η < (Δ : ℝ) - 2) (h : RadiusSublevelSliceCoverAt F rad n Δ t) :
    SetSliceCoverAt F B n Δ t := by
  classical
  obtain ⟨U, hUcov, hU⟩ := h
  refine ⟨U, fun x _ => hUcov x, fun A => ?_⟩
  obtain ⟨a, σ, ha, hσ, hUt, hc⟩ := hU A
  obtain ⟨r₀, C₀, hr₀, hC₀, hc⟩ := hc η hη
  set e : ℝ := -(n : ℝ) - 2 + (Δ : ℝ) - η with he
  refine ⟨a, σ, min r₀ (Real.sqrt σ), C₀ / 2 ^ e, η, ha, hσ,
    lt_min hr₀ (Real.sqrt_pos.2 hσ), by positivity, hη, hηΔ, hUt, fun r hr => ?_⟩
  have hr0 : (0 : ℝ) < r := hr.1
  have hrr₀ : (r : ℝ) ≤ r₀ := hr.2.trans (min_le_left _ _)
  have hrσ : (r : ℝ) ≤ Real.sqrt σ := hr.2.trans (min_le_right _ _)
  have hrσ2 : (r : ℝ) ^ 2 ≤ σ := by
    nlinarith [Real.sq_sqrt hσ.le, Real.sqrt_nonneg σ]
  have hhalf : ((r / 2 : ℝ≥0) : ℝ) = (r : ℝ) / 2 := by push_cast; ring
  have hr2 : ((r / 2 : ℝ≥0) : ℝ) ∈ Ioc (0 : ℝ) r₀ := by
    rw [hhalf]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨c, -, hcard, hcov⟩ := hc (r / 2) hr2
  let good : F.SpaceTime → Prop := fun q => ∃ q' ∈ B ∩ U A,
    ∃ hb : (q.time : ℝ) - ((r / 2) ^ 2 : ℝ≥0) ∈ I,
      q' ∈ F.parabolicNeighborhood q (r / 2) ((r / 2) ^ 2) ((r / 2) ^ 2) hb
  let f : F.SpaceTime → F.SpaceTime := fun q => if hq : good q then Classical.choose hq else q
  have hf : ∀ q (hq : good q), f q ∈ B ∩ U A ∧
      ∃ hb : (q.time : ℝ) - ((r / 2) ^ 2 : ℝ≥0) ∈ I,
        f q ∈ F.parabolicNeighborhood q (r / 2) ((r / 2) ^ 2) ((r / 2) ^ 2) hb := by
    intro q hq
    simp only [f, hq, ↓reduceDIte]
    exact Classical.choose_spec hq
  refine ⟨(c.filter good).image f, ?_, ?_, ?_⟩
  · intro q' hq'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq')
    exact (hf q (Finset.mem_filter.1 hq).2).1
  · have hpow : ((r / 2 : ℝ≥0) : ℝ) ^ e = (r : ℝ) ^ e / 2 ^ e := by
      rw [hhalf, Real.div_rpow hr0.le (by norm_num)]
    calc (((c.filter good).image f).card : ℝ) ≤ c.card := by
          exact_mod_cast Finset.card_image_le.trans (Finset.card_filter_le _ _)
      _ ≤ C₀ * ((r / 2 : ℝ≥0) : ℝ) ^ e := hcard
      _ = C₀ / 2 ^ e * (r : ℝ) ^ e := by rw [hpow]; ring
  · intro z hz hzB
    have hz0 : rad z ≤ ((r / 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [hB z hzB]
      exact zero_le
    obtain ⟨q, hq, hb, hzq⟩ := hcov z hz hz0
    have hgood : good q := ⟨z, ⟨hzB, hz⟩, hb, hzq⟩
    obtain ⟨⟨-, hq'U⟩, hb', hq'⟩ := hf q hgood
    have hlow : a ≤ ((f q).time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) := by
      have := hUt _ hq'U
      push_cast
      linarith
    have hbase : ((f q).time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I :=
      hI.out ha (f q).time.2 ⟨hlow, sub_le_self _ (r ^ 2).coe_nonneg⟩
    refine ⟨f q, Finset.mem_image_of_mem f (Finset.mem_filter.2 ⟨hq, hgood⟩), hbase, ?_⟩
    have hA : 2 * (r / 2) ≤ r := by
      rw [← NNReal.coe_le_coe]
      push_cast
      linarith
    have hT : (r / 2) ^ 2 + (r / 2) ^ 2 ≤ r ^ 2 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      nlinarith
    exact F.parabolicNeighborhood_subset_reverse_of_le (f q) q (r / 2) ((r / 2) ^ 2)
      ((r / 2) ^ 2) r (r ^ 2) (r ^ 2) hA hT hT hb' hbase hq' hzq

/-! ## The leaf -/

/-- **`NoncollapsedRFLimitSubseqStarCoverUnifStatement`, closed over the source steps.**
`Lem_tdrrm` gives `κ` and `r̃` with `𝒮*(κ) ⊆ {r̃ = 0}`; Assumption 15.6 at `Δ = 4` gives it at
`Δ = 3` (`mono_delta`, and `3 ≤ n + 2`); `Prop_cover_sublevel_tdrrm` at `Δ = 3` covers the
sublevels of `r̃` at every time along the SAME `κ`; re-centring with `η = 1/2 < Δ - 2 = 1`
gives the cover of `𝒮*(κ)`. -/
theorem noncollapsedRFLimitSubseqStarCoverUnif_of_children
    (htd : NoncollapsedRFLimitTdrrmStatement)
    (hwa : CanonicalSplittingRegularityFourStatement)
    (hcov : NoncollapsedRFLimitSublevelCoverStatement) :
    NoncollapsedRFLimitSubseqStarCoverUnifStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn
  obtain ⟨κ, hκ, rad, hrad, hzero⟩ := htd L hS hIn
  have hn : 1 ≤ n := NeZero.one_le
  have h3 : CanonicalSplittingRegularity.{0} n 3 := (hwa n).mono_delta (by norm_num)
  refine ⟨κ, hκ, fun t => ?_⟩
  exact setSliceCoverAt_of_radiusSublevelCover L.flow L.ordConnected _ rad hzero t
    (η := 1 / 2) (by norm_num) (by norm_num)
    (hcov L 3 h3 le_rfl (by omega) κ hκ rad hrad t)

end RicciFlow.Bamler.Structure
