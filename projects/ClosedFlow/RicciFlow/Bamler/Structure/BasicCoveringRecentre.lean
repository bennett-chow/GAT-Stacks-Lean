/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitPoleSublevelCover

/-! # Recentring parabolic covers at the same radius (gap (3) of the room-pole bridge)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_cover_sublevel_tdrrm`
(l.4931–4945), whose proof uses the basic covering of Bamler I, arXiv:2008.07093,
`HK08-arxiv-3.tex`, Theorem 9.11 (`Thm_covering`, l.1951–1957), passed to the limit as in
`Lem_pass_covering_limit` (Bamler III, l.4869–4896).

`NoncollapsedRFLimitRoomPoleCoverStatement` (Lane C) asks for covers of every subset `S` of
`{t + σ ≤ t(x₁), r̃ ≤ r} ∩ P*(x₁; A, T⁻, 0)` by cells `P*(q; r)` with centres `q ∈ S`.
Proposition 15.26 (Lane A's `thm1528FullSublevelCoverPole`) gives centres in the whole sublevel
only. Applying it at `r / 2` does not help: it covers `{r̃ ≤ r / 2}`, not `{r̃ ≤ r}`. So the
recentring at the same radius has two parts.

1. **Elementary recentring (proved).** `ParabolicCoverRecentreStatement`: a cover of `S` by
   cells `P*(p; ρ)` with `2ρ ≤ r` gives a cover of `S` by cells `P*(q; r)` with centres
   `q ∈ S`, and no more centres. For each cell meeting `S`, pick a point `q` of `S` in it;
   `P*(p; ρ) ⊆ P*(q; r)` (`parabolicNeighborhood_subset_reverse_of_le`).
2. **Basic covering (child).** `NoncollapsedRFLimitBasicCoveringStatement`: in the limit, each
   `P*(q; r)` is covered by at most `N` cells `P*(p; r/2)`. This is Bamler I, Theorem 9.11 with
   `A = 1`, `T^± = 1`, `λ = 1/2`, passed to the limit.

`noncollapsedRFLimitRoomPoleCover_of_plain` composes them: from a plain cover of the sublevel
(cells `P*(q; r)`, centres in `P*(x₁; A, T⁻, 0)`) it refines each cell into `N` half cells, then
recentres on `S`. The constant becomes `N C₀`, and `r₀` shrinks to `min r₀ (min r₁ (ε / 2))` so
that every base time is above the margin. With C's bridge this gives
`noncollapsedRFLimitRoomPoleCover_iff_poleSublevelCover`: over the basic covering, the room-pole
child is equivalent to `NoncollapsedRFLimitPoleSublevelCoverStatement`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Topology ENNReal NNReal

universe u
namespace RicciFlow.Bamler.Structure

/-! ## Elementary recentring -/

/-- **Recentring a parabolic cover on a subset.** In any metric flow, if `S` is covered by the
cells `P*(p; ρ) = P*(p; ρ, ρ², ρ²)` of a finite set `c`, and `2ρ ≤ r`, and every point of `S`
has the base time `t - r²` in `I`, then `S` is covered by cells `P*(q; r)` of at most `|c|`
centres `q ∈ S`. (The elementary step in the proofs of Bamler I, Theorem 9.11, and Bamler III,
`Lem_pass_covering_limit`; cf. Bamler I, Proposition 9.4.) -/
def ParabolicCoverRecentreStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (S : Set F.SpaceTime) (ρ r : ℝ≥0), 2 * ρ ≤ r →
    (∀ q ∈ S, (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I) →
    ∀ c : Finset F.SpaceTime,
      (∀ z ∈ S, ∃ p ∈ c, ∃ hb : (p.time : ℝ) - (ρ ^ 2 : ℝ≥0) ∈ I,
        z ∈ F.parabolicNeighborhood p ρ (ρ ^ 2) (ρ ^ 2) hb) →
      ∃ c' : Finset F.SpaceTime, (c' : Set F.SpaceTime) ⊆ S ∧ c'.card ≤ c.card ∧
        ∀ z ∈ S, ∃ q ∈ c', ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I,
          z ∈ F.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

/-- **Recentring is proved.** Each centre `p` whose cell meets `S` is replaced by a chosen point
of `S` in that cell. -/
theorem parabolicCoverRecentre : ParabolicCoverRecentreStatement.{u} := by
  intro I F S ρ r hρ hS c hc
  classical
  let good : F.SpaceTime → Prop := fun p => ∃ q ∈ S,
    ∃ hb : (p.time : ℝ) - (ρ ^ 2 : ℝ≥0) ∈ I, q ∈ F.parabolicNeighborhood p ρ (ρ ^ 2) (ρ ^ 2) hb
  let f : F.SpaceTime → F.SpaceTime := fun p => if hp : good p then Classical.choose hp else p
  have hf : ∀ p (hp : good p), f p ∈ S ∧ ∃ hb : (p.time : ℝ) - (ρ ^ 2 : ℝ≥0) ∈ I,
      f p ∈ F.parabolicNeighborhood p ρ (ρ ^ 2) (ρ ^ 2) hb := by
    intro p hp
    simp only [f, hp, ↓reduceDIte]
    exact Classical.choose_spec hp
  refine ⟨(c.filter good).image f, ?_, Finset.card_image_le.trans (Finset.card_filter_le _ _),
    ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
    exact (hf p (Finset.mem_filter.1 hp).2).1
  · intro z hz
    obtain ⟨p, hp, hb, hzp⟩ := hc z hz
    have hgood : good p := ⟨z, hz, hb, hzp⟩
    obtain ⟨hfS, hb', hfp⟩ := hf p hgood
    refine ⟨f p, Finset.mem_image_of_mem f (Finset.mem_filter.2 ⟨hp, hgood⟩), hS _ hfS, ?_⟩
    have hT : ρ ^ 2 + ρ ^ 2 ≤ r ^ 2 := by
      have h : 2 * (ρ : ℝ) ≤ r := by exact_mod_cast hρ
      rw [← NNReal.coe_le_coe]
      push_cast
      nlinarith [ρ.coe_nonneg]
    exact F.parabolicNeighborhood_subset_reverse_of_le (f p) p ρ (ρ ^ 2) (ρ ^ 2) r (r ^ 2)
      (r ^ 2) hρ hT hT hb' (hS _ hfS) hfp hzp

/-! ## The basic covering in the limit (child) -/

/-- **Child: the basic covering of Bamler I in the noncollapsed limit.** For each limit `L` there
are `N ∈ ℕ` and `r₁ > 0` such that for `r ∈ (0, r₁]` and every `q` with `t(q) - 2r² ∈ I`, the
cell `P*(q; r)` is covered by at most `N` cells `P*(p; r/2)`.

*Source.* Bamler I, arXiv:2008.07093, Theorem 9.11 (`Thm_covering`, `HK08-arxiv-3.tex`,
l.1951–1957) with `A = 1`, `T^± = 1`, `λ₀ = 1`, `λ = 1/2`, `X = P*(q; r)`. Its hypothesis
`[t₀ - 2r², t₀] ⊆ I` is the margin. Its bound `N ≤ C(1, 1, 1, 1) 2^{n+2}` is uniform and does not
depend on the entropy. Bamler III cites it in exactly this role (l.4901, l.4925, l.4945).

*Why true in the limit.* This is the argument of `Lem_pass_covering_limit` (Bamler III,
l.4869–4896). Take a family of points of `P*(q; r)` whose cells `P*(·; r/4)` are pairwise
disjoint. Move each point back, by less than `(r/16)²`, to an `H_n`-centre at a time where the
row points converge. Such times are dense, since `J` is the exceptional time set of
`𝔽`-convergence. The moved point lies in the original point's `P*(·; r/8)`. Approximate it
within `𝔉` by row points `(x_i, t_i)`. Theorem 9.11 in the rows covers `P*(q_i; 2r)` by a
bounded number of cells of radius `r/16`. Two moved points in the same row cell for infinitely
many `i` would, in the limit, be `r/8`-close. Then the two original points' `r/4`-cells would
meet, which is a contradiction. So the family is bounded. A maximal family gives the cover by
cells `P*(·; r/2)`, by the triangle inequality and `W₁`-monotonicity, since two overlapping
`r/4`-cells nest in an `r/2`-cell. -/
def NoncollapsedRFLimitBasicCoveringStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∃ (N : ℕ) (r₁ : ℝ), 0 < r₁ ∧
      ∀ (q : L.flow.SpaceTime) (r : ℝ≥0), 0 < r → (r : ℝ) ≤ r₁ →
        (q.time : ℝ) - 2 * (r : ℝ) ^ 2 ∈ L.limit.times →
        ∀ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ L.limit.times,
          ∃ c : Finset L.flow.SpaceTime, c.card ≤ N ∧
            ∀ z ∈ L.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb,
              ∃ p ∈ c, ∃ hp : (p.time : ℝ) - ((r / 2) ^ 2 : ℝ≥0) ∈ L.limit.times,
                z ∈ L.flow.parabolicNeighborhood p (r / 2) ((r / 2) ^ 2) ((r / 2) ^ 2) hp

/-! ## The plain room-pole cover and the glue -/

/-- **The plain room-pole cover.** This is `NoncollapsedRFLimitRoomPoleCoverStatement` without
the hereditary clause. Only the sublevel `{t + σ ≤ t(x₁), r̃ ≤ r} ∩ P*(x₁; A, T⁻, 0)` itself is
covered, by cells `P*(q; r)` of at most `C₀ r^{-n-2+Δ-ε}` centres in `P*(x₁; A, T⁻, 0)`. This
is the form that Proposition 15.26 (`Prop_cover_sublevel_tdrrm`, l.4931–4935) gives at the pole
`x₁`, for rows truncated at `t(x₁)`. It also follows from
`NoncollapsedRFLimitPoleSublevelCoverStatement`
(`noncollapsedRFLimitRoomPolePlainCover_of_poleSublevelCover`). -/
def NoncollapsedRFLimitRoomPolePlainCoverStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (Δ : ℕ), CanonicalSplittingRegularity.{0} n Δ → 3 ≤ Δ → Δ ≤ n + 2 →
    ∀ (κ : ℕ → ℕ), StrictMono κ → ∀ rad : L.flow.SpaceTime → ℝ≥0∞,
      IsSubseqCurvatureRadius L κ rad →
      ∀ (x₁ : L.flow.SpaceTime) (σ : ℝ), 0 < σ →
      ∀ (A Tm : ℝ≥0) (hbase : (x₁.time : ℝ) - Tm ∈ L.limit.times) (ε : ℝ), 0 < ε →
        (x₁.time : ℝ) - Tm - ε ^ 2 ∈ L.limit.times → ∃ r₀ C₀ : ℝ, 0 < r₀ ∧ 0 ≤ C₀ ∧
        ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
          ∃ c : Finset L.flow.SpaceTime,
            (c : Set L.flow.SpaceTime) ⊆ L.flow.parabolicNeighborhood x₁ A Tm 0 hbase ∧
            (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - ε) ∧
            ∀ z ∈ {z : L.flow.SpaceTime | (z.time : ℝ) + σ ≤ x₁.time ∧ rad z ≤ (r : ℝ≥0∞)} ∩
                L.flow.parabolicNeighborhood x₁ A Tm 0 hbase,
              ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ L.limit.times,
                z ∈ L.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

/-- **Gap (3) closed over the basic covering.** The plain cover at radius `r` is refined by the
basic covering into at most `N` half cells per cell. These are recentred on `S` at radius `r`
(`parabolicCoverRecentre`). -/
theorem noncollapsedRFLimitRoomPoleCover_of_plain
    (hB : NoncollapsedRFLimitBasicCoveringStatement)
    (hP : NoncollapsedRFLimitRoomPolePlainCoverStatement) :
    NoncollapsedRFLimitRoomPoleCoverStatement := by
  intro n _ Y₀ τ₀ Tinf L Δ hΔ h3 hn κ hκ rad hrad x₁ σ hσ A Tm hbase ε hε hmargin
  classical
  obtain ⟨N, r₁, hr₁, hcovB⟩ := hB L
  obtain ⟨r₀, C₀, hr₀, hC₀, hc⟩ :=
    hP L Δ hΔ h3 hn κ hκ rad hrad x₁ σ hσ A Tm hbase ε hε hmargin
  set e : ℝ := -(n : ℝ) - 2 + (Δ : ℝ) - ε with he
  refine ⟨min r₀ (min r₁ (ε / 2)), N * C₀, lt_min hr₀ (lt_min hr₁ (by positivity)),
    by positivity, fun r hr S hS => ?_⟩
  have hr0 : (0 : ℝ) < r := hr.1
  have hrr₀ : (r : ℝ) ≤ r₀ := hr.2.trans (min_le_left _ _)
  have hrr₁ : (r : ℝ) ≤ r₁ := hr.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrε : (r : ℝ) ≤ ε / 2 := hr.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr2ε : 2 * (r : ℝ) ^ 2 ≤ ε ^ 2 := by nlinarith
  have htime : ∀ w ∈ L.flow.parabolicNeighborhood x₁ A Tm 0 hbase, ∀ s : ℝ, 0 ≤ s →
      s ≤ 2 * (r : ℝ) ^ 2 → (w.time : ℝ) - s ∈ L.limit.times := by
    rintro w ⟨hl, -, -⟩ s hs0 hs
    change (x₁.time : ℝ) - Tm ≤ w.time at hl
    exact L.ordConnected.out hmargin w.time.2 ⟨by linarith, by linarith⟩
  have hsq : ((r ^ 2 : ℝ≥0) : ℝ) ≤ 2 * (r : ℝ) ^ 2 := by
    push_cast
    nlinarith
  obtain ⟨c₀, hc₀P, hcard, hcov⟩ := hc r ⟨hr0, hrr₀⟩
  have hcell : ∀ q ∈ c₀, ∃ d : Finset L.flow.SpaceTime, d.card ≤ N ∧
      ∀ z : L.flow.SpaceTime, (∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ L.limit.times,
        z ∈ L.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb) →
        ∃ p ∈ d, ∃ hp : (p.time : ℝ) - ((r / 2) ^ 2 : ℝ≥0) ∈ L.limit.times,
          z ∈ L.flow.parabolicNeighborhood p (r / 2) ((r / 2) ^ 2) ((r / 2) ^ 2) hp := by
    intro q hq
    have hqP := hc₀P (Finset.mem_coe.2 hq)
    obtain ⟨d, hd, hdz⟩ := hcovB q r (by exact_mod_cast hr0) hrr₁
      (htime q hqP _ (by positivity) le_rfl) (htime q hqP _ (by positivity) hsq)
    exact ⟨d, hd, fun z ⟨_, hz⟩ => hdz z hz⟩
  choose! d hd hdcov using hcell
  have hhalf : 2 * (r / 2) ≤ r := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  obtain ⟨c, hcS, hcc, hcovS⟩ := parabolicCoverRecentre L.flow S (r / 2) r hhalf
    (fun q hq => htime q (hS hq).2 _ (by positivity) hsq) (c₀.biUnion d) (by
      intro z hz
      obtain ⟨q, hq, hb, hzq⟩ := hcov z (hS hz)
      obtain ⟨p, hp, hpb, hzp⟩ := hdcov q hq z ⟨hb, hzq⟩
      exact ⟨p, Finset.mem_biUnion.2 ⟨q, hq, hp⟩, hpb, hzp⟩)
  refine ⟨c, hcS, ?_, hcovS⟩
  have h1 : c.card ≤ c₀.card * N :=
    hcc.trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_card_nsmul c₀ (fun q => (d q).card) N hd).trans_eq (smul_eq_mul _ _)))
  have h1' : (c.card : ℝ) ≤ (c₀.card : ℝ) * N := by exact_mod_cast h1
  calc (c.card : ℝ) ≤ (c₀.card : ℝ) * N := h1'
    _ ≤ C₀ * (r : ℝ) ^ e * N := by gcongr
    _ = N * C₀ * (r : ℝ) ^ e := by ring

/-- **The plain room-pole cover from the interior-pole sublevel cover.** The room sublevel
`{t + σ ≤ t(x₁)}` lies in `{t < t(x₁)}`, and the centres lie in `P*(x₁; A, T⁻, 0)`. -/
theorem noncollapsedRFLimitRoomPolePlainCover_of_poleSublevelCover
    (h : NoncollapsedRFLimitPoleSublevelCoverStatement) :
    NoncollapsedRFLimitRoomPolePlainCoverStatement := by
  intro n _ Y₀ τ₀ Tinf L Δ hΔ h3 hn κ hκ rad hrad x₁ σ hσ A Tm hbase ε hε hmargin
  obtain ⟨r₀, C₀, hr₀, hC₀, hc⟩ :=
    h L Δ hΔ h3 hn κ hκ rad hrad x₁ A Tm hbase ε hε hmargin
  refine ⟨r₀, C₀, hr₀, hC₀, fun r hr => ?_⟩
  obtain ⟨c, hcs, hcard, hcov⟩ := hc r hr
  refine ⟨c, fun q hq => (hcs hq).2, hcard, ?_⟩
  rintro z ⟨⟨hzt, hzr⟩, hzP⟩
  exact hcov z ⟨⟨by linarith, hzr⟩, hzP⟩

/-- **Over the basic covering, the room-pole child is equivalent to the interior-pole sublevel
cover.** The forward direction is Lane C's `noncollapsedRFLimitPoleSublevelCover_of_roomPole`.
The reverse direction goes through the plain cover and the recentring. -/
theorem noncollapsedRFLimitRoomPoleCover_iff_poleSublevelCover
    (hB : NoncollapsedRFLimitBasicCoveringStatement) :
    NoncollapsedRFLimitRoomPoleCoverStatement ↔
      NoncollapsedRFLimitPoleSublevelCoverStatement :=
  ⟨noncollapsedRFLimitPoleSublevelCover_of_roomPole, fun h =>
    noncollapsedRFLimitRoomPoleCover_of_plain hB
      (noncollapsedRFLimitRoomPolePlainCover_of_poleSublevelCover h)⟩

end RicciFlow.Bamler.Structure
