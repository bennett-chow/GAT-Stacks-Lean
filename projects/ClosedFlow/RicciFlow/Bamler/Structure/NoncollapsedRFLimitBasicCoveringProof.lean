/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BasicCoveringRecentre
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodCenters

/-! # The basic covering in the noncollapsed limit, over the row covering and its passage

`NoncollapsedRFLimitBasicCoveringStatement` (`BasicCoveringRecentre.lean`) asks: in a
noncollapsed `𝔽`-limit `L`, every cell `P*(q; r)` with `t(q) - 2r² ∈ I` and `r ≤ r₁` is covered by
at most `N` cells `P*(p; r/2)`. Its sources are Bamler I, arXiv:2008.07093, `HK08-arxiv-3.tex`,
Theorem 9.11 (`Thm_covering`, l.1951–1957), and the passage to the limit of Bamler III,
arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_pass_covering_limit` (l.4869–4896).

The proof splits into three pieces.

1. **Row covering (child).** `RowBasicCoveringStatement` is Bamler I, Theorem 9.11, on the rows of
   a `SmoothSeq`, with a constant `C(n, A, T^-, T^+, λ₀)` independent of the row.
2. **Passage to the limit (child).** `NoncollapsedRFLimitPassCoveringStatement`: the row covering
   implies `NoncollapsedRFLimitDisjointPackingStatement`, a bound `K` on the number of points of
   `P*(q; r)` whose cells `P*(·; r/4)` are pairwise disjoint. This is the disjoint-family count of
   the proof of `Lem_pass_covering_limit`.
3. **Maximality (proved).** `noncollapsedRFLimitBasicCovering_of_packing`: a maximal disjoint
   family has at most `K` points, and by maximality every point of `P*(q; r)` lies in the
   `P*(·; r/2)` cell of one of them (`mem_parabolicNeighborhood_of_overlap_of_le`, i.e. Bamler I,
   Proposition 9.4(e)). This is the closing step of `Lem_pass_covering_limit`.

`noncollapsedRFLimitBasicCovering_of_rowCovering` composes the three.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-! ## The children -/

/-- **Child: Bamler I, Theorem 9.11, on the rows.** For `A, T^±, λ₀` there is `C` such that on
every row `(M_i, (g_{i,t})_{t ∈ (-T_i, 0)})` of every `SmoothSeq n`, if
`[t₀ - (T^- + λ₀²) r², t₀] ⊆ I_i`, then every `X ⊆ P*(x₀, t₀; A r, -T^- r², T^+ r²)` is covered,
for each `λ ∈ (0, λ₀]`, by cells `P*(y_j, s_j; λ r)` of at most `C λ^{-n-2}` centres in `X`.

*Source.* Bamler I, arXiv:2008.07093, `HK08-arxiv-3.tex`, Theorem 9.11 (`Thm_covering`,
l.1951–1957), whose constant `C(A, T^-, T^+, λ₀)` (and the dimension) does not depend on the
flow or the pointed Nash entropy. *Why true.* The rows are Ricci flows on closed `n`-manifolds,
the setting of Bamler I, Section 9; the time interval `(-T_i, 0)` is an interval, so the margin
hypothesis is its left endpoint condition. Our `P*` is Bamler's: `W₁` at the base time between
the conjugate heat kernels of the row metric flow. -/
def RowBasicCoveringStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (A Tm Tp lam₀ : ℝ≥0), 0 < lam₀ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (S : SmoothSeq n) (i : ℕ) (x : (S.rowFlow i).SpaceTime) (r : ℝ≥0), 0 < r →
      (x.time : ℝ) - ((Tm + lam₀ ^ 2) * r ^ 2 : ℝ≥0) ∈ limitTimes (S.T i) →
      ∀ hb : (x.time : ℝ) - (Tm * r ^ 2 : ℝ≥0) ∈ limitTimes (S.T i),
      ∀ X ⊆ (S.rowFlow i).parabolicNeighborhood x (A * r) (Tm * r ^ 2) (Tp * r ^ 2) hb,
      ∀ lam : ℝ≥0, 0 < lam → lam ≤ lam₀ →
        ∃ c : Finset (S.rowFlow i).SpaceTime, (c : Set (S.rowFlow i).SpaceTime) ⊆ X ∧
          (c.card : ℝ) ≤ C * (lam : ℝ) ^ (-(n : ℝ) - 2) ∧
          ∀ z ∈ X, ∃ y ∈ c,
            ∃ hy : (y.time : ℝ) - ((lam * r) ^ 2 : ℝ≥0) ∈ limitTimes (S.T i),
              z ∈ (S.rowFlow i).parabolicNeighborhood y (lam * r) ((lam * r) ^ 2)
                ((lam * r) ^ 2) hy

/-- **The disjoint-family count in the limit.** For each limit `L` there are `K ∈ ℕ` and
`r₁ > 0` such that for `r ∈ (0, r₁]` and `t(q) - 2r² ∈ I`, every finite family of points of
`P*(q; r)` whose cells `P*(·; r/4)` are pairwise disjoint has at most `K` points.

*Source.* The counting step of `Lem_pass_covering_limit` (Bamler III, l.4880–4893), there with
disjoint `P*(·; r/2)` cells against row covers by `r/8`-cells; here at half that scale.
*Why true.* See `NoncollapsedRFLimitPassCoveringStatement`: given `K + 1` such points, move each
back by less than `(r/16)²` to an `H_n`-centre at a time off `J` where row points converge to it
(future continuity and `H_n`-concentration put the moved point in the `P*(·; r/8)` cell of the
original point). Cover a slightly enlarged `P*(q_i; r)` in the rows by `K` cells `P*(·; r/16)`
(Theorem 9.11 with `λ = 1/16`, `K` uniform). Two moved points in the same row cell for infinitely
many `i` are, in the limit, `r/8`-close, so the original `r/4`-cells meet: a contradiction. -/
def NoncollapsedRFLimitDisjointPackingStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∃ (K : ℕ) (r₁ : ℝ), 0 < r₁ ∧
      ∀ (q : L.flow.SpaceTime) (r : ℝ≥0), 0 < r → (r : ℝ) ≤ r₁ →
        (q.time : ℝ) - 2 * (r : ℝ) ^ 2 ∈ L.limit.times →
        ∀ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ L.limit.times,
        ∀ c : Finset L.flow.SpaceTime,
          (c : Set L.flow.SpaceTime) ⊆ L.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb →
          (∀ p₁ ∈ c, ∀ p₂ ∈ c, p₁ ≠ p₂ →
            ∀ (h₁ : (p₁.time : ℝ) - ((r / 4) ^ 2 : ℝ≥0) ∈ L.limit.times)
              (h₂ : (p₂.time : ℝ) - ((r / 4) ^ 2 : ℝ≥0) ∈ L.limit.times),
              Disjoint (L.flow.parabolicNeighborhood p₁ (r / 4) ((r / 4) ^ 2) ((r / 4) ^ 2) h₁)
                (L.flow.parabolicNeighborhood p₂ (r / 4) ((r / 4) ^ 2) ((r / 4) ^ 2) h₂)) →
          c.card ≤ K

/-- **Child: passing the row covering to the limit.** The row covering of Bamler I, Theorem
9.11, implies the disjoint-family count in every noncollapsed limit.

*Source.* Bamler III, `Lem_pass_covering_limit` (l.4869–4896), the step cited at l.4901 and
l.4945 when the basic covering is used in the limit. *Why true.* Fix `L`, `q`, `r` and a family
`z_1, …, z_m ∈ P*(q; r)` with pairwise disjoint `P*(·; r/4)` cells. Since `J` has null complement
on compacts and the limit is future continuous and `H_n`-concentrated, each `z_j` has an
`H_n`-centre `z'_j` at an earlier good time, within `(r/16)²`, with `z'_j ∈ P*(z_j; r/8)`, and
row points `z'_{j,i} → z'_j` within `𝔉`. For large `i` these lie in a row cell
`P*(q_i; A' r, -T' r², T' r²)` with `A', T'` fixed and margin from `t(q) - 2r² ∈ I` and
`T_i → T_∞`. The row covering with `λ = 1/16` covers it by `K` cells, `K` depending only on `n`.
If `m > K`, two indices share a row cell for infinitely many `i`; then `z'_j, z'_k` are
`r/8`-close in the limit, so the `r/4`-cells of `z_j, z_k` meet. Hence `m ≤ K`. -/
def NoncollapsedRFLimitPassCoveringStatement : Prop :=
  RowBasicCoveringStatement → NoncollapsedRFLimitDisjointPackingStatement

/-! ## Maximality -/

/-- **The basic covering from the disjoint-family count.** Take a family of points of
`P*(q; r)` with pairwise disjoint `P*(·; r/4)` cells and of maximal size (at most `K`). Every
point `z` of `P*(q; r)` is either in the family or has its `r/4`-cell meeting that of some member
`p`; then `z ∈ P*(p; r/2)` (Bamler I, Proposition 9.4;
`mem_parabolicNeighborhood_of_overlap_of_le`). -/
theorem noncollapsedRFLimitBasicCovering_of_packing
    (hP : NoncollapsedRFLimitDisjointPackingStatement) :
    NoncollapsedRFLimitBasicCoveringStatement := by
  intro n _ Y₀ τ₀ Tinf L
  obtain ⟨K, r₁, hr₁, hK⟩ := hP L
  refine ⟨K, r₁, hr₁, fun q r hr hrr₁ hmargin hb => ?_⟩
  classical
  set X := L.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb with hX
  have hbase : ∀ z ∈ X, ∀ s : ℝ, 0 ≤ s → s ≤ (r : ℝ) ^ 2 →
      (z.time : ℝ) - s ∈ L.limit.times := by
    rintro z ⟨hl, -, -⟩ s hs0 hs
    change (q.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ≤ z.time at hl
    push_cast at hl
    exact L.ordConnected.out hmargin z.time.2 ⟨by nlinarith, by linarith⟩
  have hq4 : (((r / 4) ^ 2 : ℝ≥0) : ℝ) ≤ (r : ℝ) ^ 2 := by
    push_cast
    nlinarith [r.coe_nonneg]
  have hq2 : (((r / 2) ^ 2 : ℝ≥0) : ℝ) ≤ (r : ℝ) ^ 2 := by
    push_cast
    nlinarith [r.coe_nonneg]
  let good : Finset L.flow.SpaceTime → Prop := fun c =>
    (c : Set L.flow.SpaceTime) ⊆ X ∧ ∀ p₁ ∈ c, ∀ p₂ ∈ c, p₁ ≠ p₂ →
      ∀ (h₁ : (p₁.time : ℝ) - ((r / 4) ^ 2 : ℝ≥0) ∈ L.limit.times)
        (h₂ : (p₂.time : ℝ) - ((r / 4) ^ 2 : ℝ≥0) ∈ L.limit.times),
        Disjoint (L.flow.parabolicNeighborhood p₁ (r / 4) ((r / 4) ^ 2) ((r / 4) ^ 2) h₁)
          (L.flow.parabolicNeighborhood p₂ (r / 4) ((r / 4) ^ 2) ((r / 4) ^ 2) h₂)
  have hbdd : ∀ c, good c → c.card ≤ K := fun c hc => hK q r hr hrr₁ hmargin hb c hc.1 hc.2
  let s : Set ℕ := {k | ∃ c, good c ∧ c.card = k}
  have hsb : BddAbove s := ⟨K, by rintro k ⟨c, hc, rfl⟩; exact hbdd c hc⟩
  have hsn : s.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨c, hc, hcard⟩ := Nat.sSup_mem hsn hsb
  refine ⟨c, hbdd c hc, fun z hz => ?_⟩
  have hpos4 : 0 < r / 4 := by positivity
  by_cases hzc : z ∈ c
  · exact ⟨z, hzc, hbase z hz _ (by positivity) hq2,
      mem_parabolicNeighborhood_self _ _ _ _ _ (by positivity) _⟩
  by_cases hov : ∃ p ∈ c, ∃ (h₁ : (z.time : ℝ) - ((r / 4) ^ 2 : ℝ≥0) ∈ L.limit.times)
      (h₂ : (p.time : ℝ) - ((r / 4) ^ 2 : ℝ≥0) ∈ L.limit.times),
      (L.flow.parabolicNeighborhood z (r / 4) ((r / 4) ^ 2) ((r / 4) ^ 2) h₁ ∩
        L.flow.parabolicNeighborhood p (r / 4) ((r / 4) ^ 2) ((r / 4) ^ 2) h₂).Nonempty
  · obtain ⟨p, hp, h₁, h₂, hne⟩ := hov
    have hpX : p ∈ X := hc.1 (Finset.mem_coe.2 hp)
    have hbp := hbase p hpX _ (by positivity) hq2
    refine ⟨p, hp, hbp, ?_⟩
    refine mem_parabolicNeighborhood_of_overlap_of_le L.flow z p (r / 4) (r / 4) ((r / 4) ^ 2)
      ((r / 4) ^ 2) ((r / 4) ^ 2) ((r / 4) ^ 2) (r / 2) ((r / 2) ^ 2) ((r / 2) ^ 2)
      ?_ ?_ ?_ h₁ h₂ hbp hne
    · rw [← NNReal.coe_le_coe]
      push_cast
      linarith
    · rw [← NNReal.coe_le_coe]
      push_cast
      nlinarith [r.coe_nonneg]
    · rw [← NNReal.coe_le_coe]
      push_cast
      nlinarith [r.coe_nonneg]
  · exfalso
    have hdisj : ∀ p ∈ c,
        ∀ (h₁ : (z.time : ℝ) - ((r / 4) ^ 2 : ℝ≥0) ∈ L.limit.times)
          (h₂ : (p.time : ℝ) - ((r / 4) ^ 2 : ℝ≥0) ∈ L.limit.times),
          Disjoint (L.flow.parabolicNeighborhood z (r / 4) ((r / 4) ^ 2) ((r / 4) ^ 2) h₁)
            (L.flow.parabolicNeighborhood p (r / 4) ((r / 4) ^ 2) ((r / 4) ^ 2) h₂) :=
      fun p hp h₁ h₂ => Set.disjoint_iff_inter_eq_empty.2
        (Set.not_nonempty_iff_eq_empty.1 fun h => hov ⟨p, hp, h₁, h₂, h⟩)
    have hgood : good (insert z c) := by
      refine ⟨?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hw) with rfl | hw
        · exact hz
        · exact hc.1 (Finset.mem_coe.2 hw)
      · intro p₁ hp₁ p₂ hp₂ hne h₁ h₂
        rcases Finset.mem_insert.1 hp₁ with e₁ | c₁ <;>
          rcases Finset.mem_insert.1 hp₂ with e₂ | c₂
        · exact absurd (e₁.trans e₂.symm) hne
        · subst e₁
          exact hdisj p₂ c₂ h₁ h₂
        · subst e₂
          exact (hdisj p₁ c₁ h₂ h₁).symm
        · exact hc.2 p₁ c₁ p₂ c₂ hne h₁ h₂
    have hmem : (insert z c).card ∈ s := ⟨_, hgood, rfl⟩
    have hle := le_csSup hsb hmem
    rw [Finset.card_insert_of_notMem hzc, ← hcard] at hle
    omega

/-! ## Composition -/

/-- **The basic covering in the limit, over the two children.** The row covering (Bamler I,
Theorem 9.11) passed to the limit (Bamler III, `Lem_pass_covering_limit`) gives the
disjoint-family count, and maximality gives the cover. -/
theorem noncollapsedRFLimitBasicCovering_of_rowCovering
    (hRow : RowBasicCoveringStatement) (hPass : NoncollapsedRFLimitPassCoveringStatement) :
    NoncollapsedRFLimitBasicCoveringStatement :=
  noncollapsedRFLimitBasicCovering_of_packing (hPass hRow)

end RicciFlow.Bamler.Structure
