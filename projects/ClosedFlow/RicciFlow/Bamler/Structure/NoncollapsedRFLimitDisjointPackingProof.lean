/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowBasicCoveringProof
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSetting
import RicciFlow.Bamler.Structure.ParabolicNeighborhoodLimitCover
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodSupport
import RicciFlow.Bamler.MetricFlow.PointApproximationFullTimes
import RicciFlow.Bamler.Structure.ParabolicNeighborhoodConvergence
import RicciFlow.Topology.IntervalAdmission

/-! # The disjoint-family count in the noncollapsed limit, and the basic covering

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_pass_covering_limit` (l.4869–4896),
over Bamler I, arXiv:2008.07093, `HK08-arxiv-3.tex`, Theorem 9.11 (`Thm_covering`, l.1951–1957).

* `NoncollapsedRFLimit.exists_pairRow_cover` — the row covering on the support-pair rows
  `L.pairs (some k)` of the setting (the row conjugate heat flows have full support).
* `noncollapsedRFLimitPassCovering` — `NoncollapsedRFLimitPassCoveringStatement`. Fix `q`, `r`
  and a finite family `c ⊆ P*(q; r)` with pairwise disjoint `P*(·; r/4)` cells. Approximate `q`
  and every point of `c` by row points converging within `𝔉`
  (`exists_pointConvergesWithin_of_full_times`); eventually the approximants of `c` lie in the row
  cells `P*(q_k; 2r, -(3/2)r², 2r²)` (`eventually_mem_parabolicNeighborhood_of_pointConverges`),
  which the row covering with `λ = 1/64` covers by `K = ⌈C 64^{n+2}⌉` cells `P*(·; r/64)`. The
  pass-to-the-limit theorem `exists_finset_parabolicNeighborhood_cover_of_convergent_source_covers`
  then covers `c` by at most `K` cells `P*(p; r/8)` with `p ∈ c`; disjointness of the
  `r/4`-cells forces every point of `c` to be a centre, so `|c| ≤ K`.
* `noncollapsedRFLimitDisjointPacking`, `noncollapsedRFLimitBasicCovering` — the headlines.

The `H_n`-centre detour of the printed proof is not needed: the existence theorem for converging
row points applies at every limit point, with the empty time-wise set.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}

/-- **The row covering on the support-pair rows** `L.pairs (some k)` of the setting. -/
theorem exists_pairRow_cover (hRow : RowBasicCoveringStatement)
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (A Tm Tp lam₀ : ℝ≥0) (hlam₀ : 0 < lam₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (k : ℕ) (x : (L.pairs (some k)).flow.SpaceTime) (r : ℝ≥0), 0 < r →
        (x.time : ℝ) - ((Tm + lam₀ ^ 2) * r ^ 2 : ℝ≥0) ∈ limitTimes (L.toSmoothSeq.T k) →
        ∀ hb : (x.time : ℝ) - (Tm * r ^ 2 : ℝ≥0) ∈ (L.pairs (some k)).times,
        ∀ X ⊆ (L.pairs (some k)).flow.parabolicNeighborhood x (A * r) (Tm * r ^ 2)
          (Tp * r ^ 2) hb,
        ∀ lam : ℝ≥0, 0 < lam → lam ≤ lam₀ →
          ∃ c : Finset (L.pairs (some k)).flow.SpaceTime,
            (c.card : ℝ) ≤ C * (lam : ℝ) ^ (-(n : ℝ) - 2) ∧
            ∀ z ∈ X, ∃ y ∈ c,
              ∃ hy : (y.time : ℝ) - ((lam * r) ^ 2 : ℝ≥0) ∈ (L.pairs (some k)).times,
                z ∈ (L.pairs (some k)).flow.parabolicNeighborhood y (lam * r) ((lam * r) ^ 2)
                  ((lam * r) ^ 2) hy := by
  obtain ⟨C, hC, h⟩ := hRow n A Tm Tp lam₀ hlam₀
  refine ⟨C, hC, ?_⟩
  intro k x r hr hm hb X hX lam hlam hlamle
  classical
  let μ := L.toSmoothSeq.μ k
  let F := L.toSmoothSeq.rowFlow k
  let ι : (L.pairs (some k)).flow.SpaceTime → F.SpaceTime := fun w => ⟨w.time, w.point.val⟩
  let lift : F.SpaceTime → (L.pairs (some k)).flow.SpaceTime := fun y =>
    ⟨y.time,
      (ofConjugateHeatFlowSupportSliceIsometry μ y.time (L.row_support_eq_univ k y.time)).symm
        y.point⟩
  have hX' : ι '' X ⊆ F.parabolicNeighborhood (ι x) (A * r) (Tm * r ^ 2) (Tp * r ^ 2) hb := by
    rintro _ ⟨w, hw, rfl⟩
    exact (mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff μ x w _ _ _ hb).1 (hX hw)
  obtain ⟨c, -, hcard, hcov⟩ := h L.toSmoothSeq k (ι x) r hr hm hb (ι '' X) hX' lam hlam hlamle
  refine ⟨c.image lift, (Nat.cast_le.2 Finset.card_image_le).trans hcard, ?_⟩
  intro z hz
  obtain ⟨y, hyc, hy, hzy⟩ := hcov (ι z) ⟨z, hz, rfl⟩
  refine ⟨lift y, Finset.mem_image_of_mem lift hyc, hy, ?_⟩
  exact (mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff μ (lift y) z _ _ _ hy).2 hzy

end NoncollapsedRFLimit

/-- **Passing the row covering to the limit** (`NoncollapsedRFLimitPassCoveringStatement`). -/
theorem noncollapsedRFLimitPassCovering : NoncollapsedRFLimitPassCoveringStatement := by
  intro hRow n _ Y₀ τ₀ Tinf L
  obtain ⟨C, -, hcov⟩ := L.exists_pairRow_cover hRow 2 (3 / 2) 2 (1 / 64) (by norm_num)
  refine ⟨⌈C * (((1 / 64 : ℝ≥0)) : ℝ) ^ (-(n : ℝ) - 2)⌉₊, 1, one_pos, ?_⟩
  intro q r hr _ hmargin hb c hcS hdisj
  classical
  set K : ℕ := ⌈C * (((1 / 64 : ℝ≥0)) : ℝ) ^ (-(n : ℝ) - 2)⌉₊ with hK
  have hrr : (0 : ℝ) < r := hr
  have hS := L.toSetting (empty_subset L.J)
  have happ : ∀ z : L.flow.SpaceTime, ∃ x : ∀ o, (L.pairs o).flow.SpaceTime, x none = z ∧
      L.C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅ := by
    intro z
    obtain ⟨x, hx0, hxc, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
      (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
      (fun k => (L.pairs_nontrivial (some k)).nonempty) hS.hConcentrated z
    exact ⟨x, hx0, hxc⟩
  obtain ⟨Q, hQ0, hQc⟩ := happ q
  subst hQ0
  -- points of `c` have every base time down to `r²` below them
  have hbase : ∀ z ∈ (c : Set L.flow.SpaceTime), ∀ s : ℝ, 0 ≤ s → s ≤ (r : ℝ) ^ 2 →
      (z.time : ℝ) - s ∈ L.limit.times := by
    intro z hz s hs0 hs
    obtain ⟨hl, -, -⟩ := hcS hz
    change ((Q none).time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ≤ z.time at hl
    push_cast at hl
    exact L.ordConnected.out hmargin z.time.2 ⟨by nlinarith, by linarith⟩
  -- the admission of compact windows and the eventual base times of the row centres
  have hadmit : ∀ a b : ℝ, Icc a b ⊆ limitTimes Tinf →
      ∀ᶠ k in atTop, Icc a b ⊆ limitTimes (L.toSmoothSeq.T k) :=
    fun a b hab => (L.converges a b hab).2.1.mono fun _ h => h.1
  have hQt : Tendsto (fun k => ((Q (some k)).time : ℝ)) atTop (𝓝 ((Q none).time : ℝ)) :=
    ((L.C.pointConvergesWithin_iff _ _ _).mp hQc).1
  have hmarg' : ((Q none).time : ℝ) - 2 * (r : ℝ) ^ 2 ∈ limitTimes Tinf :=
    L.limit.subset hmargin
  have hQlim : ((Q none).time : ℝ) ∈ limitTimes Tinf := L.limit.subset (Q none).time.2
  have hevBase : ∀ᶠ k in atTop, ((Q (some k)).time : ℝ) - ((3 / 2 * r ^ 2 : ℝ≥0) : ℝ) ∈
      limitTimes (L.toSmoothSeq.T k) :=
    eventually_sub_mem_of_compact_interval_admission
      (I := fun o => o.elim (limitTimes Tinf) fun i => limitTimes (L.toSmoothSeq.T i))
      (limitTimes_ordConnected Tinf) hadmit hQt hQlim hmarg' (by push_cast; positivity)
      (by push_cast; nlinarith)
  have hevMargin : ∀ᶠ k in atTop,
      ((Q (some k)).time : ℝ) - (((3 / 2 + (1 / 64) ^ 2) * r ^ 2 : ℝ≥0) : ℝ) ∈
        limitTimes (L.toSmoothSeq.T k) :=
    eventually_sub_mem_of_compact_interval_admission
      (I := fun o => o.elim (limitTimes Tinf) fun i => limitTimes (L.toSmoothSeq.T i))
      (limitTimes_ordConnected Tinf) hadmit hQt hQlim hmarg' (by push_cast; positivity)
      (by push_cast; nlinarith)
  -- the prescribed sets
  let Sfam : ∀ o, Set (L.pairs o).flow.SpaceTime := fun o => match o with
    | none => (c : Set L.flow.SpaceTime)
    | some k => {w | ∃ hb' : ((Q (some k)).time : ℝ) - ((3 / 2 * r ^ 2 : ℝ≥0) : ℝ) ∈
        (L.pairs (some k)).times, w ∈ (L.pairs (some k)).flow.parabolicNeighborhood (Q (some k))
          (2 * r) (3 / 2 * r ^ 2) (2 * r ^ 2) hb'}
  have hbase8 : ∀ z ∈ Sfam none, (z.time : ℝ) - ((r / 8) ^ 2 : ℝ≥0) ∈ (L.pairs none).times :=
    fun z hz => hbase z hz _ (by positivity) (by push_cast; nlinarith)
  have happrox : ∀ z ∈ Sfam none, ∃ x : ∀ o, (L.pairs o).flow.SpaceTime,
      x none = z ∧ L.C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅ ∧
        ∀ᶠ k in atTop, x (some k) ∈ Sfam (some k) := by
    intro z hz
    obtain ⟨x, hx0, hxc⟩ := happ z
    refine ⟨x, hx0, hxc, ?_⟩
    have hb₁ : ((Q none).time : ℝ) - ((3 / 2 * r ^ 2 : ℝ≥0) : ℝ) ∈ (L.pairs none).times :=
      L.ordConnected.out hmargin (Q none).time.2 ⟨by push_cast; nlinarith, by
        push_cast; nlinarith⟩
    have hmem : x none ∈ (L.pairs none).flow.parabolicNeighborhood (Q none) r (r ^ 2) (r ^ 2)
        hb := by
      rw [hx0]
      exact hcS hz
    have hev := eventually_mem_parabolicNeighborhood_of_pointConverges L.converges
      (L.pairs_ordConnected none) Q x hQc hxc (A₀ := r) (A₁ := 2 * r) (m₀ := r ^ 2)
      (m₁ := 3 / 2 * r ^ 2) (p₀ := r ^ 2) (p₁ := 2 * r ^ 2)
      (by rw [← NNReal.coe_lt_coe]; push_cast; linarith)
      (by rw [← NNReal.coe_lt_coe]; push_cast; nlinarith)
      (by rw [← NNReal.coe_lt_coe]; push_cast; nlinarith) hb hb₁
      (hevBase.mono fun k hk => L.pairs_fullyDefined (some k) hk) hmem
    exact hev
  have hcover : ∀ᶠ k in atTop, ∃ ck : Finset (L.pairs (some k)).flow.SpaceTime,
      ck.card ≤ K ∧ ∀ w ∈ Sfam (some k), ∃ p ∈ ck,
        ∃ hb' : (p.time : ℝ) - ((r / 8 / 8) ^ 2 : ℝ≥0) ∈ (L.pairs (some k)).times,
          w ∈ (L.pairs (some k)).flow.parabolicNeighborhood p (r / 8 / 8)
            ((r / 8 / 8) ^ 2) ((r / 8 / 8) ^ 2) hb' := by
    filter_upwards [hevBase, hevMargin] with k hkb hkm
    obtain ⟨ck, hck, hckcov⟩ := hcov k (Q (some k)) r hr hkm hkb (Sfam (some k))
      (fun w hw => hw.2) (1 / 64) (by norm_num) le_rfl
    have h64 : r / 8 / 8 = 1 / 64 * r := by
      rw [← NNReal.coe_inj]
      push_cast
      ring
    rw [h64]
    refine ⟨ck, Nat.cast_le.1 (hck.trans (Nat.le_ceil _)), hckcov⟩
  obtain ⟨c', hc'S, hc'K, hc'cov⟩ :=
    exists_finset_parabolicNeighborhood_cover_of_convergent_source_covers L.converges
      (L.pairs_ordConnected none) (fun k => L.pairs_fullyDefined (some k)) Sfam K
      (r := r / 8) (by positivity) hbase8 happrox hcover
  -- every point of `c` is a centre
  have hsub : c ⊆ c' := by
    intro z hz
    obtain ⟨p, hp, hpb, hzp⟩ := hc'cov z hz
    by_cases hpz : p = z
    · rw [← hpz]
      exact hp
    exfalso
    have hpc : p ∈ (c : Set L.flow.SpaceTime) := hc'S hp
    have h₁ := hbase p hpc (((r / 4) ^ 2 : ℝ≥0) : ℝ) (by positivity) (by push_cast; nlinarith)
    have h₂ := hbase z hz (((r / 4) ^ 2 : ℝ≥0) : ℝ) (by positivity) (by push_cast; nlinarith)
    have hd := hdisj p hpc z hz hpz h₁ h₂
    have hz1 : z ∈ L.flow.parabolicNeighborhood p (r / 4) ((r / 4) ^ 2) ((r / 4) ^ 2) h₁ := by
      refine parabolicNeighborhood_mono L.flow p ?_ ?_ ?_ hpb h₁ hzp
      · rw [← NNReal.coe_le_coe]; push_cast; linarith
      · rw [← NNReal.coe_le_coe]; push_cast; nlinarith
      · rw [← NNReal.coe_le_coe]; push_cast; nlinarith
    have hz2 : z ∈ L.flow.parabolicNeighborhood z (r / 4) ((r / 4) ^ 2) ((r / 4) ^ 2) h₂ :=
      mem_parabolicNeighborhood_self L.flow z _ _ _ (by positivity) _
    exact disjoint_left.mp hd hz1 hz2
  exact (Finset.card_le_card hsub).trans hc'K

/-- **The disjoint-family count in the noncollapsed limit.** -/
theorem noncollapsedRFLimitDisjointPacking : NoncollapsedRFLimitDisjointPackingStatement :=
  noncollapsedRFLimitPassCovering rowBasicCovering

/-- **The basic covering in the noncollapsed limit** (Bamler I, Theorem 9.11, passed to the
limit as in Bamler III, `Lem_pass_covering_limit`). -/
theorem noncollapsedRFLimitBasicCovering : NoncollapsedRFLimitBasicCoveringStatement :=
  noncollapsedRFLimitBasicCovering_of_rowCovering rowBasicCovering noncollapsedRFLimitPassCovering

end RicciFlow.Bamler.Structure
