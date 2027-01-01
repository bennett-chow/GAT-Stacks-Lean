/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWaitingBall
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryReindexedBall
import RicciFlow.Bamler.MetricFlow.StarDimension
import Mathlib.Topology.Sequences

/-! # Compact later poles lie in one original source ball

A compactness engine for the actual original closed rows: varying-coordinate
point convergence and the proved waiting localization rule out poles escaping
every original terminal ball. The atlas application must supply the actual
varying-point convergence; it cannot be replaced by fixed-point convergence.
-/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Sequentially compatible compact pole families admit one radius and one
tail on the original closed rows. This engine is applied to actual chart
embeddings using native varying-coordinate convergence and restriction reflection. -/
theorem eventually_original_compact_poles_in_terminal_ball
    (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (hterminal : Q.HasSingletonSlice h) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    {B : Type v} [TopologicalSpace B] [FirstCountableTopology B] [CompactSpace B]
    (src : ∀ k, B → (P.poleRows (some (σ k))).flow.SpaceTime)
    (lim : B → Q.flow.SpaceTime) (hpast : ∀ p, ((lim p).time : ℝ) < h)
    (hseq : ∀ (κ : ℕ → ℕ) (_hκ : StrictMono κ) (q : ℕ → B) (p : B),
      Tendsto q atTop (𝓝 p) →
      let X : ∀ (o : Option ℕ), (P.poleRows (o.map (σ ∘ κ))).flow.SpaceTime := fun o => match o with
        | none => lim p
        | some i => src (κ i) (q i)
      (P.comparison.reindex (Option.map (σ ∘ κ))).PointConvergesWithin
        (fun o => (X o).time) (fun o => (X o).point) ∅) :
    ∃ R : ℝ≥0, 1 ≤ R ∧ ∀ᶠ k in atTop,
      ∃ hb : h - (R ^ 2 : ℝ≥0) ∈ (P.poleRows (some (σ k))).times,
        ∀ p : B, src k p ∈
          (P.poleRows (some (σ k))).flow.parabolicBall (P.terminalRow (σ k)) R hb := by
  classical
  by_contra hn
  have hbad (R : ℝ≥0) (hR : 1 ≤ R) : ∃ᶠ k in atTop,
      ¬∃ hb : h - (R ^ 2 : ℝ≥0) ∈ (P.poleRows (some (σ k))).times,
        ∀ p : B, src k p ∈
          (P.poleRows (some (σ k))).flow.parabolicBall (P.terminalRow (σ k)) R hb := by
    apply not_eventually.mp
    exact fun hg => hn ⟨R, hR, hg⟩
  let r (n : ℕ) : ℝ≥0 := n + 1
  have hdepth : Tendsto (fun k => (P.depth (σ k) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (P.depth_tendsto.comp hσ.tendsto_atTop)
  have hbase (n : ℕ) : ∀ᶠ k in atTop,
      h - ((r n) ^ 2 : ℝ≥0) ∈ (P.poleRows (some (σ k))).times := by
    filter_upwards [hdepth.eventually (eventually_ge_atTop ((r n : ℝ) ^ 2 - h))] with k hk
    change -((P.depth (σ k) : ℝ) + 1) ≤ h - ((r n) ^ 2 : ℝ≥0) ∧
      h - ((r n) ^ 2 : ℝ≥0) ≤ h
    push_cast
    constructor
    · linarith
    · exact sub_le_self _ (sq_nonneg _)
  have hpick (n M : ℕ) : ∃ d : ℕ × B, M ≤ d.1 ∧
      (h - ((r n) ^ 2 : ℝ≥0) ∈ (P.poleRows (some (σ d.1))).times) ∧
      src d.1 d.2 ∉ (P.poleRows (some (σ d.1))).flow.starBall (P.terminalRow (σ d.1)) (r n) := by
    have hr : 1 ≤ r n := by
      dsimp only [r]
      exact le_add_of_nonneg_left (show (0 : ℝ≥0) ≤ (n : ℝ≥0) from bot_le)
    obtain ⟨k, hkM, hkbad, hbk⟩ :=
      frequently_atTop.mp ((hbad (r n) hr).and_eventually (hbase n)) M
    have hnot : ¬∀ p : B, src k p ∈
        (P.poleRows (some (σ k))).flow.parabolicBall (P.terminalRow (σ k)) (r n) hbk :=
      fun hg => hkbad ⟨hbk, hg⟩
    obtain ⟨p, hp⟩ := not_forall.mp hnot
    refine ⟨(k, p), hkM, hbk, ?_⟩
    simpa only [starBall_eq_parabolicBall (x := P.terminalRow (σ k)) (r := r n) hbk] using hp
  choose pick hpick using hpick
  let d : ℕ → ℕ × B := Nat.rec (pick 0 0) (fun n prev => pick (n + 1) (prev.1 + 1))
  let κ : ℕ → ℕ := fun n => (d n).1
  let q : ℕ → B := fun n => (d n).2
  have hκ : StrictMono κ := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact (Nat.lt_succ_self (d n).1).trans_le (hpick (n + 1) ((d n).1 + 1)).1
  have hd (n : ℕ) : h - ((r n) ^ 2 : ℝ≥0) ∈ (P.poleRows (some (σ (κ n)))).times ∧
      src (κ n) (q n) ∉
        (P.poleRows (some (σ (κ n)))).flow.starBall (P.terminalRow (σ (κ n))) (r n) := by
    cases n with
    | zero => exact (hpick 0 0).2
    | succ n => exact (hpick (n + 1) ((d n).1 + 1)).2
  obtain ⟨p, φ, hφ, hq⟩ := SeqCompactSpace.tendsto_subseq q
  let τ := κ ∘ φ
  have hτ : StrictMono τ := hκ.comp hφ
  let X : ∀ (o : Option ℕ), (P.poleRows (o.map (σ ∘ τ))).flow.SpaceTime := fun o => match o with
    | none => lim p
    | some i => src (τ i) (q (φ i))
  have hX : (P.comparison.reindex (Option.map (σ ∘ τ))).PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) ∅ := hseq τ hτ (q ∘ φ) p hq
  obtain ⟨R, _hR, hg⟩ := P.exists_reindexed_original_terminal_ball
    (σ ∘ τ) (hσ.comp hτ) full hH hterminal X hX (hpast p)
  obtain ⟨m, hm⟩ := exists_nat_ge R
  obtain ⟨i, hi, hmi⟩ := (hg.and (eventually_ge_atTop m)).exists
  obtain ⟨_history, hbR, hmem⟩ := hi
  have hRle : R ≤ r (φ i) := by
    apply hm.trans
    change (m : ℝ≥0) ≤ (φ i : ℝ≥0) + 1
    exact_mod_cast (hmi.trans (hφ.id_le i)).trans (Nat.le_succ (φ i))
  have hlarge : src (τ i) (q (φ i)) ∈
      (P.poleRows (some (σ (τ i)))).flow.starBall (P.terminalRow (σ (τ i))) (r (φ i)) := by
    apply starBall_mono hRle (hd (φ i)).1
    exact mem_iUnion.mpr ⟨hbR, hmem⟩
  exact (hd (φ i)).2 hlarge

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
