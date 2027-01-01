/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChartIntrinsic
import RicciFlow.Geometry.Metric.ExplicitPathLength

/-!
# From Proposition 9.17(c) at one time to agreeing chart balls (node S7)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 9.19
(`Lem_HK_regular_weak`): the extra hypothesis of assertion (b) is "`𝒳` is intrinsic at time
`t₁` or Proposition 9.17(c) holds". Its chart form is `RegularChart.ChartBallsAgreeAt`
(module `RegularChartIntrinsic`), whose producer on the intrinsic side is
`RegularChart.chartBallsAgreeAt_of_isIntrinsicAt`. This file supplies the producer on the
Proposition 9.17(c) side (blueprint bp919, node S7, gap G8).

## Main result

`RegularChart.chartBallsAgreeAt_of_regularBallsAgreeAt`: if Proposition 9.17(c) holds at a time
`t` (`RegularBallsAgreeAt F t`), `t` is a left-accumulation time of `I`, and the regular chart `φ`
is admissible at `t` (`t ∈ openTimes φ`), then chart balls of `φ` agree at `t` around every point
and up to every radius.

## Proof

Let `B_{g'_t}(p, ρ)` lie in a compact `K ⊆ M'` and `x = φ_t(p)`.
* **Chain lifting.** If `d_{g_t}(x, z) < m ≤ ρ`, then `z = φ_t(q)` with `d_{g'_t}(p, q) < m`.
  The distance `d_{g_t}` (`regularSliceEDist`) is the infimum over chains in `X_t` whose links lie
  in slices of admissible regular charts `ψ`, measured by `d_{g'^ψ_t}`. A link of `ψ`-length `< L`
  is the image of a `C¹` path `c` in `ψ`'s chart manifold of length `< L`; its image `ψ_t ∘ c` is a
  continuous path in `X_t` whose chords are bounded by the lengths of the corresponding pieces of
  `c` (`ψ_t` is `1`-Lipschitz). The partition argument of the chart intrinsic step (S6) lifts it
  into `φ`, starting from the lift of the previous link and staying in `K`
  (`RegularChart.exists_slice_eq_riemannianEDistOf_le_of_chartPath`). No length-invariance of
  slice transitions is needed: only that both slice maps are local isometries for `d_t`.
* So the `d_{g_t}`-ball of radius `ρ` lies in the compact set `φ_t(K)` of regular points, and
  Proposition 9.17(c) at `t` gives `d_{g_t}(x, y) = d_t(x, y)` for `d_t(x, y) < ρ`. Chain lifting
  at every level `m > d_{g_t}(x, y)` and the injectivity of `φ_t` give `y = φ_t(q)` with
  `d_{g'_t}(p, q) ≤ d_t(x, y)`, and `d_t ≤ d_{g'_t}` along `φ_t` gives equality.
-/

open Set Filter Topology
open DifferentialGeometry
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

namespace RegularChart

variable (φ : F.RegularChart)

/-- **Lifting a pushed-forward chart path (the partition argument of S6).** Let `t` be a
left-accumulation time in the interval of `φ`, `ψ` another regular chart with `t` in its interval,
and `c` a `C¹` path in `ψ`'s chart manifold with `ψ_t(c(0)) = φ_t(q₀)`. If every `q` with
`d_{g'_t}(q₀, q)` at most the `g'^ψ_t`-length `L` of `c|[0,1]` lies in a compact `K`, then
`ψ_t(c(1)) = φ_t(q)` for some `q` with `d_{g'_t}(q₀, q) ≤ L`. -/
theorem exists_slice_eq_riemannianEDistOf_le_of_chartPath {t : I} (ht : (t : ℝ) ∈ φ.times)
    (hacc : IsLeftAccumulationTime I t) (ψ : F.RegularChart) (ht' : (t : ℝ) ∈ ψ.times)
    {c : ℝ → ψ.Carrier} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 ψ.dim) 1 c) {q₀ : φ.Carrier}
    (hq₀ : φ.slice ⟨t, ht⟩ q₀ = ψ.slice ⟨t, ht'⟩ (c 0)) {K : Set φ.Carrier}
    (hK : IsCompact K)
    (hcK : ∀ q, riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) q₀ q ≤
      riemannianPathELength (ψ.metric t) c 0 1 → q ∈ K) :
    ∃ q, φ.slice ⟨t, ht⟩ q = ψ.slice ⟨t, ht'⟩ (c 1) ∧
      riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) q₀ q ≤
        riemannianPathELength (ψ.metric t) c 0 1 := by
  -- the open local-isometry neighbourhoods of condition (3) and their open images
  have hU : ∀ q : φ.Carrier, ∃ U : Set φ.Carrier, IsOpen U ∧ q ∈ U ∧ ∀ a ∈ U, ∀ b ∈ U,
      edist (φ.slice ⟨t, ht⟩ a) (φ.slice ⟨t, ht⟩ b) =
        riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) a b := fun q => by
    obtain ⟨U, hU, hiso⟩ := φ.localIsometry ⟨t, ht⟩ q
    exact ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.2 hU,
      fun a ha b hb => hiso a (interior_subset ha) b (interior_subset hb)⟩
  choose U hUo hqU hUiso using hU
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (hK.image (φ.continuous_slice _))
    (c := fun q : K => φ.slice ⟨t, ht⟩ '' U q) (fun q => φ.isOpenMap_slice ht hacc _ (hUo q))
    (by
      rintro _ ⟨q, hq, rfl⟩
      exact mem_iUnion.2 ⟨⟨q, hq⟩, mem_image_of_mem _ (hqU q)⟩)
  -- the pushed-forward path, its uniform continuity and a fine uniform partition of `[0, 1]`
  set γ : ℝ → F.Slice t := fun s => ψ.slice ⟨t, ht'⟩ (c s) with hγ
  have hγc : Continuous γ := (ψ.continuous_slice _).comp hc.continuous
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    hγc.continuousOn
  obtain ⟨η, hη, hηδ⟩ := Metric.uniformContinuousOn_iff.1 huc δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  set u : ℕ → ℝ := fun k => min (k / N) 1 with hu
  have hmono : Monotone u := fun a b hab => min_le_min_right _
    (div_le_div_of_nonneg_right (Nat.cast_le.2 hab) hNpos.le)
  have hu0 : u 0 = 0 := by simp [hu]
  have huN : u N = 1 := by simp [hu, div_self hNpos.ne']
  have huI : ∀ k, u k ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hstep : ∀ k, dist (γ (u k)) (γ (u (k + 1))) < δ := by
    intro k
    refine hηδ _ (huI k) _ (huI (k + 1)) ?_
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hmono (Nat.le_succ k)))]
    have h3 : 1 / (N : ℝ) < η := by
      rw [div_lt_iff₀ hNpos]
      rw [div_lt_iff₀ hη] at hN
      linarith
    exact (RicciFlow.Geometry.uniformPartition_step hNpos k).trans_lt h3
  -- partial lengths and the chord bound
  set S : ℕ → ℝ≥0∞ := fun k => riemannianPathELength (ψ.metric t) c 0 (u k) with hS
  have hSle : ∀ k, S k ≤ riemannianPathELength (ψ.metric t) c 0 1 := fun k =>
    riemannianPathELength_mono _ _ le_rfl (huI k).2
  have hchord : ∀ k, edist (γ (u (k + 1))) (γ (u k)) ≤
      riemannianPathELength (ψ.metric t) c (u k) (u (k + 1)) := by
    intro k
    rw [edist_comm]
    exact (ψ.edist_slice_le_riemannianEDistOf _ _ _).trans
      (riemannianEDistOf_le_riemannianPathELength _ c
        (.of_contMDiffOn hc.contMDiffOn) (hmono (Nat.le_succ k)))
  have hSsucc : ∀ k, S k + riemannianPathELength (ψ.metric t) c (u k) (u (k + 1)) =
      S (k + 1) := fun k =>
    riemannianPathELength_add _ c (huI k).1 (hmono (Nat.le_succ k))
  -- induction along the partition: chart lifts of the partition points
  have key : ∀ k, ∃ q, φ.slice ⟨t, ht⟩ q = γ (u k) ∧
      riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) q₀ q ≤ S k := by
    intro k
    induction k with
    | zero =>
      refine ⟨q₀, by rw [hu0]; exact hq₀, ?_⟩
      rw [riemannianEDistOf_self]
      exact bot_le
    | succ k ih =>
      obtain ⟨q, hq, hdq⟩ := ih
      have hqK : q ∈ K := hcK q (hdq.trans (hSle k))
      obtain ⟨w, hw⟩ := hleb _ (mem_image_of_mem _ hqK)
      obtain ⟨a, ha, hfa⟩ := hw (Metric.mem_ball_self hδ)
      have hqU : q ∈ U w := φ.injective_slice _ hfa ▸ ha
      obtain ⟨b, hb, hfb⟩ := hw (show γ (u (k + 1)) ∈
          Metric.ball (φ.slice ⟨t, ht⟩ q) δ by
        rw [Metric.mem_ball, hq, dist_comm]
        exact hstep k)
      refine ⟨b, hfb, ?_⟩
      calc riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) q₀ b
          ≤ riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) q₀ q +
              riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) q b :=
            riemannianEDistOf_triangle _ _ _ _
        _ ≤ S k + riemannianPathELength (ψ.metric t) c (u k) (u (k + 1)) := by
            rw [← hUiso w q hqU b hb, hq, hfb]
            exact add_le_add hdq ((edist_comm _ _).le.trans (hchord k))
        _ = S (k + 1) := hSsucc k
  obtain ⟨q, hq, hd⟩ := key N
  rw [huN] at hq
  exact ⟨q, hq, hd.trans (hSle N)⟩

/-- **Lifting one link of a chain (strict form).** Under the hypotheses of S7, if
`z = φ_t(q₀)` and `d_{g'_t}(p, q₀) + d^{chart}_t(z, y) < m ≤ ρ`, where `d^{chart}_t` is the
one-chart distance (`regularChartSliceEDist`) and `B_{g'_t}(p, ρ) ⊆ K` compact, then
`y = φ_t(q)` with `d_{g'_t}(p, q) < m`. -/
theorem exists_slice_eq_lt_of_regularChartSliceEDist_lt {t : I} (ht : (t : ℝ) ∈ φ.times)
    (hacc : IsLeftAccumulationTime I t) {p : φ.Carrier} {ρ : ℝ} {K : Set φ.Carrier}
    (hK : IsCompact K) (hball : riemannianBallOf (φ.metric t) p ρ ⊆ K) {q₀ : φ.Carrier}
    {y : F.Slice t} {m : ℝ≥0∞} (hm : m ≤ ENNReal.ofReal ρ)
    (hlt : riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) p q₀ +
      F.regularChartSliceEDist t (φ.slice ⟨t, ht⟩ q₀) y < m) :
    ∃ q, φ.slice ⟨t, ht⟩ q = y ∧ riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) p q < m := by
  set d₀ := riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) p q₀ with hd₀
  have hd₀top : d₀ ≠ ⊤ := ((le_self_add).trans_lt (hlt.trans_le (hm.trans_lt
    ENNReal.ofReal_lt_top).le)).ne
  have hlt' : F.regularChartSliceEDist t (φ.slice ⟨t, ht⟩ q₀) y < m - d₀ :=
    (ENNReal.cancel_of_ne hd₀top).lt_tsub_iff_left.2 hlt
  simp only [regularChartSliceEDist, iInf_lt_iff] at hlt'
  obtain ⟨ψ, hψt, a, b, ha, hb, hab⟩ := hlt'
  obtain ⟨c, hc0, hc1, hc, hclen⟩ := exists_riemannianPathELength_lt (ψ.metric t) a b _ hab
  have hlen : d₀ + riemannianPathELength (ψ.metric t) c 0 1 < m := by
    have := ENNReal.add_lt_add_left hd₀top hclen
    rwa [add_tsub_cancel_of_le (le_self_add.trans hlt.le)] at this
  obtain ⟨q, hq, hdq⟩ := φ.exists_slice_eq_riemannianEDistOf_le_of_chartPath ht hacc ψ hψt.1 hc
    (q₀ := q₀) (by rw [hc0, ha]) hK fun q' hq' => hball (show
      riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) p q' < ENNReal.ofReal ρ from
      ((riemannianEDistOf_triangle _ p q₀ q').trans (add_le_add le_rfl hq')).trans_lt
        (hlen.trans_le hm))
  refine ⟨q, by rw [hq, hc1, hb], ?_⟩
  exact ((riemannianEDistOf_triangle _ p q₀ q).trans (add_le_add le_rfl hdq)).trans_lt hlen

/-- **Chain lifting (strict form).** Under the hypotheses of S7, if `z = φ_t(q₀)` and
`d_{g'_t}(p, q₀)` plus the length of a chain from `z` to `y` is `< m ≤ ρ`, then `y = φ_t(q)` with
`d_{g'_t}(p, q) < m`. -/
theorem exists_slice_eq_lt_of_regularChainEDist_lt {t : I} (ht : (t : ℝ) ∈ φ.times)
    (hacc : IsLeftAccumulationTime I t) {p : φ.Carrier} {ρ : ℝ} {K : Set φ.Carrier}
    (hK : IsCompact K) (hball : riemannianBallOf (φ.metric t) p ρ ⊆ K) (l : List (F.Slice t)) :
    ∀ (q₀ : φ.Carrier) (y : F.Slice t) (m : ℝ≥0∞), m ≤ ENNReal.ofReal ρ →
      riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) p q₀ +
        F.regularChainEDist t (φ.slice ⟨t, ht⟩ q₀) l y < m →
      ∃ q, φ.slice ⟨t, ht⟩ q = y ∧ riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) p q < m := by
  induction l with
  | nil =>
    intro q₀ y m hm hlt
    exact φ.exists_slice_eq_lt_of_regularChartSliceEDist_lt ht hacc hK hball hm hlt
  | cons w l ih =>
    intro q₀ y m hm hlt
    rw [regularChainEDist, ← add_assoc] at hlt
    set e := F.regularChainEDist t w l y with he
    have hetop : e ≠ ⊤ := ((le_add_self).trans_lt (hlt.trans_le (hm.trans_lt
      ENNReal.ofReal_lt_top).le)).ne
    have hm' : riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) p q₀ +
        F.regularChartSliceEDist t (φ.slice ⟨t, ht⟩ q₀) w < m - e :=
      (ENNReal.cancel_of_ne hetop).lt_tsub_iff_right.2 hlt
    obtain ⟨qw, hqw, hdqw⟩ := φ.exists_slice_eq_lt_of_regularChartSliceEDist_lt ht hacc hK hball
      (tsub_le_self.trans hm) hm'
    refine ih qw y m hm ?_
    rw [hqw]
    have := ENNReal.add_lt_add_right hetop hdqw
    rwa [tsub_add_cancel_of_le (le_add_self.trans hlt.le)] at this

/-- **`d_{g_t}`-balls lift into the chart.** Under the hypotheses of S7, if
`d_{g_t}(φ_t(p), y) < m ≤ ρ`, then `y = φ_t(q)` with `d_{g'_t}(p, q) < m`. -/
theorem exists_slice_eq_lt_of_regularSliceEDist_lt {t : I} (ht : (t : ℝ) ∈ φ.times)
    (hacc : IsLeftAccumulationTime I t) {p : φ.Carrier} {ρ : ℝ} {K : Set φ.Carrier}
    (hK : IsCompact K) (hball : riemannianBallOf (φ.metric t) p ρ ⊆ K) {y : F.Slice t}
    {m : ℝ≥0∞} (hm : m ≤ ENNReal.ofReal ρ)
    (hlt : F.regularSliceEDist t (φ.slice ⟨t, ht⟩ p) y < m) :
    ∃ q, φ.slice ⟨t, ht⟩ q = y ∧ riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) p q < m := by
  obtain ⟨l, hl⟩ := iInf_lt_iff.1 hlt
  refine φ.exists_slice_eq_lt_of_regularChainEDist_lt ht hacc hK hball l p y m hm ?_
  rwa [riemannianEDistOf_self, zero_add]

/-- **Proposition 9.17(c) at one time gives agreeing chart balls (node S7).** If Proposition 9.17(c)
holds at a time `t` (`RegularBallsAgreeAt F t`), `t` is a left-accumulation time of `I`, and the
regular chart `φ` is admissible at `t` (`t ∈ openTimes φ`), then chart balls of `φ` agree at `t`
around every point `p` up to every radius `r`: for `ρ ≤ r` with `B_{g'_t}(p, ρ)` in a compact
set, every `y ∈ X_t` with `d_t(φ_t(p), y) < ρ` is `φ_t(q)` with
`d_{g'_t}(p, q) = d_t(φ_t(p), y)`. See the module docstring for the proof. -/
theorem chartBallsAgreeAt_of_regularBallsAgreeAt {t : I} (ht : (t : ℝ) ∈ φ.openTimes)
    (hacc : IsLeftAccumulationTime I t) (hagree : F.RegularBallsAgreeAt t) (p : φ.Carrier)
    (r : ℝ) : φ.ChartBallsAgreeAt p t r := by
  intro ht' ρ _ ⟨K, hK, hball⟩ y hy
  have hρ : 0 < ρ := by
    by_contra h
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 h)] at hy
    exact not_lt_zero hy
  -- the `d_{g_t}`-ball of radius `ρ` lies in the compact set `φ_t(K)` of regular points
  have hsub : ∀ z, F.regularSliceEDist t (φ.slice ⟨t, ht'⟩ p) z < ENNReal.ofReal ρ →
      z ∈ φ.slice ⟨t, ht'⟩ '' K := fun z hz => by
    obtain ⟨q, hq, hdq⟩ := φ.exists_slice_eq_lt_of_regularSliceEDist_lt ht' hacc hK hball le_rfl hz
    exact ⟨q, hball hdq, hq⟩
  have hreg : ∀ z ∈ φ.slice ⟨t, ht'⟩ '' K, (⟨t, z⟩ : F.SpaceTime) ∈ F.regularPart := by
    rintro _ ⟨q, -, rfl⟩
    exact φ.slice_mem_regularPart ht q
  have hRB := hagree (φ.slice ⟨t, ht'⟩ p) ρ hρ (φ.slice_mem_regularPart ht p)
    ⟨_, hK.image (φ.continuous_slice _), hreg, hsub⟩ y
  have heq := hRB.2 hy
  -- lifting at every level `m` above `d_{g_t}(x, y) = d_t(x, y)`
  have hle : ∀ m, F.regularSliceEDist t (φ.slice ⟨t, ht'⟩ p) y < m → m ≤ ENNReal.ofReal ρ →
      ∃ q, φ.slice ⟨t, ht'⟩ q = y ∧ riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) p q < m :=
    fun m hm hmρ => φ.exists_slice_eq_lt_of_regularSliceEDist_lt ht' hacc hK hball hmρ hm
  rw [heq] at hle
  obtain ⟨q, hq, -⟩ := hle _ hy le_rfl
  refine ⟨q, hq, le_antisymm (le_of_forall_gt_imp_ge_of_dense fun m hm => ?_) ?_⟩
  · obtain ⟨q', hq', hd⟩ := hle (min m (ENNReal.ofReal ρ)) (lt_min hm hy) (min_le_right _ _)
    rw [φ.injective_slice _ (hq'.trans hq.symm)] at hd
    exact hd.le.trans (min_le_left _ _)
  · rw [← hq]
    exact φ.edist_slice_le_riemannianEDistOf _ p q

end RegularChart

end Bamler.MetricFlow

end
