/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChartMeasure
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsic
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-!
# The chart intrinsic step and ball agreement at one time

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 9.19
(`Lem_HK_regular_weak`): the metric-lane inputs of its proof (blueprint bp919, nodes S0, S5 and
S6), in the chart form of the blueprint: `x = φ_{t₂}(p)` for one regular chart `φ`, chart balls
`B_{g'_t}(p, ρ)` (`riemannianBallOf`) in place of balls of the regular part. Without
Theorem 9.12(a) the regular part has no global metric `g`. At admissible times
`t ∈ openTimes φ` the chart conclusions imply the printed ones
(`RegularChart.ChartBallsAgreeAt.regularSliceEDist_eq_edist`,
`RegularChart.ChartBallsAgreeAt.regularSliceEDist_lt_iff`): Proposition 9.17(a) gives
`d_t ≤ d_{g_t}` (`edist_le_regularSliceEDist`), and the chart bound gives `d_{g_t} ≤ d_{g'_t}`
along slice maps (`regularSliceEDist_le_riemannianEDistOf`, which needs `t ∈ openTimes φ`).

## Not in this file

Lemma 9.19, and hence Proposition 9.16, is **not** proved here, nor in `RegularChartMeasure`:
these two modules supply inputs of its metric lane. Status (blueprint bp919), all done, each
unconditional (the pairing of Claim 9.19.1 is the integration lead's
`RegularChart.antitoneOn_integral_mul_of_locallyLipschitz`, IC-47, fed by the chart-Lipschitz
barrier, IC-44):
- CP2: Claim 9.19.1, `RegularChart.exists_mul_measure_image_ball_le_initial`
  (`RegularChartBarrierPairing`);
- CP3: Lemma 9.19(a), `RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt`
  (`RegularPartKernelSpeed`);
- CP4: Lemma 9.19(b) (W0, P1 and the assembly W1, BB2–BB5, H1),
  `RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated`
  (`RegularPartKernelSpeedBHeadline`);
- S7, the bridge `RegularBallsAgreeAt → ChartBallsAgreeAt`,
  `RegularChart.chartBallsAgreeAt_of_regularBallsAgreeAt` (`RegularPartKernelSpeedBBridge`): the
  producer of `RegularChart.ChartBallsAgreeAt` on the Proposition 9.17(c) branch of
  Lemma 9.19(b), next to the intrinsic branch `RegularChart.chartBallsAgreeAt_of_isIntrinsicAt`;
- Proposition 9.16(a) (`RegularPartKernelSpeedBDimFree`), and Proposition 9.16(b) and the bundled
  Proposition 9.16 (`RegularPartKernelSpeedBProp916`).

## Ball agreement at one time (S0)

- `RegularBallsAgreeAt F t`: the assertion of Proposition 9.17(c) at the single time `t`, the
  body of `RegularBallsAgree`; `regularBallsAgree_iff_forall_regularBallsAgreeAt`.
- `regularBallsAgreeAt_of_isIntrinsicAt`: it holds at every intrinsic left-accumulation time (the
  time-local form of `regularBallsAgree_of_isIntrinsic`).
- `RegularChart.ChartBallsAgreeAt φ p t r`: the chart form used by Lemma 9.19(b): for every
  `ρ ≤ r` such that `B_{g'_t}(p, ρ)` lies in a compact set, each `y ∈ X_t` with
  `d_t(φ_t(p), y) < ρ` is `φ_t(q)` with `d_{g'_t}(p, q) = d_t(φ_t(p), y)`.
  `RegularChart.ChartBallsAgreeAt.image_riemannianBallOf`: then
  `φ_t(B_{g'_t}(p, ρ)) = B(φ_t(p), ρ)`.
- `RegularChart.ChartBallsAgreeAt.regularSliceEDist_eq_edist` and
  `RegularChart.ChartBallsAgreeAt.regularSliceEDist_lt_iff`: at `t ∈ openTimes φ`, also
  `d_{g_t}(φ_t(p), y) = d_t(φ_t(p), y)` for `d_t(φ_t(p), y) < ρ`, and
  `B_{g_t}(φ_t(p), ρ) = B(φ_t(p), ρ)`: the printed conclusions.

## The chart intrinsic step (S6)

`RegularChart.exists_slice_eq_riemannianEDistOf_eq_of_isIntrinsicAt`: let `X` be intrinsic at a
left-accumulation time `t` of the chart interval, and `B_{g'_t}(p, ρ)` contained in a compact
`K ⊆ M'`. Then every `y ∈ X_t` with `d_t(φ_t(p), y) < ρ` is `φ_t(q)` with
`d_{g'_t}(p, q) = d_t(φ_t(p), y)`. A near-shortest `d_t`-path from `φ_t(p)` to `y` is cut, by a
Lebesgue number of the cover of the compact `φ_t(K)` by the open images of the local-isometry
neighbourhoods of condition (3), into steps along which `φ_t` preserves distances; induction
along the steps lifts the partition points to `M'`, keeping them in `K`, with `d_{g'_t}(p, ·)` at
most the partial length. This is the chart version of `regularSliceEDist_eq_edist_of_isIntrinsicAt`,
and `RegularChart.chartBallsAgreeAt_of_isIntrinsicAt` is the producer of `ChartBallsAgreeAt`.

## `H`-centers in a chart (S5)

For `H`-centers `z_i ∈ X_{s_i}` of `x ∈ X_t` at times `s_i ↗ t` (Proposition 3.34(g),
`tendsto_of_isHCenter`):
- `RegularChart.eventually_exists_slice_eq_of_isHCenter` (S5(i)): if `x = φ_t(p)`, then for every
  neighbourhood `U` of `p` in `M'`, eventually `z_i ∈ φ_{s_i}(U)`;
- `eventually_notMem_of_isHCenter`: eventually `(s_i, z_i)` avoids every compact subset of the
  regular part `R` not containing `(t, x)`, since such sets are closed (Theorem 9.12(e));
- `RegularChart.eventually_forall_slice_ne_of_isHCenter` (S5(ii)): in chart form, if `x` is not
  `φ_t(q)` for any `q` in a compact `K ⊆ M'`, then eventually `z_i ∉ φ_{s_i}(K)` at chart times
  `s_i ∈ [a, b]`, where `[a, b]` lies in the relative interior of the chart interval. The
  blueprint states this for `K = closure B_{g'_{t₂}}(p, 0.98 r)` and `x ∉ φ_{t₂}(B_{g'_{t₂}}(p,
  0.99 r))`.

## Non-vacuity

In `RegularChartIntrinsicExamples`, on the shrinking round sphere (`sphereFlow`, intrinsic at
every time, with the identity chart `sphereChart`): chart balls agree at every time and radius,
and give the printed conclusions; ball agreement holds at every time; the chart intrinsic step
applies to every point of every slice (the sphere is compact); and `H`-centers exist and enter
every chart neighbourhood.
-/

open Set Filter Topology
open DifferentialGeometry
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

section BallsAgreeAt

variable (F) in
/-- **The assertion of journal Proposition 9.17(c) at one time `t`** (blueprint node S0): for
every `x ∈ R_t` and `r > 0` such that the ball `B_{g_t}(x, r)` lies in a compact subset of `R_t`,
`B_{g_t}(x, r) = B(x, r)` and `d_{g_t} = d_t` on `B(x, r)`. `RegularBallsAgree F` is this assertion
at every time (`regularBallsAgree_iff_forall_regularBallsAgreeAt`). -/
def RegularBallsAgreeAt (t : I) : Prop :=
  ∀ (x : F.Slice t) (r : ℝ), 0 < r → (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart →
    (∃ K : Set (F.Slice t), IsCompact K ∧ (∀ z ∈ K, (⟨t, z⟩ : F.SpaceTime) ∈ F.regularPart) ∧
      ∀ z, F.regularSliceEDist t x z < ENNReal.ofReal r → z ∈ K) →
    ∀ y : F.Slice t,
      (F.regularSliceEDist t x y < ENNReal.ofReal r ↔ edist x y < ENNReal.ofReal r) ∧
        (edist x y < ENNReal.ofReal r → F.regularSliceEDist t x y = edist x y)

/-- **Proposition 9.17(c) is ball agreement at every time.** -/
theorem regularBallsAgree_iff_forall_regularBallsAgreeAt :
    F.RegularBallsAgree ↔ ∀ t, F.RegularBallsAgreeAt t :=
  Iff.rfl

/-- **Ball agreement at an intrinsic time**: if `X` is intrinsic at a left-accumulation time `t`
of `I`, the assertion of Proposition 9.17(c) holds at `t` (the time-local form of
`regularBallsAgree_of_isIntrinsic`). -/
theorem regularBallsAgreeAt_of_isIntrinsicAt {t : I} (hacc : IsLeftAccumulationTime I t)
    (hint : F.IsIntrinsicAt t) : F.RegularBallsAgreeAt t :=
  fun _ _ _ hx ⟨_, hK, hKR, hball⟩ y =>
    F.regularSliceEDist_lt_iff_of_isIntrinsicAt hacc hint hx hK hKR hball y

end BallsAgreeAt

namespace RegularChart

variable (φ : F.RegularChart)

section IntrinsicStep

/-- **The partition argument of the chart intrinsic step.** At a left-accumulation time `t` of the
chart interval, along a path `γ` in `X_t` from `φ_t(p)` to `y`, if every `q ∈ M'` with
`d_{g'_t}(p, q)` at most the `d_t`-length of `γ` lies in a compact `K`, then `y = φ_t(q)` for some
`q` with `d_{g'_t}(p, q)` at most the length of `γ`. -/
private theorem exists_slice_eq_riemannianEDistOf_le_eLength {t : I} (ht : (t : ℝ) ∈ φ.times)
    (hacc : IsLeftAccumulationTime I t) {p : φ.Carrier} {K : Set φ.Carrier} (hK : IsCompact K)
    {y : F.Slice t} (γ : Path (φ.slice ⟨t, ht⟩ p) y)
    (hγK : ∀ q, riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) p q ≤ γ.eLength → q ∈ K) :
    ∃ q, φ.slice ⟨t, ht⟩ q = y ∧
      riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) p q ≤ γ.eLength := by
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
  -- uniform continuity of the path and a fine uniform partition of `[0, 1]`
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    γ.continuous_extend.continuousOn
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
  have hstep : ∀ k, dist (γ.extend (u k)) (γ.extend (u (k + 1))) < δ := by
    intro k
    refine hηδ _ (huI k) _ (huI (k + 1)) ?_
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hmono (Nat.le_succ k)))]
    have h3 : 1 / (N : ℝ) < η := by
      rw [div_lt_iff₀ hNpos]
      rw [div_lt_iff₀ hη] at hN
      linarith
    exact (RicciFlow.Geometry.uniformPartition_step hNpos k).trans_lt h3
  -- partial sums of chords are at most the length
  set S : ℕ → ℝ≥0∞ := fun k =>
    ∑ j ∈ Finset.range k, edist (γ.extend (u (j + 1))) (γ.extend (u j)) with hS
  have hSle : ∀ k, S k ≤ γ.eLength := fun k => eVariationOn.sum_le hmono huI
  -- induction along the partition: chart lifts of the partition points
  have key : ∀ k, ∃ q, φ.slice ⟨t, ht⟩ q = γ.extend (u k) ∧
      riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) p q ≤ S k := by
    intro k
    induction k with
    | zero =>
      refine ⟨p, by rw [hu0, γ.extend_zero], ?_⟩
      rw [riemannianEDistOf_self]
      exact bot_le
    | succ k ih =>
      obtain ⟨q, hq, hdq⟩ := ih
      have hqK : q ∈ K := hγK q (hdq.trans (hSle k))
      obtain ⟨w, hw⟩ := hleb _ (mem_image_of_mem _ hqK)
      obtain ⟨a, ha, hfa⟩ := hw (Metric.mem_ball_self hδ)
      have hqU : q ∈ U w := φ.injective_slice _ hfa ▸ ha
      obtain ⟨b, hb, hfb⟩ := hw (show γ.extend (u (k + 1)) ∈
          Metric.ball (φ.slice ⟨t, ht⟩ q) δ by
        rw [Metric.mem_ball, hq, dist_comm]
        exact hstep k)
      refine ⟨b, hfb, ?_⟩
      calc riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) p b
          ≤ riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) p q +
              riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) q b :=
            riemannianEDistOf_triangle _ _ _ _
        _ ≤ S k + edist (γ.extend (u (k + 1))) (γ.extend (u k)) := by
            rw [← hUiso w q hqU b hb, hq, hfb, edist_comm]
            exact add_le_add hdq le_rfl
        _ = S (k + 1) := (Finset.sum_range_succ _ k).symm
  obtain ⟨q, hq, hd⟩ := key N
  rw [huN, γ.extend_one] at hq
  exact ⟨q, hq, hd.trans (hSle N)⟩

/-- **The chart intrinsic step (S6).** Let `X` be intrinsic at a left-accumulation time `t` of `I`
in the interval of the regular chart `φ`, and let the chart ball `B_{g'_t}(p, ρ)` lie in a compact
set `K ⊆ M'`. Then every `y ∈ X_t` with `d_t(φ_t(p), y) < ρ` is `y = φ_t(q)` with
`d_{g'_t}(p, q) = d_t(φ_t(p), y)`. -/
theorem exists_slice_eq_riemannianEDistOf_eq_of_isIntrinsicAt {t : I}
    (ht : (t : ℝ) ∈ φ.times) (hacc : IsLeftAccumulationTime I t) (hint : F.IsIntrinsicAt t)
    {p : φ.Carrier} {ρ : ℝ} {K : Set φ.Carrier} (hK : IsCompact K)
    (hball : riemannianBallOf (φ.metric t) p ρ ⊆ K) {y : F.Slice t}
    (hy : edist (φ.slice ⟨t, ht⟩ p) y < ENNReal.ofReal ρ) :
    ∃ q, φ.slice ⟨t, ht⟩ q = y ∧
      riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) p q = edist (φ.slice ⟨t, ht⟩ p) y := by
  have hle : ∀ r, edist (φ.slice ⟨t, ht⟩ p) y < r → r ≤ ENNReal.ofReal ρ →
      ∃ q, φ.slice ⟨t, ht⟩ q = y ∧ riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) p q < r := by
    intro r hr hrρ
    obtain ⟨γ, hγ⟩ := IsLengthSpace.exists_eLength_lt hint hr
    obtain ⟨q, hq, hd⟩ := φ.exists_slice_eq_riemannianEDistOf_le_eLength ht hacc hK γ
      fun q hq => hball (hq.trans_lt (hγ.trans_le hrρ))
    exact ⟨q, hq, hd.trans_lt hγ⟩
  obtain ⟨q, hq, -⟩ := hle _ hy le_rfl
  refine ⟨q, hq, le_antisymm (le_of_forall_gt_imp_ge_of_dense fun r hr => ?_) ?_⟩
  · obtain ⟨q', hq', hd⟩ := hle (min r (ENNReal.ofReal ρ)) (lt_min hr hy) (min_le_right _ _)
    rw [φ.injective_slice _ (hq'.trans hq.symm)] at hd
    exact hd.le.trans (min_le_left _ _)
  · rw [← hq]
    exact φ.edist_slice_le_riemannianEDistOf _ p q

/-- **Chart balls agree at time `t` around `p` up to radius `r`** (blueprint node S0, the chart
form of the extra hypothesis of Lemma 9.19(b)): for every `ρ ≤ r` such that the chart ball
`B_{g'_t}(p, ρ)` lies in a compact subset of `M'`, every `y ∈ X_t` with `d_t(φ_t(p), y) < ρ` is
`φ_t(q)` with `d_{g'_t}(p, q) = d_t(φ_t(p), y)`. It holds at intrinsic times
(`chartBallsAgreeAt_of_isIntrinsicAt`).

The producer on the Proposition 9.17(c) side, S7 (the bridge
`RegularBallsAgreeAt → ChartBallsAgreeAt`), is not in this file: it is
`RegularChart.chartBallsAgreeAt_of_regularBallsAgreeAt` (`RegularPartKernelSpeedBBridge`), at
left-accumulation times `t ∈ openTimes φ`. Lemma 9.19(b) (`RegularPartKernelSpeedBHeadline`)
feeds it Proposition 9.17(c) for `H`-concentrated, almost always intrinsic metric flows over
left-open intervals (`Bamler.MetricFlow.regularBallsAgree_of_isHConcentrated`, integration
IC-31). -/
def ChartBallsAgreeAt (p : φ.Carrier) (t : I) (r : ℝ) : Prop :=
  ∀ (ht : (t : ℝ) ∈ φ.times) (ρ : ℝ), ρ ≤ r →
    (∃ K : Set φ.Carrier, IsCompact K ∧ riemannianBallOf (φ.metric t) p ρ ⊆ K) →
    ∀ y : F.Slice t, edist (φ.slice ⟨t, ht⟩ p) y < ENNReal.ofReal ρ →
      ∃ q, φ.slice ⟨t, ht⟩ q = y ∧
        riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) p q = edist (φ.slice ⟨t, ht⟩ p) y

/-- **Chart balls agree at intrinsic times (S6)**: if `X` is intrinsic at a left-accumulation time
`t` of `I`, chart balls of every regular chart agree at `t`, around every point, up to every
radius. -/
theorem chartBallsAgreeAt_of_isIntrinsicAt {t : I} (hacc : IsLeftAccumulationTime I t)
    (hint : F.IsIntrinsicAt t) (p : φ.Carrier) (r : ℝ) : φ.ChartBallsAgreeAt p t r :=
  fun ht _ _ ⟨_, hK, hball⟩ _ hy =>
    φ.exists_slice_eq_riemannianEDistOf_eq_of_isIntrinsicAt ht hacc hint hK hball hy

variable {φ} in
/-- **Agreeing chart balls are mapped onto metric balls**: if chart balls agree at `t` around `p`
up to radius `r`, and `B_{g'_t}(p, ρ)`, `ρ ≤ r`, lies in a compact set, then
`φ_t(B_{g'_t}(p, ρ)) = B(φ_t(p), ρ)`. -/
theorem ChartBallsAgreeAt.image_riemannianBallOf {p : φ.Carrier} {t : I} {r : ℝ}
    (h : φ.ChartBallsAgreeAt p t r) (ht : (t : ℝ) ∈ φ.times) {ρ : ℝ} (hρ : ρ ≤ r)
    {K : Set φ.Carrier} (hK : IsCompact K) (hball : riemannianBallOf (φ.metric t) p ρ ⊆ K) :
    φ.slice ⟨t, ht⟩ '' riemannianBallOf (φ.metric t) p ρ =
      Metric.ball (φ.slice ⟨t, ht⟩ p) ρ := by
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [Metric.mem_ball, dist_comm, ← edist_lt_ofReal]
    exact (φ.edist_slice_le_riemannianEDistOf _ p q).trans_lt hq
  · intro hy
    rw [Metric.mem_ball, dist_comm, ← edist_lt_ofReal] at hy
    obtain ⟨q, hq, hd⟩ := h ht ρ hρ ⟨K, hK, hball⟩ y hy
    exact ⟨q, show riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) p q < ENNReal.ofReal ρ from
      hd ▸ hy, hq⟩

variable {φ} in
/-- **Agreeing chart balls give `d_{g_t} = d_t`, the printed conclusion** (of Proposition 9.17(c)
and Lemma 9.19(b)). Let chart balls agree at an admissible time `t ∈ openTimes φ` around `p` up
to radius `r`, and let `B_{g'_t}(p, ρ)`, `ρ ≤ r`, lie in a compact set. Then
`d_{g_t}(φ_t(p), y) = d_t(φ_t(p), y)` for every `y ∈ X_t` with `d_t(φ_t(p), y) < ρ`. The chart
gives `y = φ_t(q)` with `d_{g'_t}(p, q) = d_t(φ_t(p), y)`; the chart bound
`regularSliceEDist_le_riemannianEDistOf`, which needs `t ∈ openTimes φ`, gives
`d_{g_t} ≤ d_{g'_t}`; and Proposition 9.17(a), `edist_le_regularSliceEDist`, gives
`d_t ≤ d_{g_t}`. -/
theorem ChartBallsAgreeAt.regularSliceEDist_eq_edist {p : φ.Carrier} {t : I} {r : ℝ}
    (h : φ.ChartBallsAgreeAt p t r) (ht : (t : ℝ) ∈ φ.openTimes) {ρ : ℝ} (hρ : ρ ≤ r)
    {K : Set φ.Carrier} (hK : IsCompact K) (hball : riemannianBallOf (φ.metric t) p ρ ⊆ K)
    {y : F.Slice t} (hy : edist (φ.slice ⟨t, ht.1⟩ p) y < ENNReal.ofReal ρ) :
    F.regularSliceEDist t (φ.slice ⟨t, ht.1⟩ p) y = edist (φ.slice ⟨t, ht.1⟩ p) y := by
  obtain ⟨q, rfl, hq⟩ := h ht.1 ρ hρ ⟨K, hK, hball⟩ y hy
  refine le_antisymm ?_ (F.edist_le_regularSliceEDist _ _)
  rw [← hq]
  exact F.regularSliceEDist_le_riemannianEDistOf φ ht p q

variable {φ} in
/-- **Agreeing chart balls give `B_{g_t}(φ_t(p), ρ) = B(φ_t(p), ρ)`**, the ball form of the
printed conclusion, under the hypotheses of `ChartBallsAgreeAt.regularSliceEDist_eq_edist`. -/
theorem ChartBallsAgreeAt.regularSliceEDist_lt_iff {p : φ.Carrier} {t : I} {r : ℝ}
    (h : φ.ChartBallsAgreeAt p t r) (ht : (t : ℝ) ∈ φ.openTimes) {ρ : ℝ} (hρ : ρ ≤ r)
    {K : Set φ.Carrier} (hK : IsCompact K) (hball : riemannianBallOf (φ.metric t) p ρ ⊆ K)
    (y : F.Slice t) :
    F.regularSliceEDist t (φ.slice ⟨t, ht.1⟩ p) y < ENNReal.ofReal ρ ↔
      edist (φ.slice ⟨t, ht.1⟩ p) y < ENNReal.ofReal ρ :=
  ⟨(F.edist_le_regularSliceEDist _ _).trans_lt, fun hy =>
    (h.regularSliceEDist_eq_edist ht hρ hK hball hy).trans_lt hy⟩

end IntrinsicStep

section HCenters

/-- **`H`-centers enter the chart image of every neighbourhood (S5(i)).** Let `z_i ∈ X_{s_i}` be
`H`-centers of `φ_t(p)` at times `s_i ≤ t` with `s_i → t`. For every neighbourhood `U` of `p` in
`M'`, eventually `s_i` is a time of the chart and `z_i = φ_{s_i}(q)` for some `q ∈ U`. -/
theorem eventually_exists_slice_eq_of_isHCenter {H : ℝ≥0} {t : I} (ht : (t : ℝ) ∈ φ.times)
    {p : φ.Carrier} {U : Set φ.Carrier} (hU : U ∈ 𝓝 p) {α : Type*} {l : Filter α}
    {s : α → I} (hs : ∀ i, s i ≤ t) (hlim : Tendsto (fun i => (s i : ℝ)) l (𝓝 t))
    {z : ∀ i, F.Slice (s i)} (hz : ∀ i, F.IsHCenter H (s i) t (hs i) (φ.slice ⟨t, ht⟩ p) (z i)) :
    ∀ᶠ i in l, ∃ (hi : (s i : ℝ) ∈ φ.times) (q : φ.Carrier), q ∈ U ∧ φ.slice ⟨s i, hi⟩ q = z i := by
  have hT : Tendsto (fun i => (⟨s i, z i⟩ : F.SpaceTime)) l (𝓝 (φ.toSpaceTime (p, ⟨t, ht⟩))) :=
    F.tendsto_of_isHCenter (fun i => ⟨s i, z i⟩) l ⟨t, φ.slice ⟨t, ht⟩ p⟩ H hs hlim hz
  filter_upwards [hT (φ.isOpenEmbedding_toSpaceTime.isOpenMap.image_mem_nhds
    (prod_mem_nhds hU univ_mem))] with i hi
  obtain ⟨⟨q, s'⟩, ⟨hq, -⟩, h⟩ := hi
  have hs's : (s' : ℝ) = s i := congrArg (fun w : F.SpaceTime => (w.time : ℝ)) h
  have hsi : (s i : ℝ) ∈ φ.times := hs's ▸ s'.2
  have hs'eq : s' = ⟨s i, hsi⟩ := Subtype.ext hs's
  subst hs'eq
  exact ⟨hsi, q, hq,
    (φ.eq_slice_of_toSpaceTime_eq (p := (q, ⟨s i, hsi⟩)) (t := ⟨s i, hsi⟩) (y := z i) h).2⟩

end HCenters

end RegularChart

section HCenters

/-- **`H`-centers avoid compact sets of regular points** (the topological core of S5(ii)). Let
`z_i ∈ X_{s_i}` be `H`-centers of `y ∈ X_t` at times `s_i ≤ t` with `s_i → t`. If `C ⊆ R` is
compact and `(t, y) ∉ C`, then eventually `(s_i, z_i) ∉ C`: `C` is closed (Theorem 9.12(e)) and
`(s_i, z_i) → (t, y)` (Proposition 3.34(g)). -/
theorem eventually_notMem_of_isHCenter {C : Set F.SpaceTime} (hC : IsCompact C)
    (hCR : C ⊆ F.regularPart) {H : ℝ≥0} {t : I} {y : F.Slice t}
    (hy : (⟨t, y⟩ : F.SpaceTime) ∉ C) {α : Type*} {l : Filter α} {s : α → I}
    (hs : ∀ i, s i ≤ t) (hlim : Tendsto (fun i => (s i : ℝ)) l (𝓝 t))
    {z : ∀ i, F.Slice (s i)} (hz : ∀ i, F.IsHCenter H (s i) t (hs i) y (z i)) :
    ∀ᶠ i in l, (⟨s i, z i⟩ : F.SpaceTime) ∉ C :=
  F.tendsto_of_isHCenter (fun i => ⟨s i, z i⟩) l ⟨t, y⟩ H hs hlim hz
    ((isClosed_of_isCompact_of_subset_regularPart hC hCR).isOpen_compl.mem_nhds hy)

/-- **`H`-centers avoid compact chart sets (S5(ii)).** Let `[a, b]` lie in the relative interior
of the interval of a regular chart `φ` (`openTimes`), `K ⊆ M'` compact, and `y ∈ X_t` not of the
form `φ_t(q)`, `q ∈ K`, if `t ∈ [a, b]`. Let `z_i ∈ X_{s_i}` be `H`-centers of `y` at times
`s_i ≤ t` with `s_i → t`. Then eventually `z_i ≠ φ_{s_i}(q)` for all `q ∈ K` whenever
`s_i ∈ [a, b]`. -/
theorem RegularChart.eventually_forall_slice_ne_of_isHCenter (φ : F.RegularChart)
    {K : Set φ.Carrier} (hK : IsCompact K) {a b : ℝ} (hab : Icc a b ⊆ φ.openTimes) {H : ℝ≥0}
    {t : I} {y : F.Slice t} (hy : ∀ (ht : (t : ℝ) ∈ Icc a b), ∀ q ∈ K,
      φ.slice ⟨t, (hab ht).1⟩ q ≠ y) {α : Type*} {l : Filter α} {s : α → I}
    (hs : ∀ i, s i ≤ t) (hlim : Tendsto (fun i => (s i : ℝ)) l (𝓝 t))
    {z : ∀ i, F.Slice (s i)} (hz : ∀ i, F.IsHCenter H (s i) t (hs i) y (z i)) :
    ∀ᶠ i in l, ∀ (hi : (s i : ℝ) ∈ Icc a b), ∀ q ∈ K, φ.slice ⟨s i, (hab hi).1⟩ q ≠ z i := by
  set Ts : Set φ.times := (↑) ⁻¹' Icc a b with hTs
  have hTc : IsCompact Ts := by
    rw [hTs, Subtype.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 fun r hr => (hab hr).1]
    exact isCompact_Icc
  have hC : IsCompact (φ.toSpaceTime '' (K ×ˢ Ts)) :=
    (hK.prod hTc).image φ.isOpenEmbedding_toSpaceTime.continuous
  have hCR : φ.toSpaceTime '' (K ×ˢ Ts) ⊆ F.regularPart := by
    rintro _ ⟨⟨q, r⟩, ⟨-, hr⟩, rfl⟩
    exact φ.isRegularPoint (q, r) (hab hr).2
  have hyC : (⟨t, y⟩ : F.SpaceTime) ∉ φ.toSpaceTime '' (K ×ˢ Ts) := by
    rintro ⟨⟨q, r⟩, ⟨hq, hr⟩, h⟩
    have hrt : (r : ℝ) = t := congrArg (fun w : F.SpaceTime => (w.time : ℝ)) h
    have htab : (t : ℝ) ∈ Icc a b := hrt ▸ hr
    have hreq : r = ⟨t, (hab htab).1⟩ := Subtype.ext hrt
    subst hreq
    exact hy htab q hq
      (φ.eq_slice_of_toSpaceTime_eq (p := (q, ⟨t, (hab htab).1⟩)) (t := ⟨t, (hab htab).1⟩)
        (y := y) h).2
  filter_upwards [eventually_notMem_of_isHCenter hC hCR hyC hs hlim hz] with i hi hiab q hq hqz
  refine hi ⟨(q, ⟨s i, (hab hiab).1⟩), ⟨hq, hiab⟩, ?_⟩
  rw [← hqz]
  rfl

end HCenters

end Bamler.MetricFlow

end
