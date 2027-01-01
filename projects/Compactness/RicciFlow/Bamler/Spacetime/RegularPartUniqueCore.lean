/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.TimeIndependence
import RicciFlow.Analysis.Heat.InitialRegularityDischarge

/-!
# Theorem 9.12's uniqueness sentence: the target-only heat-flow core

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, journal
Theorem 9.12 (TeX `synthflow31-arxiv-2.tex` l.4969–4990) and Claim 9.12.1 (l.5064–5066, proof to
l.5089). The closing sentence of Theorem 9.12 (l.4989) says that (a)–(c) determine the smooth
structure on `R`, as well as `∂_𝔱` and `g`. Lane U1 (module `RegularPartUnique`) proves the slice
part from (b) alone. Lane U2 (scout S-912U, route F, items 2–5) adds (c) (l.4977–4978) and proves
the `∂_𝔱` and spacetime part. This module is checkpoint **U2-A**: the heat-flow argument of
Claim 9.12.1 with the source chart abstracted away. Checkpoint U2-B (module
`RegularPartUniqueHeat`) feeds it from a competing chart.

## Main results

- `RegularChart.eventually_curve_eq_of_hasDerivAt_pullback`: let `F` attain its initial data,
  `ψ` a regular chart of positive dimension, `[t₀, r]` in its interval, and `γ` a curve in `M'_ψ`
  with `γ(t₀) = z`, continuous from the right at `t₀`. Suppose that along `γ` every bounded heat
  flow from `t₀`, pulled back by `ψ`, has at each `s ∈ (t₀, r)` the time derivative it has at the
  frozen point `γ(s)`. Then `γ = z` on some `[t₀, t₀ + δ)`.

## Route

Steps 1–5 of module `TimeIndependence` (IC-18's `RegularChart.eventually_transitionCurve_eq`),
with `G(s) = (W_i(s, γ s) - W_i(s, z))_i` for the pulled-back heat flows `W_i` of coordinate
bumps. IC-18's core uses its source chart `φ` only through `V_i(s, x) = W_i(s, γ s)` and
`∂_s V_i(s, x) = ∂_s W_i(s, ·)|_{γ s}`. Here that derivative identity is the hypothesis `hγ`, so
any source can feed the core: a regular chart, or a competing chart with (b) and (c)
(`SpacetimeChart.hasDerivAt_pullback_transitionCurve`, module `RegularPartUniqueHeat`).
`LocalInitialRegularity` is discharged inside (`localInitialRegularity`, IC-31), so there is no
`hreg`. IC-18's core and its public statements are unchanged.

## Labels

**P** given its hypotheses, as a step of Claim 9.12.1's proof. `InitialDataAttainment F` is an
added hypothesis, not in the paper (which assumes only a metric flow over a left-open `I`); it is
the C ground of Theorem 9.12(a) and Claim 9.12.1 (IC-31, R-UNC), which this step inherits. The
`H`-concentrated form follows through `initialDataAttainment_of_isHConcentrated`. There is no new
K and no new `def`.

## Gaps

- **The base-time step** (l.5078–5080) is not derived from Definition 9.11 (2)–(5): it is the
  hypothesis `InitialDataAttainment`, which fails for the ghost-sheet flow (S-TI3/V-TI3). For
  general metric flows the closing sentence is the recorded paper gap (S-TI3/V-TI3), deferred;
  it is not refuted.
- **R-U1 A9, no witness that (c) is needed.** R-MS's translated chart satisfies (a) and (b) with
  another `∂_𝔱`, so (c) is needed in the closing sentence. That witness, or any non-identity slice
  isometry, is not formalized in lane U2 (a later lane of about 150–300 lines). It is a gap.
-/

open Set Filter Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature RicciFlow.Geometry
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal

noncomputable section

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ} {F : MetricFlow.{u} I}

open RicciFlow.Analysis.Heat in
/-- **The heat-flow argument of Claim 9.12.1, target only** (journal Theorem 9.12, proof of
Claim 9.12.1, TeX l.5064–5089; lane U2, checkpoint U2-A). Let `F` attain its initial data, `ψ` a
regular chart with `dim ψ ≠ 0` and `t₀ < r` in `I'_ψ`, and `γ : ℝ → M'_ψ` a curve with
`γ(t₀) = z` that tends to `z` from the right at `t₀`. Suppose that for every uniformly bounded
heat flow `u` over `I'_ψ ∩ [t₀, ∞)` and every `s ∈ (t₀, r)`, the pullback `W = u ∘ ψ` satisfies
`d/ds' W(s', γ s')|_{s'=s} = ∂_s W(s, γ s)` (`hγ`). Then `γ(s) = z` for `s ∈ [t₀, t₀ + δ)`.

Steps 1–5 of module `TimeIndependence`, with `G(s) = (W_i(s, γ s) - W_i(s, z))_i`: the source
chart of IC-18's `RegularChart.eventually_transitionCurve_eq` enters only through `hγ`. -/
theorem RegularChart.eventually_curve_eq_of_hasDerivAt_pullback (hatt : F.InitialDataAttainment)
    (ψ : F.RegularChart) {t₀ r : ℝ} (h0ψ : t₀ ∈ ψ.times) (hrψ : r ∈ ψ.times) (htr : t₀ < r)
    (hdim : ψ.dim ≠ 0) {z : ψ.Carrier} {γ : ℝ → ψ.Carrier} (hγ0 : γ t₀ = z)
    (hγc : Tendsto γ (𝓝[≥] t₀) (𝓝 z))
    (hγ : ∀ u : (F.restrict (ψ.times_inter_Ici_subset t₀)).HeatFlow,
      (∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) → ∀ s ∈ Ioo t₀ r,
        HasDerivAt (fun s' => ψ.pullback (ψ.times_inter_Ici_subset t₀) u s' (γ s'))
          (deriv (fun s' => ψ.pullback (ψ.times_inter_Ici_subset t₀) u s' (γ s)) s) s) :
    ∃ δ > 0, ∀ s, t₀ ≤ s → s < t₀ + δ → γ s = z := by
  classical
  -- **setup**
  have hacc : IsLeftAccumulationTime I t₀ := ψ.isLeftAccumulationTime_of_dim_ne_zero hdim h0ψ z
  have hIψ : Icc t₀ r ⊆ ψ.times := ψ.ordConnected_times.out h0ψ hrψ
  have hJc : (ψ.times ∩ Ici t₀).OrdConnected := ψ.ordConnected_times.inter ordConnected_Ici
  have hJmem : ∀ s, t₀ ≤ s → s ≤ r → s ∈ ψ.times ∩ Ici t₀ := fun s h1 h2 => ⟨hIψ ⟨h1, h2⟩, h1⟩
  let hJ : ψ.times ∩ Ici t₀ ⊆ I := ψ.times_inter_Ici_subset t₀
  let t₀J : ↥(ψ.times ∩ Ici t₀) := ⟨t₀, h0ψ, self_mem_Ici⟩
  set n := ψ.dim with hn
  set e := extChartAt (𝓡 n) z with he
  -- **input 6**: coordinate functions with compact support
  obtain ⟨ũ, hũs, hũc, hũe⟩ := exists_coordinate_bumps (n := n) z
  have hbd : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖ũ i a‖ ≤ C := fun i => by
    obtain ⟨C, hC⟩ := (hũc i).exists_bound_of_continuous (hũs i).continuous
    exact ⟨max C 0, le_max_right _ _, fun a => (hC a).trans (le_max_left _ _)⟩
  choose C hC0 hC using hbd
  -- **input 1**: heat flows with the transported data
  let f : Fin n → F.Slice ⟨t₀, ψ.times_subset h0ψ⟩ → ℝ := fun i => ψ.sliceData h0ψ (ũ i)
  have hfm : ∀ i, Measurable (f i) := fun i =>
    ψ.measurable_sliceData h0ψ hacc (hũs i).continuous
  have hfb : ∀ i q, ‖f i q‖ ≤ C i := fun i => ψ.norm_sliceData_le h0ψ (hC0 i) (hC i)
  let u : Fin n → (F.restrict hJ).HeatFlow := fun i =>
    heatFlowOfInitial (F.restrict hJ) t₀J (fun t => t.2.2) (f i) (hfm i) (C i) (hfb i)
  have hu0 : ∀ i, (u i).value t₀J = f i := fun i => heatFlowOfInitial_initial _ _ _ _ _ _ _
  have hub : ∀ i, ∃ C' : ℝ, ∀ t y, |(u i).value t y| ≤ C' := fun i => ⟨C i, fun t y => by
    have hup : ∀ q, (u i).value t₀J q ≤ C i := fun q => by
      rw [hu0 i]
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hfb i q)
    have hlo : ∀ q, -C i ≤ (u i).value t₀J q := fun q => by
      rw [hu0 i]
      exact neg_le.1 ((neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using hfb i q))
    exact abs_le.2 ⟨HeatFlow.ge_of_ge (F.restrict hJ) (u i) t₀J t t.2.2 hlo y,
      HeatFlow.le_of_le (F.restrict hJ) (u i) t₀J t t.2.2 hup y⟩⟩
  let W : Fin n → ℝ → ψ.Carrier → ℝ := fun i => ψ.pullback hJ (u i)
  -- **input 2**: Definition 9.11 (4) of the target after `t₀`
  have hWheat : ∀ i c d (hcd : c ≤ d), t₀ < c → d ≤ r →
      IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily ψ.metric) (W i) :=
    fun i c d hcd hc hd => ψ.isHeatOn_of_heatFlow hJ hJc (u i) (hub i) (W i)
      (fun t ht ht' y => ψ.pullback_of_mem hJ (u i) ht ht' y) (hJmem t₀ le_rfl htr.le) h0ψ hc
      (hJmem d (hc.le.trans hcd) hd) (hIψ ⟨hc.le.trans hcd, hd⟩) hcd
  -- **input 3**: continuity up to `t₀`
  have hWcont : ∀ i, ContinuousOn (fun q : ℝ × ψ.Carrier => W i q.1 q.2) (Ico t₀ r ×ˢ univ) := by
    rintro i ⟨s, a⟩ ⟨hs, -⟩
    have h := hatt ψ t₀ h0ψ hacc (u i) (hub i) a (by
      change ContinuousAt ((u i).value t₀J) _
      rw [hu0 i]
      exact ψ.continuousAt_sliceData h0ψ hacc (hũs i).continuous a)
    rcases eq_or_lt_of_le hs.1 with hst | hst
    · have hst' : s = t₀ := hst.symm
      rw [hst']
      exact h.mono (prod_mono (fun s hs => hJmem s hs.1 hs.2.le) subset_rfl)
    · have hheat := hWheat i ((t₀ + s) / 2) ((s + r) / 2) (by linarith [hs.2]) (by linarith)
        (by linarith [hs.2])
      have hnhds : Icc ((t₀ + s) / 2) ((s + r) / 2) ×ˢ (univ : Set ψ.Carrier) ∈ 𝓝 (s, a) :=
        prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith [hs.2])) univ_mem
      exact ((hheat.jointCont (s, a) ⟨⟨by linarith, by linarith [hs.2]⟩, trivial⟩).continuousAt
        hnhds).continuousWithinAt
  have hW0 : ∀ i, W i t₀ = ũ i := fun i => funext fun a => by
    change ψ.pullback hJ (u i) t₀ a = ũ i a
    rw [ψ.pullback_of_mem hJ (u i) (hJmem t₀ le_rfl htr.le) h0ψ a]
    change (u i).value t₀J (ψ.slice ⟨t₀, h0ψ⟩ a) = ũ i a
    rw [hu0 i]
    exact ψ.sliceData_slice h0ψ (ũ i) a
  -- **input 4**: local regularity up to `t₀` of `ψ`'s heat equation
  have hR : HeatInitialRegularity ψ.metric t₀ r :=
    heatInitialRegularity_of_isRicciFlowOn localInitialRegularity ψ.isRicciFlowOn h0ψ hrψ htr
  have hRi := fun i => hR (W i) (fun c d hcd hc hd => hWheat i c d hcd hc hd.le) (hWcont i)
    (by rw [hW0 i]; exact hũs i) z
  choose δ hδ ε hε L D hball hDc hDd hLip using hRi
  -- the initial differentials are the coordinate functionals
  have hD0 : ∀ i, D i t₀ (e z) = EuclideanSpace.proj i := by
    intro i
    have h1 := hDd i t₀ ⟨le_rfl, by linarith [hδ i]⟩ (e z) (Metric.mem_ball_self (hε i))
    have h2 : HasFDerivAt (fun y' => W i t₀ (e.symm y'))
        (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) (e z) := by
      refine (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [hũe] with y hy
      rw [hW0 i, hy i]
      simp
    exact h1.unique h2
  -- a uniform radius on which the differentials stay close to the coordinate functionals
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hdim)
  set κ : ℝ := 1 / (2 * n) with hκdef
  have hκ0 : 0 < κ := by positivity
  have hκ : (n : ℝ) * κ ≤ 1 / 2 := by
    rw [hκdef]
    field_simp
    exact le_rfl
  have hρ : ∀ i, ∃ ρ > 0, ∀ s y, s ∈ Ico t₀ (t₀ + δ i) → y ∈ Metric.ball (e z) (ε i) →
      |s - t₀| < ρ → ‖y - e z‖ < ρ → ‖D i s y - EuclideanSpace.proj i‖ < κ := by
    intro i
    have hc := hDc i (t₀, e z) ⟨⟨le_rfl, by linarith [hδ i]⟩, Metric.mem_ball_self (hε i)⟩
    obtain ⟨ρ, hρ, hρc⟩ := Metric.continuousWithinAt_iff.1 hc κ hκ0
    refine ⟨ρ, hρ, fun s y hs hy hs' hy' => ?_⟩
    have h := hρc (x := (s, y)) ⟨hs, hy⟩ (by
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
      exact max_lt hs' hy')
    rwa [dist_eq_norm, hD0 i] at h
  choose ρ hρ hρc using hρ
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hdim⟩⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min (fun i : Fin n => min (δ i) (min (ρ i) (ε i)))
  set μ := min (δ i₀) (min (ρ i₀) (ε i₀)) with hμdef
  have hμ : 0 < μ := lt_min (hδ i₀) (lt_min (hρ i₀) (hε i₀))
  have hμδ : ∀ i, μ ≤ δ i := fun i => (hi₀ i).trans (min_le_left _ _)
  have hμρ : ∀ i, μ ≤ ρ i := fun i => (hi₀ i).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμε : ∀ i, μ ≤ ε i := fun i =>
    (hi₀ i).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- **the lower Lipschitz bound** for `a ↦ (W_i(s, a))_i` near `z`
  have hanti : ∀ s ∈ Ico t₀ (t₀ + μ), ∀ y ∈ Metric.ball (e z) μ, ‖y - e z‖ ≤
      2 * ‖∑ i, (W i s (e.symm y) - W i s (e.symm (e z))) • EuclideanSpace.single i (1 : ℝ)‖ := by
    intro s hs y hy
    refine RicciFlow.Analysis.norm_sub_le_two_mul_norm_sum (w := fun i y' => W i s (e.symm y'))
      (D := fun i y' => D i s y') (convex_ball _ _) ?_ ?_ hκ hy (Metric.mem_ball_self hμ)
    · intro i y' hy'
      exact hDd i s ⟨hs.1, hs.2.trans_le (by linarith [hμδ i])⟩ y'
        (Metric.ball_subset_ball (hμε i) hy')
    · intro i y' hy'
      refine (hρc i s y' ⟨hs.1, hs.2.trans_le (by linarith [hμδ i])⟩
        (Metric.ball_subset_ball (hμε i) hy') ?_ ?_).le
      · rw [abs_of_nonneg (by linarith [hs.1])]
        linarith [hs.2, hμρ i]
      · exact (mem_ball_iff_norm.1 hy').trans_le (hμρ i)
  -- **the curve stays in the coordinate ball** on `[t₀, t₀ + T)`
  have hsrc : {a | a ∈ e.source ∧ e a ∈ Metric.ball (e z) μ} ∈ 𝓝 z :=
    inter_mem (extChartAt_source_mem_nhds z)
      ((continuousAt_extChartAt z).preimage_mem_nhds (Metric.ball_mem_nhds _ hμ))
  obtain ⟨θ, hθ, hθsub⟩ := Metric.mem_nhdsWithin_iff.1 (hγc hsrc)
  set T := min (min μ θ) (r - t₀) with hTdef
  have hT : 0 < T := lt_min (lt_min hμ hθ) (by linarith)
  have hTμ : T ≤ μ := (min_le_left _ _).trans (min_le_left _ _)
  have hTθ : T ≤ θ := (min_le_left _ _).trans (min_le_right _ _)
  have hTr : T ≤ r - t₀ := min_le_right _ _
  have hsT : ∀ s ∈ Ico t₀ (t₀ + T), γ s ∈ e.source ∧ e (γ s) ∈ Metric.ball (e z) μ ∧
      s < t₀ + μ ∧ s < r := by
    intro s hs
    have habs : |s - t₀| < T := by
      rw [abs_of_nonneg (by linarith [hs.1])]
      linarith [hs.2]
    have hγs := hθsub ⟨(by rw [Metric.mem_ball, Real.dist_eq]; linarith), hs.1⟩
    exact ⟨hγs.1, hγs.2, by linarith [hs.2], by linarith [hs.2]⟩
  -- **the comparison function** `G(s) = (W_i(s, γ s) - W_i(s, z))_i`
  let G : ℝ → EuclideanSpace ℝ (Fin n) := fun s =>
    ∑ i, (W i s (γ s) - W i s z) • EuclideanSpace.single i (1 : ℝ)
  have hGlow : ∀ s ∈ Ico t₀ (t₀ + T), ‖e (γ s) - e z‖ ≤ 2 * ‖G s‖ := by
    intro s hs
    obtain ⟨hγsrc, hγball, hsμ, -⟩ := hsT s hs
    have hG : G s = ∑ i, (W i s (e.symm (e (γ s))) - W i s (e.symm (e z))) •
        EuclideanSpace.single i (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e.left_inv hγsrc, he, extChartAt_to_inv]
    rw [hG]
    exact hanti s ⟨hs.1, hsμ⟩ (e (γ s)) hγball
  -- **the source hypothesis** gives the derivative of `G`
  let G' : ℝ → EuclideanSpace ℝ (Fin n) := fun s =>
    ∑ i, (deriv (fun r' => W i r' (γ s)) s - deriv (fun r' => W i r' z) s) •
      EuclideanSpace.single i (1 : ℝ)
  have hGd : ∀ s ∈ Ioo t₀ (t₀ + T), HasDerivAt G (G' s) s := by
    intro s hs
    have hsr : s < r := by linarith [hs.2]
    have hcd : (t₀ + s) / 2 ≤ (s + r) / 2 := by linarith [hs.1]
    have hsreg : s ∈ (RealTimeInterval.closed ((t₀ + s) / 2) ((s + r) / 2) hcd).regular :=
      ⟨by linarith [hs.1], by linarith⟩
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hWh := hWheat i _ _ hcd (by linarith [hs.1]) (by linarith)
    have hWdz := hWh.equation s hsreg z
    exact ((hγ (u i) (hub i) s ⟨hs.1, hsr⟩).sub hWdz.differentiableAt.hasDerivAt).smul_const
      (EuclideanSpace.single i (1 : ℝ))
  -- the derivative bound, from (C2)
  set K : ℝ := 2 * ∑ i, |L i| with hKdef
  have hGb : ∀ s ∈ Ioo t₀ (t₀ + T), ‖G' s‖ ≤ K * ‖G s‖ := by
    intro s hs
    have hsI : s ∈ Ico t₀ (t₀ + T) := ⟨hs.1.le, hs.2⟩
    obtain ⟨hγsrc, hγball, hsμ, -⟩ := hsT s hsI
    have hterm : ∀ i, |deriv (fun r' => W i r' (γ s)) s - deriv (fun r' => W i r' z) s| ≤
        |L i| * ‖e (γ s) - e z‖ := by
      intro i
      have h := hLip i s ⟨hs.1, hsμ.trans_le (by linarith [hμδ i])⟩ (e (γ s))
        (Metric.ball_subset_ball (hμε i) hγball) (e z) (Metric.mem_ball_self (hε i))
      rw [e.left_inv hγsrc, he, extChartAt_to_inv] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
    calc ‖G' s‖ ≤ ∑ i, |deriv (fun r' => W i r' (γ s)) s - deriv (fun r' => W i r' z) s| := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
      _ ≤ ∑ i, |L i| * ‖e (γ s) - e z‖ := Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i, |L i|) * ‖e (γ s) - e z‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i, |L i|) * (2 * ‖G s‖) :=
          mul_le_mul_of_nonneg_left (hGlow s hsI) (Finset.sum_nonneg fun i _ => abs_nonneg _)
      _ = K * ‖G s‖ := by rw [hKdef]; ring
  -- continuity of `G` on `[t₀, t₀ + T)` and `G(t₀) = 0`
  have hγcw : ContinuousWithinAt γ (Ico t₀ (t₀ + T)) t₀ := by
    have h : ContinuousWithinAt γ (Ici t₀) t₀ := by
      rw [ContinuousWithinAt, hγ0]
      exact hγc
    exact h.mono Ico_subset_Ici_self
  have hmaps : ∀ g : ℝ → ψ.Carrier, MapsTo (fun s => (s, g s)) (Ico t₀ (t₀ + T))
      (Ico t₀ r ×ˢ univ) := fun g s hs => ⟨⟨hs.1, (hsT s hs).2.2.2⟩, trivial⟩
  have hG0 : G t₀ = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hγ0, sub_self, zero_smul]
  have hGc : ContinuousOn G (Ico t₀ (t₀ + T)) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with hst | hst
    · rw [← hst]
      have hWγ : ∀ i, ContinuousWithinAt (fun s => W i s (γ s)) (Ico t₀ (t₀ + T)) t₀ := by
        intro i
        exact ContinuousWithinAt.comp (f := fun s => (s, γ s)) (x := t₀)
          (hWcont i (t₀, γ t₀) ⟨⟨le_rfl, htr⟩, trivial⟩)
          (continuousWithinAt_id.prodMk hγcw) (hmaps γ)
      have hWz : ∀ i, ContinuousWithinAt (fun s => W i s z) (Ico t₀ (t₀ + T)) t₀ := by
        intro i
        exact ContinuousWithinAt.comp (f := fun s => (s, z)) (x := t₀)
          (hWcont i (t₀, z) ⟨⟨le_rfl, htr⟩, trivial⟩)
          (continuousWithinAt_id.prodMk continuousWithinAt_const) (hmaps fun _ => z)
      exact tendsto_finsetSum _ fun i _ =>
        ((hWγ i).sub (hWz i)).smul continuousWithinAt_const
    · exact (hGd s ⟨hst, hs.2⟩).continuousAt.continuousWithinAt
  -- **Grönwall without a derivative at `t₀`**
  have hGz := RicciFlow.Analysis.eq_zero_of_norm_hasDerivAt_le_mul_norm hGc hGd hGb hG0
  refine ⟨T, hT, fun s hs1 hs2 => ?_⟩
  have hsI : s ∈ Ico t₀ (t₀ + T) := ⟨hs1, hs2⟩
  obtain ⟨hγsrc, -, -, -⟩ := hsT s hsI
  have h := hGlow s hsI
  rw [hGz s hsI, norm_zero, mul_zero] at h
  exact e.injOn hγsrc (mem_extChartAt_source z) (sub_eq_zero.1 (norm_le_zero_iff.1 h))

end Bamler.MetricFlow

end
