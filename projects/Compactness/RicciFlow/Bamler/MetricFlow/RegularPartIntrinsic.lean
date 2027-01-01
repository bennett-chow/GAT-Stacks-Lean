/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularSliceDistance
import RicciFlow.Bamler.MetricFlow.Intrinsic
import RicciFlow.Bamler.MetricFlow.CenterConvergence
import RicciFlow.Bamler.MetricFlow.LeftAccumulationTime
import RicciFlow.Bamler.MetricFlow.RestrictionTopology

/-!
# Proposition 9.17: `d_t` versus `d_{g_t}` on the regular part

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Proposition 9.17 (`Prop_RR_intrinsic`; arXiv Lemma `Lem_dt_leq_dgt` is (a)). Here `d_{g_t}` is
`regularSliceEDist` (module `RegularSliceDistance`, defined from regular charts without
Theorem 9.12(a)), and `d_t` is the slice distance `edist`.

## What is proved

- **(a)** `edist_le_regularSliceEDist` (module `RegularSliceDistance`): `d_t ≤ d_{g_t}`, as
  printed, for every metric flow and every time.
- **The intrinsic-time step** `regularSliceEDist_eq_edist_of_isIntrinsicAt`: at a time `t` at
  which `X` is intrinsic (`(X_t, d_t)` is a length space), if the `d_{g_t}`-ball
  `B_{g_t}(x, R)` around a point `x ∈ R_t` lies in a compact `K ⊆ R_t`, then every `y` with
  `d_t(x, y) < R` lies in `K` and `d_{g_t}(x, y) = d_t(x, y)`. A near-shortest `d_t`-path from
  `x` to `y` is cut, by a Lebesgue number of the cover of `K` by the neighbourhoods of
  Theorem 9.12(b) and uniform continuity, into steps along which `d_{g_t} = d_t`; induction
  along the steps keeps the path in `K`. This is the step "since `X` is intrinsic at time
  `t*_i`, … `d_{g_{t*_i}}(x*_{1,i}, x*_{2,i}) = d_{t*_i}(x*_{1,i}, x*_{2,i})`" of the proof of
  (b), and it is the paper's remark before Proposition 9.17 that (b) and (c) are trivial at
  intrinsic times. In particular:
- **(c) at intrinsic times** `regularSliceEDist_lt_iff_of_isIntrinsicAt`: if `X` is intrinsic at
  `t` and `B_{g_t}(x, r)` is relatively compact in `R_t`, then `B_{g_t}(x, r) = B(x, r)` and
  `d_{g_t} = d_t` on it.
- **(b), corrected** `IsAlmostAlwaysIntrinsic.regularSliceEDist_eq_edist`: for an `H`-concentrated,
  almost always intrinsic flow over a left-open interval, the paper's proof is carried out:
  intrinsic times `t*_i ↗ t` (`exists_seq_isIntrinsicAt_tendsto`, from the null exceptional
  set), `H`-centers `x*_{j,i} → x_j` (`tendsto_of_isHCenter`, Proposition 3.34(g)), the `W₁`
  triangle estimate `d_{t*_i}(x*_{1,i}, x*_{2,i}) ≤ d_t(x₁, x₂) + 2 √(H (t - t*_i))`
  (`edist_le_edist_add_of_isHCenter`), the intrinsic-time step, and (a). The two hypotheses
  are the corrected forms described below.
- **From the printed limit hypothesis to the corrected one**
  (`lowerSemicontinuity_of_chart_worldlines`): the `liminf` half of the printed hypothesis,
  read along chart worldlines `s ↦ φ_{j,s}(a_j)`, implies the corrected hypothesis `hlsc`, given
  the continuity of the chart distances `d_{g'_{j,s}}(a_j, ·)` at `(t, a_j)` from the past along
  the times `s` of the chart (a standard property of smooth families of metrics, kept as a
  visible hypothesis). `lowerSemicontinuity_of_chart_worldlines_of_nhdsLE` is the same result
  with continuity over all real `s ≤ t`, a stronger hypothesis.
- **Paths in `R_t` are no shorter than `d_{g_t}`** (`regularSliceEDist_le_eLength_of_range`, from
  the review R-917): at a left-accumulation time, every path in `R_t` has `d_t`-length at least
  the `d_{g_t}`-distance of its endpoints. No compactness hypothesis is needed: the range of the
  path is compact.

## Fidelity findings for (b)

Findings 1–3 are numbered as in the evidence plan (`the project notes`, with its 2026-10-31 erratum)
and the review R-917. Findings 4 and 5 of the plan concern the proof of (a) and the journal
numbering of `Lem_dt_leq_dgt` (module `RegularSliceDistance`).

1. **The printed compactness hypothesis is vacuous in the relevant case.** The printed
   hypothesis asks for a compact `K ⊆ R_t` containing every path in `R_t` of Riemannian length
   `≤ d_t(x₁, x₂)` between `x₁` and `x₂`. Every such path has length `≥ d_{g_t}(x₁, x₂)` (the
   Riemannian length by the definition of a length metric; the `d_t`-length, at
   left-accumulation times, by `regularSliceEDist_le_eLength_of_range`), so if
   `d_t(x₁, x₂) < d_{g_t}(x₁, x₂)` — exactly the case the conclusion must exclude — there are no
   such paths, and `K = {x₁}` satisfies the hypothesis
   (`forall_range_subset_of_edist_lt_regularSliceEDist`, for any notion of length dominating
   `d_{g_t}`; `exists_isCompact_forall_range_subset_of_edist_lt_regularSliceEDist`, for the
   `d_t`-length). Hence the printed (b), for `x₁, x₂ ∈ R_t`, says no more than "the limit
   hypothesis implies `d_{g_t} = d_t`". The printed hypothesis cannot support the
   *intrinsic-time step* of the proof ("since `X` is intrinsic at time `t*_i`, …
   `d_{g_{t*_i}}(x*_{1,i}, x*_{2,i}) = d_{t*_i}(x*_{1,i}, x*_{2,i})`"); the needed form is the
   ball form (finding 2). The openness step is not where the proof breaks: in the bad case the
   `liminf` half of the limit hypothesis, transferred to `H`-centers (finding 3), gives
   `d_{g_{t*_i}}(x*_{1,i}, x*_{2,i}) > d_t(x₁, x₂) + ε` for large `i` and small `ε > 0`, so the
   output of the openness step (a compact `K_i ⊆ R_{t*_i}` containing every path in `R_{t*_i}`
   of length `≤ d_t(x₁, x₂) + ε` between `x*_{1,i}` and `x*_{2,i}`) also holds vacuously, with
   `K_i = {x*_{1,i}}`. A margin `ε > 0` in the between-form hypothesis at time `t` would not
   help either: it is vacuous as soon as `d_{g_t}(x₁, x₂) > d_t(x₁, x₂) + ε`. In the ball form
   the margin is automatic: if `B_{g_t}(x₁, L)` is relatively compact in `R_t`, then so is
   `B_{g_t}(x₁, L + η)` for some `η > 0`, because a compact subset of `R_t` has a compact
   `η`-neighbourhood (`exists_pos_regularBall_add_subset` in `RegularPartIntrinsicK`, IC-130,
   proved without Theorem 9.12(a)). So the printed (b) is mis-stated, and its proof does not
   prove it; but it is **not shown false**, and
   no counterexample is known.
2. **The compactness hypothesis must constrain paths from `x₁`, not only paths between `x₁` and
   `x₂`.** At an intrinsic time, a near-shortest `d_t`-path from `x₁` to `x₂` may leave `R_t`;
   to rule this out one controls its initial pieces, which are paths in `R_t` starting at `x₁`
   but not ending at `x₂`. A compactness condition on paths between `x₁` and `x₂` does not
   control them: in a length space, a singular point through which `d_t` shortcuts a long
   `R_t`-detour is compatible with it (whether an `H`-concentrated metric flow can have such a
   slice is not decided here; the printed argument does not exclude it). The correction used
   here is the ball form: `B_{g_s}(y, R)` lies in a compact subset of `R_s`, which is also the
   hypothesis of (c).
3. **The limit hypothesis is applied to `H`-centers, not to worldlines.** The proof uses
   `d_{g_{t*_i}}(x*_{1,i}, x*_{2,i}) → d_{g_t}(x₁, x₂)`, while the hypothesis is about
   `x_j(t')`. The step is justified, but by an unstated argument: `x*_{j,i}` and `x_j(t*_i)`
   both converge to `x_j` inside one chart, so by the triangle inequality and the continuity of
   the chart distances `d_{g'_s}` in `(s, y)` their `d_{g_{t*_i}}`-distances tend to `0`. Only
   the `liminf` half is used. The correction used here (`hlsc`) is the hypothesis phrased with
   points converging in the natural topology: for every `δ > 0`, `d_{g_t}(x₁, x₂) ≤
   d_{g_s}(y₁, y₂) + δ` for all `s < t` and `y_j ∈ X_s` in suitable neighbourhoods of `x_j`.
   It does not mention worldlines, which without Theorem 9.12(a) exist only chart-wise. The
   unstated argument is `lowerSemicontinuity_of_chart_worldlines`, with the continuity of the
   chart distances as a hypothesis; IC-130 proves that continuity
   (`RegularChart.eventually_riemannianEDistOf_metric_lt`), and
   `lowerSemicontinuity_of_worldlines` (module `RegularPartIntrinsicK`) drops it.

## Further remarks on (b)

- **The openness argument** gives the hypothesis at earlier times `hcpt`: there are a
  neighbourhood `U` of `x₁` in the natural topology and `ε > 0` such that for every intrinsic
  time `s < t` and every `y ∈ X_s ∩ U`, the ball `B_{g_s}(y, d_t(x₁, x₂) + ε)` lies in a
  compact subset of `R_s`. It is formalized in `RegularPartIntrinsicK` (IC-130) as
  `exists_mem_nhds_regularBall_subset`, which derives `hcpt` from the ball form at time `t`
  (with the margin `exists_pos_regularBall_add_subset`) by flowing compact subsets of `R_t`
  backwards in a chart; its only flow input is `TransitionsTimeIndependent` (P for
  `H`-concentrated flows, IC-31), where the paper uses the time vector field `∂_t`. This file
  keeps `hcpt` as a hypothesis of `IsAlmostAlwaysIntrinsic.regularSliceEDist_eq_edist`, the
  engine of the no-K form `…_of_worldlines` (review R-917K); the remark `…_of_regularBall` is
  proved from the margin and (c) (`regularBallsAgree_of_isHConcentrated`), not through it.
- `x₂ ∈ R_t` is not needed as a hypothesis: the conclusion `d_{g_t}(x₁, x₂) = d_t(x₁, x₂) < ∞`
  forces it (`mem_regularPart_of_regularSliceEDist_ne_top`).

## Formerly open

- The openness argument of (b) (the remark on `hcpt` above): closed in IC-130 by
  `exists_mem_nhds_regularBall_subset` (module `RegularPartIntrinsicK`), given
  `TransitionsTimeIndependent` (Claim 9.12.1; P for `H`-concentrated flows, IC-31) in place of
  `∂_t`.
- The continuity of chart distances `d_{g'_s}(a, b) → 0` as `(s, b) → (t, a)` with `s ≤ t` a
  time of the chart, assumed in `lowerSemicontinuity_of_chart_worldlines` (finding 3): closed in
  IC-130 by `RegularChart.eventually_riemannianEDistOf_metric_lt`.

**(c)** at non-intrinsic times, once listed here as open, is not proved in this file: the paper's
proof uses Lemma 9.19 (`Lem_HK_regular_weak`), the heat-kernel barrier of Bamler's heat kernel
paper and Cheeger–Gromov cutoffs. It is proved by a flow-back route that does not use Lemma 9.19:
`regularBallsAgree_of_localInitialRegularity` (module `RegularPartIntrinsicBall`, IC-25) and,
with `LocalInitialRegularity` discharged, `regularBallsAgree_of_isHConcentrated` (module
`RegularPartUnconditional`, IC-31) for every `H`-concentrated, almost always intrinsic metric
flow over a left-open interval.
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure Set Filter Topology
open DifferentialGeometry
open scoped ENNReal NNReal Manifold

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

section IntrinsicTime

/-- **The partition argument behind `regularSliceEDist_le_eLength` and
`regularSliceEDist_le_eLength_of_range`.** At a left-accumulation time, along a path `γ` from
`x ∈ R_t` such that every point `γ s` with `d_{g_t}(x, γ s) ≤ length γ` lies in a compact
`K ⊆ R_t`, `d_{g_t}(x, y)` is at most the `d_t`-length of `γ`. A Lebesgue number of the cover of
`K` by the neighbourhoods of Theorem 9.12(b) and uniform continuity cut `γ` into steps along
which `d_{g_t} = d_t`; induction along the steps keeps the partition points in `K`. -/
private theorem regularSliceEDist_le_eLength_of_forall_mem {t : I}
    (ht : IsLeftAccumulationTime I t) {x y : F.Slice t}
    (hx : (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart) {K : Set (F.Slice t)} (hK : IsCompact K)
    (hKR : ∀ z ∈ K, (⟨t, z⟩ : F.SpaceTime) ∈ F.regularPart) (γ : Path x y)
    (hγK : ∀ s, F.regularSliceEDist t x (γ s) ≤ γ.eLength → γ s ∈ K) :
    F.regularSliceEDist t x y ≤ γ.eLength := by
  -- neighbourhoods of the points of `K` on which `d_{g_t} = d_t`
  have hV : ∀ z : K, ∃ V : Set (F.Slice t), IsOpen V ∧ (z : F.Slice t) ∈ V ∧
      ∀ a ∈ V, ∀ b ∈ V, F.regularSliceEDist t a b = edist a b := fun z => by
    obtain ⟨V, hVo, hzV, -, hVeq⟩ := F.exists_isOpen_regularSliceEDist_eq (hKR z z.2) ht
    exact ⟨V, hVo, hzV, hVeq⟩
  choose V hVo hzV hVeq using hV
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK hVo
    fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hzV ⟨z, hz⟩⟩
  -- uniform continuity of the path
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
  -- induction along the partition
  have key : ∀ k, F.regularSliceEDist t x (γ.extend (u k)) ≤ S k := by
    intro k
    induction k with
    | zero =>
      rw [hu0, γ.extend_zero, F.regularSliceEDist_self hx]
      exact bot_le
    | succ k ih =>
      have hzK : γ.extend (u k) ∈ K := by
        rw [γ.extend_apply (huI k)] at ih ⊢
        exact hγK _ (ih.trans (hSle k))
      obtain ⟨w, hw⟩ := hleb _ hzK
      have h1 : γ.extend (u k) ∈ V w := hw (Metric.mem_ball_self hδ)
      have h2 : γ.extend (u (k + 1)) ∈ V w := hw (by
        rw [Metric.mem_ball, dist_comm]
        exact hstep k)
      calc F.regularSliceEDist t x (γ.extend (u (k + 1)))
          ≤ F.regularSliceEDist t x (γ.extend (u k)) +
              F.regularSliceEDist t (γ.extend (u k)) (γ.extend (u (k + 1))) :=
            F.regularSliceEDist_triangle _ _ _
        _ ≤ S k + edist (γ.extend (u (k + 1))) (γ.extend (u k)) := by
            rw [hVeq w _ h1 _ h2, edist_comm]
            exact add_le_add ih le_rfl
        _ = S (k + 1) := (Finset.sum_range_succ _ k).symm
  have hN' := key N
  rw [huN, γ.extend_one] at hN'
  exact hN'.trans (hSle N)

/-- **Along a path of `d_t`-length `< R` from a point `x ∈ R_t` whose `d_{g_t}`-ball of radius
`R` lies in a compact `K ⊆ R_t`, `d_{g_t}(x, ·)` is at most the length.** -/
theorem regularSliceEDist_le_eLength {t : I} (ht : IsLeftAccumulationTime I t)
    {x y : F.Slice t} (hx : (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart) {R : ℝ≥0∞}
    {K : Set (F.Slice t)} (hK : IsCompact K)
    (hKR : ∀ z ∈ K, (⟨t, z⟩ : F.SpaceTime) ∈ F.regularPart)
    (hball : ∀ z, F.regularSliceEDist t x z < R → z ∈ K) (γ : Path x y) (hγ : γ.eLength < R) :
    F.regularSliceEDist t x y ≤ γ.eLength :=
  regularSliceEDist_le_eLength_of_forall_mem ht hx hK hKR γ fun _ hs => hball _ (hs.trans_lt hγ)

/-- **Paths in `R_t` are no shorter than `d_{g_t}`** (from the review R-917 of IC-16). At a
left-accumulation time `t` (every time, when `I` is left-open), every path `γ` in `R_t` from `x`
to `y` has `d_t`-length at least `d_{g_t}(x, y)`. No compactness hypothesis is needed: the range
of `γ` is a compact subset of `R_t`, so the partition argument applies with `K = range γ`. This
is the content of fidelity finding 1 for the `d_t`-length. -/
theorem regularSliceEDist_le_eLength_of_range {t : I} (ht : IsLeftAccumulationTime I t)
    {x y : F.Slice t} (γ : Path x y) (hR : ∀ s, (⟨t, γ s⟩ : F.SpaceTime) ∈ F.regularPart) :
    F.regularSliceEDist t x y ≤ γ.eLength :=
  regularSliceEDist_le_eLength_of_forall_mem ht (by simpa using hR 0)
    (isCompact_range γ.continuous) (by rintro _ ⟨s, rfl⟩; exact hR s) γ
    fun s _ => mem_range_self s

/-- **The intrinsic-time step of Proposition 9.17(b), and Proposition 9.17(c) at intrinsic
times.** Let `X` be intrinsic at a left-accumulation time `t` (every time, when `I` is
left-open), `x ∈ R_t`, and suppose the ball `B_{g_t}(x, R) = {z | d_{g_t}(x, z) < R}` lies in a
compact `K ⊆ R_t`. Then every `y` with `d_t(x, y) < R` lies in `K`, and
`d_{g_t}(x, y) = d_t(x, y)`. -/
theorem regularSliceEDist_eq_edist_of_isIntrinsicAt {t : I} (ht : IsLeftAccumulationTime I t)
    (hint : F.IsIntrinsicAt t) {x y : F.Slice t} (hx : (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart)
    {R : ℝ≥0∞} {K : Set (F.Slice t)} (hK : IsCompact K)
    (hKR : ∀ z ∈ K, (⟨t, z⟩ : F.SpaceTime) ∈ F.regularPart)
    (hball : ∀ z, F.regularSliceEDist t x z < R → z ∈ K) (hxy : edist x y < R) :
    y ∈ K ∧ F.regularSliceEDist t x y = edist x y := by
  have hle : ∀ r, edist x y < r → r ≤ R → F.regularSliceEDist t x y < r := by
    intro r hr hrR
    obtain ⟨γ, hγ⟩ := IsLengthSpace.exists_eLength_lt hint hr
    exact (F.regularSliceEDist_le_eLength ht hx hK hKR hball γ (hγ.trans_le hrR)).trans_lt hγ
  refine ⟨hball y (hle R hxy le_rfl), le_antisymm ?_ (F.edist_le_regularSliceEDist x y)⟩
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  exact (hle (min r R) (lt_min hr hxy) (min_le_right _ _)).le.trans (min_le_left _ _)

/-- **Proposition 9.17(c) at intrinsic times.** If `X` is intrinsic at a left-accumulation time
`t`, `x ∈ R_t`, and the ball `B_{g_t}(x, r)` lies in a compact subset of `R_t` (is relatively
compact in `R_t`), then `B_{g_t}(x, r) = B(x, r)`, and `d_{g_t}(x, y) = d_t(x, y)` on
`B(x, r)`. -/
theorem regularSliceEDist_lt_iff_of_isIntrinsicAt {t : I} (ht : IsLeftAccumulationTime I t)
    (hint : F.IsIntrinsicAt t) {x : F.Slice t} (hx : (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart)
    {r : ℝ≥0∞} {K : Set (F.Slice t)} (hK : IsCompact K)
    (hKR : ∀ z ∈ K, (⟨t, z⟩ : F.SpaceTime) ∈ F.regularPart)
    (hball : ∀ z, F.regularSliceEDist t x z < r → z ∈ K) (y : F.Slice t) :
    (F.regularSliceEDist t x y < r ↔ edist x y < r) ∧
      (edist x y < r → F.regularSliceEDist t x y = edist x y) := by
  have h := fun hxy : edist x y < r =>
    F.regularSliceEDist_eq_edist_of_isIntrinsicAt ht hint hx hK hKR hball hxy
  refine ⟨⟨fun hg => (F.edist_le_regularSliceEDist x y).trans_lt hg, fun hxy => ?_⟩,
    fun hxy => (h hxy).2⟩
  rw [(h hxy).2]
  exact hxy

end IntrinsicTime

section Ingredients

/-- **Intrinsic times arbitrarily close below `t`** (the first step of the proof of
Proposition 9.17(b), "using Theorem 8.2 we can find times `t*_i ↗ t` at which `X` is
intrinsic"): if `X` is almost always intrinsic over an interval `I` and `t` has an earlier time
in `I`, then every `(t - ε, t)` contains a time at which `X` is intrinsic. The non-intrinsic
times form a null set, while `(t - ε, t) ∩ I` contains a nondegenerate interval. -/
theorem IsAlmostAlwaysIntrinsic.exists_isIntrinsicAt_mem_Ioo (hai : F.IsAlmostAlwaysIntrinsic)
    (hI : I.OrdConnected) {t : I} (hl : ∃ s ∈ I, s < (t : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : I, (t : ℝ) - ε < s ∧ (s : ℝ) < t ∧ F.IsIntrinsicAt s := by
  obtain ⟨s₀, hs₀, hs₀t⟩ := hl
  set a := max s₀ ((t : ℝ) - ε) with ha
  have hat : a < t := max_lt hs₀t (by linarith)
  have hsub : Ioo a (t : ℝ) ⊆ I := fun r hr =>
    hI.out hs₀ t.2 ⟨(le_max_left _ _).trans hr.1.le, hr.2.le⟩
  have hpos : volume (Ioo a (t : ℝ)) ≠ 0 := by
    rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  by_contra hcon
  refine hpos (measure_mono_null (fun r hr => ?_) hai)
  exact ⟨⟨r, hsub hr⟩, fun h => hcon ⟨⟨r, hsub hr⟩,
    lt_of_le_of_lt (le_max_right _ _) hr.1, hr.2, h⟩, rfl⟩

/-- **A sequence of intrinsic times `t*_i ↗ t`**, for an almost always intrinsic flow over an
interval and a time `t` with an earlier time. -/
theorem IsAlmostAlwaysIntrinsic.exists_seq_isIntrinsicAt_tendsto
    (hai : F.IsAlmostAlwaysIntrinsic) (hI : I.OrdConnected) {t : I} (hl : ∃ s ∈ I, s < (t : ℝ)) :
    ∃ s : ℕ → I, (∀ n, (s n : ℝ) < t) ∧ (∀ n, F.IsIntrinsicAt (s n)) ∧
      Tendsto (fun n => (s n : ℝ)) atTop (𝓝 t) := by
  choose s hs₁ hs₂ hs₃ using fun n : ℕ =>
    hai.exists_isIntrinsicAt_mem_Ioo hI hl (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  refine ⟨s, hs₂, hs₃, ?_⟩
  have hlow : Tendsto (fun n : ℕ => (t : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n => (hs₁ n).le) fun n => (hs₂ n).le

/-- **The `W₁` triangle estimate for `H`-centers** (the first display of the proof of
Proposition 9.17(b)): if `z₁`, `z₂ ∈ X_s` are `H`-centers of `x₁`, `x₂ ∈ X_t`, then
`d_s(z₁, z₂) ≤ d_t(x₁, x₂) + 2 √(H (t - s))`. -/
theorem edist_le_edist_add_of_isHCenter {H : ℝ≥0} {s t : I} (hst : s ≤ t)
    {x₁ x₂ : F.Slice t} {z₁ z₂ : F.Slice s} (h₁ : F.IsHCenter H s t hst x₁ z₁)
    (h₂ : F.IsHCenter H s t hst x₂ z₂) :
    edist z₁ z₂ ≤
      edist x₁ x₂ + 2 * ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((t : ℝ) - (s : ℝ)))) := by
  have h := F.edist_le_of_isHCenter hst z₁ x₁ x₂ h₂
  have hw : wassersteinOnePrimal (F.kernelProbability s t hst x₁)
      (Measure.dirac z₁).toProbabilityMeasure ≤
        ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((t : ℝ) - (s : ℝ)))) := by
    rw [wassersteinOnePrimal_comm]
    exact F.wassersteinOnePrimal_le_of_isHCenter s t hst h₁
  calc edist z₁ z₂ ≤ _ := h
    _ ≤ ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((t : ℝ) - (s : ℝ)))) + edist x₁ x₂ +
          ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((t : ℝ) - (s : ℝ)))) := by gcongr
    _ = _ := by ring

/-- **Fidelity finding 1, abstract form: the compactness hypothesis of the printed
Proposition 9.17(b) is vacuous when `d_t(x₁, x₂) < d_{g_t}(x₁, x₂)`.** For any notion `L` of
length of paths from `x₁` to `x₂` dominating `d_{g_t}(x₁, x₂)` (as the Riemannian length of paths
in `R_t` does, `d_{g_t}` being the infimum of such lengths), every set `K` contains every path of
length `≤ d_t(x₁, x₂)`, because there is none. So the printed hypothesis holds with `K = {x₁}`
exactly in the case that the conclusion `d_{g_t}(x₁, x₂) = d_t(x₁, x₂)` must exclude. Here the
domination is assumed (`hL`); for the `d_t`-length of paths in `R_t` it is proved
(`regularSliceEDist_le_eLength_of_range`), see
`exists_isCompact_forall_range_subset_of_edist_lt_regularSliceEDist`. -/
theorem forall_range_subset_of_edist_lt_regularSliceEDist {t : I} {x₁ x₂ : F.Slice t}
    (L : Path x₁ x₂ → ℝ≥0∞) (hL : ∀ γ, F.regularSliceEDist t x₁ x₂ ≤ L γ)
    (hlt : edist x₁ x₂ < F.regularSliceEDist t x₁ x₂) (K : Set (F.Slice t)) (γ : Path x₁ x₂)
    (hγ : L γ ≤ edist x₁ x₂) : range γ ⊆ K :=
  absurd ((hL γ).trans hγ) (not_le.2 hlt)

/-- **Fidelity finding 1 for the `d_t`-length of paths in `R_t`.** At a left-accumulation time
`t`, if `x₁ ∈ R_t` and `d_t(x₁, x₂) < d_{g_t}(x₁, x₂)`, the compactness hypothesis of the printed
Proposition 9.17(b), with length read as the `d_t`-length (`Path.eLength`), holds with the
compact set `K = {x₁} ⊆ R_t`: no path in `R_t` from `x₁` to `x₂` has `d_t`-length
`≤ d_t(x₁, x₂)` (`regularSliceEDist_le_eLength_of_range`). This is the abstract form
`forall_range_subset_of_edist_lt_regularSliceEDist` with `L` the `d_t`-length on paths in `R_t`
and `⊤` on the other paths (after the review R-917 of IC-16). -/
theorem exists_isCompact_forall_range_subset_of_edist_lt_regularSliceEDist {t : I}
    (ht : IsLeftAccumulationTime I t) {x₁ x₂ : F.Slice t}
    (hx₁ : (⟨t, x₁⟩ : F.SpaceTime) ∈ F.regularPart)
    (hlt : edist x₁ x₂ < F.regularSliceEDist t x₁ x₂) :
    ∃ K : Set (F.Slice t), IsCompact K ∧ (∀ z ∈ K, (⟨t, z⟩ : F.SpaceTime) ∈ F.regularPart) ∧
      ∀ γ : Path x₁ x₂, (∀ s, (⟨t, γ s⟩ : F.SpaceTime) ∈ F.regularPart) →
        γ.eLength ≤ edist x₁ x₂ → range γ ⊆ K := by
  classical
  refine ⟨{x₁}, isCompact_singleton, fun z hz => (mem_singleton_iff.1 hz) ▸ hx₁,
    fun γ hR hγ => ?_⟩
  let L : Path x₁ x₂ → ℝ≥0∞ := fun σ =>
    if ∀ s, (⟨t, σ s⟩ : F.SpaceTime) ∈ F.regularPart then σ.eLength else ⊤
  have hL : ∀ σ, F.regularSliceEDist t x₁ x₂ ≤ L σ := fun σ => by
    dsimp only [L]
    split_ifs with h
    · exact regularSliceEDist_le_eLength_of_range ht σ h
    · exact le_top
  refine forall_range_subset_of_edist_lt_regularSliceEDist L hL hlt {x₁} γ ?_
  simpa [L, hR] using hγ

end Ingredients

section PartB

/-- **Journal Proposition 9.17(b), corrected.** Let `X` be an `H`-concentrated, almost always
intrinsic metric flow over a left-open interval `I`, `t ∈ I`, `x₁ ∈ R_t` and `x₂ ∈ X_t`. Assume
- (`hlsc`, the limit hypothesis, corrected) lower semicontinuity of `d_g` from the past at
  `(x₁, x₂)` along points converging in the natural topology: for every `δ > 0` there are
  neighbourhoods `U₁ ∋ x₁`, `U₂ ∋ x₂` with `d_{g_t}(x₁, x₂) ≤ d_{g_s}(y₁, y₂) + δ` for all
  `s < t` and `y_j ∈ X_s ∩ U_j`;
- (`hcpt`, the output of the paper's openness argument, in ball form) a neighbourhood `U ∋ x₁`
  and `ε > 0` such that for every intrinsic time `s < t` and `y ∈ X_s ∩ U`, the ball
  `B_{g_s}(y, d_t(x₁, x₂) + ε)` lies in a compact subset of `R_s`.

Then `d_{g_t}(x₁, x₂) = d_t(x₁, x₂)` (in particular `x₂ ∈ R_t`). The proof is the paper's:
intrinsic times `t*_i ↗ t`, `H`-centers `x*_{j,i} → x_j`, the estimate
`d_{t*_i}(x*_{1,i}, x*_{2,i}) ≤ d_t(x₁, x₂) + 2 √(H (t - t*_i))`, the intrinsic-time step
`d_{g_{t*_i}}(x*_{1,i}, x*_{2,i}) = d_{t*_i}(x*_{1,i}, x*_{2,i})`, `hlsc`, and (a). See the
module docstring for why the printed hypotheses are replaced. Both hypotheses are discharged in
`RegularPartIntrinsicK` (IC-130): the no-K forms are
`IsAlmostAlwaysIntrinsic.regularSliceEDist_eq_edist_of_worldlines` and the stronger
`IsAlmostAlwaysIntrinsic.regularSliceEDist_eq_edist_of_regularBall`. -/
theorem IsAlmostAlwaysIntrinsic.regularSliceEDist_eq_edist {H : ℝ≥0}
    (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic) (hI : I.OrdConnected)
    (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s) {t : I} {x₁ x₂ : F.Slice t}
    (hx₁ : (⟨t, x₁⟩ : F.SpaceTime) ∈ F.regularPart)
    (hlsc : ∀ δ : ℝ≥0∞, 0 < δ → ∃ U₁ ∈ 𝓝 (⟨t, x₁⟩ : F.SpaceTime),
      ∃ U₂ ∈ 𝓝 (⟨t, x₂⟩ : F.SpaceTime), ∀ s : I, s < t → ∀ y₁ y₂ : F.Slice s,
        (⟨s, y₁⟩ : F.SpaceTime) ∈ U₁ → (⟨s, y₂⟩ : F.SpaceTime) ∈ U₂ →
          F.regularSliceEDist t x₁ x₂ ≤ F.regularSliceEDist s y₁ y₂ + δ)
    (hcpt : ∃ U ∈ 𝓝 (⟨t, x₁⟩ : F.SpaceTime), ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ s : I, s < t →
      F.IsIntrinsicAt s → ∀ y : F.Slice s, (⟨s, y⟩ : F.SpaceTime) ∈ U →
        ∃ K : Set (F.Slice s), IsCompact K ∧
          (∀ z ∈ K, (⟨s, z⟩ : F.SpaceTime) ∈ F.regularPart) ∧
          ∀ z, F.regularSliceEDist s y z < edist x₁ x₂ + ε → z ∈ K) :
    F.regularSliceEDist t x₁ x₂ = edist x₁ x₂ := by
  refine le_antisymm ?_ (F.edist_le_regularSliceEDist x₁ x₂)
  obtain ⟨U, hU, ε, hε, hK⟩ := hcpt
  obtain ⟨s, hst, hsint, hslim⟩ := hai.exists_seq_isIntrinsicAt_tendsto hI (hIl t t.2)
  have hle : ∀ n, s n ≤ t := fun n => (hst n).le
  choose z₁ hz₁ using fun n => F.exists_isHCenter hH (s n) t (hle n) x₁
  choose z₂ hz₂ using fun n => F.exists_isHCenter hH (s n) t (hle n) x₂
  have hT₁ : Tendsto (fun n => (⟨s n, z₁ n⟩ : F.SpaceTime)) atTop (𝓝 ⟨t, x₁⟩) :=
    F.tendsto_of_isHCenter (fun n => ⟨s n, z₁ n⟩) atTop ⟨t, x₁⟩ H hle hslim hz₁
  have hT₂ : Tendsto (fun n => (⟨s n, z₂ n⟩ : F.SpaceTime)) atTop (𝓝 ⟨t, x₂⟩) :=
    F.tendsto_of_isHCenter (fun n => ⟨s n, z₂ n⟩) atTop ⟨t, x₂⟩ H hle hslim hz₂
  have hc : Tendsto (fun n => 2 * ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((t : ℝ) - s n))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Real.sqrt ((H : ℝ) * ((t : ℝ) - s n))) atTop (𝓝 0) := by
      have h0 := ((tendsto_const_nhds (x := (t : ℝ))).sub hslim).const_mul (H : ℝ) |>.sqrt
      simpa using h0
    have h2 := ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_zero] at h2
    simpa using ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofNat_ne_top)
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hη2 : (0 : ℝ≥0∞) < (η : ℝ≥0∞) / 2 :=
    ENNReal.half_pos (by exact_mod_cast hη.ne')
  obtain ⟨U₁, hU₁, U₂, hU₂, hlsc'⟩ := hlsc _ hη2
  have hev : ∀ᶠ n in atTop, ((⟨s n, z₁ n⟩ : F.SpaceTime) ∈ U ∩ U₁ ∩ F.regularPart) ∧
      (⟨s n, z₂ n⟩ : F.SpaceTime) ∈ U₂ ∧
      2 * ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((t : ℝ) - s n))) < min ε ((η : ℝ≥0∞) / 2) :=
    (hT₁.eventually_mem (inter_mem (inter_mem hU hU₁)
      ((isOpen_regularPart F).mem_nhds hx₁))).and
      ((hT₂.eventually_mem hU₂).and (hc.eventually (gt_mem_nhds (lt_min hε hη2))))
  obtain ⟨n, hn₁, hn₂, hn₃⟩ := hev.exists
  obtain ⟨K, hKc, hKR, hball⟩ := hK (s n) (hst n) (hsint n) (z₁ n) hn₁.1.1
  have hd := F.edist_le_edist_add_of_isHCenter (hle n) (hz₁ n) (hz₂ n)
  have hlt : edist (z₁ n) (z₂ n) < edist x₁ x₂ + ε :=
    hd.trans_lt (ENNReal.add_lt_add_left (edist_ne_top _ _) (hn₃.trans_le (min_le_left _ _)))
  have hacc : IsLeftAccumulationTime I (s n) := isLeftAccumulationTime_of_ordConnected hI (s n)
    (by obtain ⟨r, hr, hrs⟩ := hIl _ (s n).2; exact ⟨⟨r, hr⟩, hrs⟩)
  have heq :=
    (F.regularSliceEDist_eq_edist_of_isIntrinsicAt hacc (hsint n) hn₁.2 hKc hKR hball hlt).2
  calc F.regularSliceEDist t x₁ x₂
      ≤ F.regularSliceEDist (s n) (z₁ n) (z₂ n) + (η : ℝ≥0∞) / 2 :=
        hlsc' (s n) (hst n) _ _ hn₁.1.2 hn₂
    _ = edist (z₁ n) (z₂ n) + (η : ℝ≥0∞) / 2 := by rw [heq]
    _ ≤ edist x₁ x₂ + 2 * ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((t : ℝ) - s n))) +
          (η : ℝ≥0∞) / 2 := by gcongr
    _ ≤ edist x₁ x₂ + (η : ℝ≥0∞) / 2 + (η : ℝ≥0∞) / 2 := by
        gcongr
        exact (hn₃.trans_le (min_le_right _ _)).le
    _ = edist x₁ x₂ + η := by rw [add_assoc, ENNReal.add_halves]

end PartB

section Worldlines

/-- Near a point `φ_t(a)` of an admissible chart, points `y` at earlier times `s` are
`d_{g_s}`-close to the chart worldline point `φ_s(a)`, given the continuity of the chart distance
`d_{g'_s}(a, ·)` at `(t, a)` from the past, along the times `s` of the chart. -/
private theorem exists_mem_nhds_regularSliceEDist_worldline_lt {t : I} (φ : F.RegularChart)
    (ht : (t : ℝ) ∈ φ.openTimes) (a : φ.Carrier)
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ q in 𝓝[Iic (t : ℝ) ∩ φ.times] (t : ℝ) ×ˢ 𝓝 a,
      riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric q.1) a q.2 < ε)
    {ε : ℝ≥0∞} (hε : 0 < ε) {τ : ℝ} (hτ : τ < t) :
    ∃ U ∈ 𝓝 (⟨t, φ.slice ⟨t, ht.1⟩ a⟩ : F.SpaceTime), ∀ s : I, s ≤ t → ∀ y : F.Slice s,
      (⟨s, y⟩ : F.SpaceTime) ∈ U →
        τ < s ∧ ∃ hs : (s : ℝ) ∈ φ.times, F.regularSliceEDist s (φ.slice ⟨s, hs⟩ a) y < ε := by
  obtain ⟨T, hT, V, hV, hTV⟩ := mem_prod_iff.1 (hc ε hε)
  rw [nhdsWithin_inter', mem_inf_principal] at hT
  obtain ⟨l, hl, hlT⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 hT
  set O : Set φ.times := {s | (s : ℝ) ∈ φ.openTimes ∧ max l τ < s} with hOdef
  have hO : IsOpen O :=
    φ.isOpen_preimage_openTimes.inter (isOpen_Ioi.preimage continuous_subtype_val)
  have htO : (⟨t, ht.1⟩ : φ.times) ∈ O := ⟨ht, max_lt hl hτ⟩
  have hmem : φ.toSpaceTime '' (interior V ×ˢ O) ∈ 𝓝 (φ.toSpaceTime (a, ⟨t, ht.1⟩)) :=
    φ.isOpenEmbedding_toSpaceTime.isOpenMap.image_mem_nhds
      (prod_mem_nhds (interior_mem_nhds.2 hV) (hO.mem_nhds htO))
  refine ⟨_, hmem, ?_⟩
  rintro s hst y ⟨⟨b, s'⟩, ⟨hb, hs'O⟩, hbs⟩
  have hs's : (s' : ℝ) = s := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hbs
  have hs : (s : ℝ) ∈ φ.times := hs's ▸ s'.2
  have hs'eq : s' = ⟨s, hs⟩ := Subtype.ext hs's
  subst hs'eq
  have hy : φ.slice ⟨s, hs⟩ b = y :=
    (φ.eq_slice_of_toSpaceTime_eq (p := (b, ⟨s, hs⟩)) (t := ⟨s, hs⟩) (y := y) hbs).2
  refine ⟨lt_of_le_of_lt (le_max_right _ _) hs'O.2, hs, ?_⟩
  rw [← hy]
  refine (F.regularSliceEDist_le_riemannianEDistOf φ hs'O.1 a b).trans_lt ?_
  exact hTV (mk_mem_prod (hlT ⟨lt_of_le_of_lt (le_max_left _ _) hs'O.2, hst⟩ hs)
    (interior_subset hb))

/-- **The printed limit hypothesis of Proposition 9.17(b), read along chart worldlines, implies the
corrected hypothesis `hlsc`.** Let `x_j = φ_{j,t}(a_j)` for regular charts `φ_j` admissible at `t`,
and read the worldline `x_j(t')` as `φ_{j,t'}(a_j)` (without Theorem 9.12(a) worldlines exist
only chart-wise). Assume
- (`hworld`, the `liminf` half of the printed hypothesis) for every `δ > 0`,
  `d_{g_t}(x₁, x₂) ≤ d_{g_s}(x₁(s), x₂(s)) + δ` for all `s < t` close to `t`;
- (`hc₁`, `hc₂`) the chart distances `d_{g'_{j,s}}(a_j, b)` tend to `0` as `(s, b) → (t, a_j)`
  with `s ≤ t` a time of `φ_j` (the filter `𝓝[Iic t ∩ I'_j] t`; off its time interval `I'_j`
  the metric `g'_{j,s}` of the chart is unconstrained). This is a standard property of smooth
  families of metrics (uniform comparison with `g'_{j,t}` on a compact neighbourhood of `a_j`).
  It is kept as a hypothesis here; IC-130 proves it
  (`RegularChart.eventually_riemannianEDistOf_metric_lt`, module `RegularPartIntrinsicK`), and
  `lowerSemicontinuity_of_worldlines` there drops `hc₁`, `hc₂`. The version with `𝓝[≤] t`, a
  stronger hypothesis, is `lowerSemicontinuity_of_chart_worldlines_of_nhdsLE`.

Then for every `δ > 0` there are neighbourhoods `U_j ∋ x_j` in the natural topology with
`d_{g_t}(x₁, x₂) ≤ d_{g_s}(y₁, y₂) + δ` for all `s < t` and `y_j ∈ X_s ∩ U_j`: the triangle
inequality with the chart bound `d_{g_s}(φ_{j,s}(a_j), φ_{j,s}(b)) ≤ d_{g'_{j,s}}(a_j, b)`. This
is the step of the paper's proof that applies the hypothesis to `H`-centers. -/
theorem lowerSemicontinuity_of_chart_worldlines {t : I} (φ₁ φ₂ : F.RegularChart)
    (ht₁ : (t : ℝ) ∈ φ₁.openTimes) (ht₂ : (t : ℝ) ∈ φ₂.openTimes) (a₁ : φ₁.Carrier)
    (a₂ : φ₂.Carrier)
    (hc₁ : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ q in 𝓝[Iic (t : ℝ) ∩ φ₁.times] (t : ℝ) ×ˢ 𝓝 a₁,
      riemannianEDistOf (I := 𝓡 φ₁.dim) (φ₁.metric q.1) a₁ q.2 < ε)
    (hc₂ : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ q in 𝓝[Iic (t : ℝ) ∩ φ₂.times] (t : ℝ) ×ˢ 𝓝 a₂,
      riemannianEDistOf (I := 𝓡 φ₂.dim) (φ₂.metric q.1) a₂ q.2 < ε)
    (hworld : ∀ δ : ℝ≥0∞, 0 < δ → ∃ τ < (t : ℝ), ∀ s : I, τ < s → s < t →
      ∀ (hs₁ : (s : ℝ) ∈ φ₁.times) (hs₂ : (s : ℝ) ∈ φ₂.times),
        F.regularSliceEDist t (φ₁.slice ⟨t, ht₁.1⟩ a₁) (φ₂.slice ⟨t, ht₂.1⟩ a₂) ≤
          F.regularSliceEDist s (φ₁.slice ⟨s, hs₁⟩ a₁) (φ₂.slice ⟨s, hs₂⟩ a₂) + δ)
    (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∃ U₁ ∈ 𝓝 (⟨t, φ₁.slice ⟨t, ht₁.1⟩ a₁⟩ : F.SpaceTime),
      ∃ U₂ ∈ 𝓝 (⟨t, φ₂.slice ⟨t, ht₂.1⟩ a₂⟩ : F.SpaceTime), ∀ s : I, s < t →
        ∀ y₁ y₂ : F.Slice s, (⟨s, y₁⟩ : F.SpaceTime) ∈ U₁ → (⟨s, y₂⟩ : F.SpaceTime) ∈ U₂ →
          F.regularSliceEDist t (φ₁.slice ⟨t, ht₁.1⟩ a₁) (φ₂.slice ⟨t, ht₂.1⟩ a₂) ≤
            F.regularSliceEDist s y₁ y₂ + δ := by
  have hδ3 : 0 < δ / 3 := ENNReal.div_pos_iff.2 ⟨hδ.ne', ENNReal.ofNat_ne_top⟩
  obtain ⟨τ, hτ, hw⟩ := hworld (δ / 3) hδ3
  obtain ⟨U₁, hU₁, h₁⟩ := exists_mem_nhds_regularSliceEDist_worldline_lt φ₁ ht₁ a₁ hc₁ hδ3 hτ
  obtain ⟨U₂, hU₂, h₂⟩ := exists_mem_nhds_regularSliceEDist_worldline_lt φ₂ ht₂ a₂ hc₂ hδ3 hτ
  refine ⟨U₁, hU₁, U₂, hU₂, fun s hst y₁ y₂ hy₁ hy₂ => ?_⟩
  obtain ⟨hτs, hs₁, hd₁⟩ := h₁ s hst.le y₁ hy₁
  obtain ⟨-, hs₂, hd₂⟩ := h₂ s hst.le y₂ hy₂
  calc F.regularSliceEDist t (φ₁.slice ⟨t, ht₁.1⟩ a₁) (φ₂.slice ⟨t, ht₂.1⟩ a₂)
      ≤ F.regularSliceEDist s (φ₁.slice ⟨s, hs₁⟩ a₁) (φ₂.slice ⟨s, hs₂⟩ a₂) + δ / 3 :=
        hw s hτs hst hs₁ hs₂
    _ ≤ (F.regularSliceEDist s (φ₁.slice ⟨s, hs₁⟩ a₁) y₁ + F.regularSliceEDist s y₁ y₂ +
          F.regularSliceEDist s y₂ (φ₂.slice ⟨s, hs₂⟩ a₂)) + δ / 3 := by
        gcongr
        exact (F.regularSliceEDist_triangle _ y₂ _).trans
          (add_le_add (F.regularSliceEDist_triangle _ y₁ _) le_rfl)
    _ ≤ (δ / 3 + F.regularSliceEDist s y₁ y₂ + δ / 3) + δ / 3 := by
        rw [F.regularSliceEDist_comm y₂]
        exact add_le_add (add_le_add (add_le_add hd₁.le le_rfl) hd₂.le) le_rfl
    _ = F.regularSliceEDist s y₁ y₂ + (δ / 3 + δ / 3 + δ / 3) := by ring
    _ = F.regularSliceEDist s y₁ y₂ + δ := by rw [ENNReal.add_thirds]

/-- **`lowerSemicontinuity_of_chart_worldlines` with continuity over all earlier real times.**
Here `hc₁`, `hc₂` ask for the convergence `d_{g'_{j,s}}(a_j, b) → 0` along `𝓝[≤] t`, including
real times `s` outside the time interval of `φ_j`; this implies the hypotheses of
`lowerSemicontinuity_of_chart_worldlines`, which only concern the times of the chart. (This is
the statement of `lowerSemicontinuity_of_chart_worldlines` as accepted in IC-16.) -/
theorem lowerSemicontinuity_of_chart_worldlines_of_nhdsLE {t : I} (φ₁ φ₂ : F.RegularChart)
    (ht₁ : (t : ℝ) ∈ φ₁.openTimes) (ht₂ : (t : ℝ) ∈ φ₂.openTimes) (a₁ : φ₁.Carrier)
    (a₂ : φ₂.Carrier)
    (hc₁ : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ q in 𝓝[≤] (t : ℝ) ×ˢ 𝓝 a₁,
      riemannianEDistOf (I := 𝓡 φ₁.dim) (φ₁.metric q.1) a₁ q.2 < ε)
    (hc₂ : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ q in 𝓝[≤] (t : ℝ) ×ˢ 𝓝 a₂,
      riemannianEDistOf (I := 𝓡 φ₂.dim) (φ₂.metric q.1) a₂ q.2 < ε)
    (hworld : ∀ δ : ℝ≥0∞, 0 < δ → ∃ τ < (t : ℝ), ∀ s : I, τ < s → s < t →
      ∀ (hs₁ : (s : ℝ) ∈ φ₁.times) (hs₂ : (s : ℝ) ∈ φ₂.times),
        F.regularSliceEDist t (φ₁.slice ⟨t, ht₁.1⟩ a₁) (φ₂.slice ⟨t, ht₂.1⟩ a₂) ≤
          F.regularSliceEDist s (φ₁.slice ⟨s, hs₁⟩ a₁) (φ₂.slice ⟨s, hs₂⟩ a₂) + δ)
    (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∃ U₁ ∈ 𝓝 (⟨t, φ₁.slice ⟨t, ht₁.1⟩ a₁⟩ : F.SpaceTime),
      ∃ U₂ ∈ 𝓝 (⟨t, φ₂.slice ⟨t, ht₂.1⟩ a₂⟩ : F.SpaceTime), ∀ s : I, s < t →
        ∀ y₁ y₂ : F.Slice s, (⟨s, y₁⟩ : F.SpaceTime) ∈ U₁ → (⟨s, y₂⟩ : F.SpaceTime) ∈ U₂ →
          F.regularSliceEDist t (φ₁.slice ⟨t, ht₁.1⟩ a₁) (φ₂.slice ⟨t, ht₂.1⟩ a₂) ≤
            F.regularSliceEDist s y₁ y₂ + δ :=
  lowerSemicontinuity_of_chart_worldlines φ₁ φ₂ ht₁ ht₂ a₁ a₂
    (fun ε hε => (hc₁ ε hε).filter_mono (prod_mono (nhdsWithin_mono _ inter_subset_left) le_rfl))
    (fun ε hε => (hc₂ ε hε).filter_mono (prod_mono (nhdsWithin_mono _ inter_subset_left) le_rfl))
    hworld δ hδ

end Worldlines

section PartC

/-- **The assertion of journal Proposition 9.17(c)** for `F`, stated only: for every time `t`,
`x ∈ R_t` and `r > 0` such that the ball `B_{g_t}(x, r)` lies in a compact subset of `R_t`
(is relatively compact in `R_t`), `B_{g_t}(x, r) = B(x, r)` and `d_{g_t} = d_t` on `B(x, r)`.
This file proves it for intrinsic flows (`regularBallsAgree_of_isIntrinsic`, the paper's
"trivial" case). For `H`-concentrated, almost always intrinsic flows over a left-open interval it
is `regularBallsAgree_of_isHConcentrated` (module `RegularPartUnconditional`), by the flow-back
route of module `RegularPartIntrinsicBall`, without Lemma 9.19. -/
def RegularBallsAgree (F : MetricFlow.{u} I) : Prop :=
  ∀ (t : I) (x : F.Slice t) (r : ℝ), 0 < r → (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart →
    (∃ K : Set (F.Slice t), IsCompact K ∧ (∀ z ∈ K, (⟨t, z⟩ : F.SpaceTime) ∈ F.regularPart) ∧
      ∀ z, F.regularSliceEDist t x z < ENNReal.ofReal r → z ∈ K) →
    ∀ y : F.Slice t,
      (F.regularSliceEDist t x y < ENNReal.ofReal r ↔ edist x y < ENNReal.ofReal r) ∧
        (edist x y < ENNReal.ofReal r → F.regularSliceEDist t x y = edist x y)

/-- **Proposition 9.17(c) for intrinsic flows**: an intrinsic metric flow over a set of times
each of which is a left-accumulation time (for instance a left-open interval) satisfies the
assertion of (c). -/
theorem regularBallsAgree_of_isIntrinsic (hint : F.IsIntrinsic)
    (hacc : ∀ t : I, IsLeftAccumulationTime I t) : F.RegularBallsAgree :=
  fun t _ _ _ hx ⟨_, hK, hKR, hball⟩ y =>
    F.regularSliceEDist_lt_iff_of_isIntrinsicAt (hacc t) (hint t) hx hK hKR hball y

end PartC

end Bamler.MetricFlow

end
