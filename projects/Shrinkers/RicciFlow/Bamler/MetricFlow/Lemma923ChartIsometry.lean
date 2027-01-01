/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapExtension
import DifferentialGeometry.Geometry.Metric.RestrictionDistance

/-!
# Claim 9.23.6: the limit maps `φ_{∞,t}` are local isometric embeddings at every time

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23, Claim 9.23.6 (`Cl_chi_infty_local_isometric_emb`, arXiv v2
`synthflow31-arxiv-2.tex`, l.5845–5874): for every `t ∈ I'` the map
`φ_{∞,t} : (M', d_{g'_t}) → (X^∞_t, d^∞_t)` is a local isometric embedding. The paper adds a
second statement (if every curve between `y'_1, y'_2` of `g'_t`-length at most
`d^∞_t(φ_{∞,t} y'_1, φ_{∞,t} y'_2)` stays in a compact subset of `M'`, the two distances agree).

The data are a realization `D` (`Lemma923Map.Realization`), its limit maps `Φ : LimitMap D` on the
countable dense set `Q` of good times (Claim 9.23.3) and their extension `X : KernelExtension Φ Cs`
to every time of the window (Claim 9.23.5(a)). This is checkpoint CP-A of the plan for Claims
9.23.6–9.23.7 and `φ_∞` as a regular chart.

## Corrected statement

* The domain is that of `LimitMap`: `I'` is the window `(lo, hi)` of `D`, `M'` is `D.space`,
  `g'_t` is `D.limitMetric t`.
* "Local isometric embedding" is the quantitative form already used for Claim 9.23.3: the maps
  are `1`-Lipschitz for `d_{g'_t}` (`KernelExtension.edist_le`) and isometric at short range,
  `d^∞_t(φ p, φ q) < δ → d^∞_t(φ p, φ q) = d_{g'_t}(p, q)`, with a radius `δ` that is uniform for
  the times near any given time (`KernelExtension.exists_isometry_short_nhds`) and on every compact
  subwindow (`KernelExtension.exists_isometry_short`). Consequences: each `φ_{∞,t}` is injective and
  a topological embedding, and every point of `M'` has a neighbourhood on which `φ_{∞,t}` preserves
  the length distance of `g'_t` restricted to the open set `M'` (Definition 9.11(3) for `φ_∞`).
* The printed second statement (the curve condition) is not formalized: nothing downstream uses it
  (Claim 9.23.7 and Definition 9.11(3) use only the local form).

## Proofs, and where they differ from the paper

* For `t ∈ Q` the paper has "nothing to prove". Claim 9.23.3 (`LimitMap.isometry_short`) gives a
  short-range radius chosen for each time of `Q`, with no lower bound as the time varies. The
  paper's lower bound at `t ∉ Q` takes times `t' ↗ t` in `Q` and needs the isometry at `t'` at a
  scale independent of `t'`; the paper's "openness argument as in the proof of Prop 9.17" is that
  missing uniformity. Here it is proved:
  * (U1) near every time `w` of the window, closed `g'_σ`-balls of one radius about the points of
    `closure M'` lie in one compact set, for all `σ` near `w`
    (`Realization.exists_closedBall_subset_nhds`), from the time-local comparison of `g'_σ` with
    `g'_w` (`Lemma923Map.exists_eventually_riemannianEDistOf_comparison` with the filter `𝓝 w`, fed
    by `Realization.eventually_limitMetric_quadratic_bounds`);
  * (U3) the limit maps on `Q` are isometric at short range with one radius for all times of `Q`
    near `w` (`LimitMap.exists_isometry_short_nhds`): at `σ ∈ Q` the distance
    `d^∞_σ(φ_{∞,σ} p, φ_{∞,σ} q)` is the limit of the distances of the slice points
    (`LimitMap.tendsto_point`), which equal the pulled-back distances below `ρ₀`
    (`Realization.edist_slice_eq_riemannianEDistOf`, `σ` is intrinsic), and these dominate
    `c d_{g'_σ}(p, q)` for every `c < 1` on the compact set of (U1)
    (`Realization.eventually_pullback_lower`).
* Claim 9.23.6 at a time `w` of the window (`KernelExtension.edist_map_eq_of_closedBall_subset`):
  for `σ_n ↗ w` in `Q`, the kernel bound (a), the contraction of conjugate heat kernels and the
  `W₁`-distance of Diracs give `d^∞_{σ_n}(φ p, φ q) ≤ 2 Cs √(w - σ_n) + d^∞_w(φ p, φ q)`; below the
  uniform radius of (U3) this is `d_{g'_{σ_n}}(p, q)`, which dominates `c d_{g'_w}(p, q)` by the
  time-local lower comparison on the compact set of (U1)
  (`Realization.eventually_limitMetric_lower`). Let `n → ∞`, then `c → 1`.
* The compact-subwindow forms follow by a finite cover (`exists_pos_forall_of_eventually_nhds`).
* Injectivity and the embedding property come from the short-range isometry and the
  `1`-Lipschitz bound; Definition 9.11(3) from the local agreement of the distances of `g'_t` and
  of its restriction to `M'` (`exists_mem_nhds_riemannianEDistOf_restrictOpen_eq`).

## Labels

Claim 9.23.6 and its consequences (`KernelExtension.isometry_short`,
`KernelExtension.exists_isometry_short_nhds`, `KernelExtension.exists_isometry_short`,
`KernelExtension.injective_map`, `KernelExtension.isEmbedding_map`,
`KernelExtension.exists_mem_nhds_edist_eq`) are **C** because of the corrected domain, the
short-range form with a locally uniform radius, and the unformalized curve statement; the chart
form of Proposition 9.16(a) they use through Claim 9.23.5(a) is **P** (IC-55, IC-64). The
statements quantify over
`Φ : LimitMap D`, which exists under `Realization.MassPos` (`Realization.exists_limitMap`, **C on
`MassPos`**). The uniform radii U1 and U2, the ball lemma and the generic tools are **P**; U3
(`LimitMap.exists_isometry_short_nhds`, `LimitMap.exists_isometry_short_uniform`) is **P** given
`Φ` (C on `MassPos` through `Φ`). Given `Φ`, nothing here uses `MassPos`, `n ≠ 0` or a new
hypothesis.

## Main definitions

* `Lemma923Map.Realization.spaceOpens`: `M'` as an open subset of the limit domain.

## Main results

* `Lemma923Map.ofReal_mul_riemannianEDistOf_le_of_closedBall_subset`: lower comparison of
  distances from a quadratic lower bound on a compact set containing a closed ball.
* `Lemma923Map.exists_pos_forall_of_eventually_nhds`: one radius on a compact set from radii
  valid near each of its points.
* `Realization.exists_eventually_limitMetric_comparison`: the time-local two-sided comparison of
  `d_{g'_σ}` with `d_{g'_w}`.
* `Realization.exists_closedBall_subset_nhds` (U1), `Realization.exists_uniform_closedBall`
  (U1 on a compact subwindow).
* `Realization.eventually_limitMetric_lower`, `Realization.eventually_pullback_lower`,
  `Realization.exists_uniform_limitMetric_lower` (U2): lower comparisons with one radius.
* `Realization.exists_closure_riemannianBallOf_subset_nhds`: small `g'_σ`-balls about a point of
  `M'` have compact closure in `M'`, uniformly for `σ` near a time of the window (the ball
  hypothesis of Claim 9.23.5(b), for Claim 9.23.7).
* `LimitMap.exists_isometry_short_nhds` (U3), `LimitMap.exists_isometry_short_uniform` (U3 on a
  compact subwindow, R-AIR7 A3).
* `KernelExtension.isometry_short`: **Claim 9.23.6** at every time of the window;
  `KernelExtension.exists_isometry_short_nhds`, `KernelExtension.exists_isometry_short`: with a
  radius uniform near each time and on compact subwindows.
* `KernelExtension.injective_map`, `KernelExtension.isEmbedding_map`: each `φ_{∞,t}` is an
  injective topological embedding.
* `KernelExtension.exists_mem_nhds_edist_eq`: **Definition 9.11(3) for `φ_∞`** on `M'`.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

/-! ### Generic tools -/

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- **Lower comparison of distances on a closed ball**: if `c² g ≤ g'` on a set containing the
closed `g`-ball `B(p, ρ)`, then `d_{g'}(p, q) < c ρ` implies `c d_g(p, q) ≤ d_{g'}(p, q)`. -/
theorem ofReal_mul_riemannianEDistOf_le_of_closedBall_subset
    (g g' : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Kc : Set M} {p q : M} {ρ c : ℝ} (hc : 0 < c)
    (hball : riemannianClosedBallOf g p ρ ⊆ Kc)
    (hKc : ∀ x ∈ Kc, ∀ v : TangentSpace 𝓘(ℝ, E) x, c ^ 2 * g.inner x v v ≤ g'.inner x v v)
    (hq : riemannianEDistOf g' p q < ENNReal.ofReal (c * ρ)) :
    ENNReal.ofReal c * riemannianEDistOf g p q ≤ riemannianEDistOf g' p q := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  have h := riemannianEDistOf_le_of_metric_lower_on_ball g g' p q hc
    (fun z hz v => hKc z (hball hz) v) hq
  have hfin : riemannianEDistOf g' p q ≠ ⊤ := ne_top_of_lt hq
  calc ENNReal.ofReal c * riemannianEDistOf g p q
      ≤ ENNReal.ofReal c * ENNReal.ofReal ((riemannianEDistOf g' p q).toReal / c) := by gcongr
    _ = riemannianEDistOf g' p q := by
        rw [← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ _ hc.ne', ENNReal.ofReal_toReal hfin]

end Generic

/-- A lower bound `c a ≤ b` for every `c ∈ [1/2, 1)` gives `a ≤ b`. -/
private theorem le_of_forall_ofReal_mul_le_of_half {a b : ℝ≥0∞}
    (h : ∀ c : ℝ, 1 / 2 ≤ c → c < 1 → ENNReal.ofReal c * a ≤ b) : a ≤ b := by
  refine ENNReal.le_of_forall_lt_one_mul_le fun x hx => ?_
  have hxt : x ≠ ⊤ := ne_top_of_lt hx
  rcases le_or_gt x.toReal (1 / 2) with hx2 | hx2
  · calc x * a ≤ ENNReal.ofReal (1 / 2) * a := by
          gcongr
          rw [← ENNReal.ofReal_toReal hxt]
          exact ENNReal.ofReal_le_ofReal hx2
      _ ≤ b := h _ le_rfl (by norm_num)
  · have h1 : x.toReal < 1 := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal hxt ENNReal.one_ne_top).2 hx
    have h2 := h x.toReal hx2.le h1
    rwa [ENNReal.ofReal_toReal hxt] at h2

/-- **One radius on a compact set from local radii** (finite cover): if every point `x` of a
compact set `S` has a radius `δ > 0` such that a property `Pr δ` holds near `x`, and `Pr` is
antitone in the radius, then one radius `δ > 0` has `Pr δ` at every point of `S`. -/
theorem exists_pos_forall_of_eventually_nhds {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsCompact S) {Pr : ℝ → X → Prop} (hmono : ∀ δ δ' x, δ' ≤ δ → Pr δ x → Pr δ' x)
    (h : ∀ x ∈ S, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ y in 𝓝 x, Pr δ y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ S, Pr δ y := by
  choose! δ hδ hev using h
  obtain ⟨T, hTS, hT⟩ := hS.elim_nhds_subcover (fun x => {y | Pr (δ x) y}) hev
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · refine ⟨1, one_pos, fun y hy => ?_⟩
    have hy' := hT hy
    simp [hTe] at hy'
  obtain ⟨x₀, hx₀T, hx₀⟩ := T.exists_min_image δ hTne
  refine ⟨δ x₀, hδ x₀ (hTS x₀ hx₀T), fun y hy => ?_⟩
  obtain ⟨x, hxT, hyx⟩ := mem_iUnion₂.1 (hT hy)
  exact hmono _ _ y (hx₀ x hxT) hyx

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

/-! ### Uniform radii in time (U1, U2) -/

namespace Realization

variable (D : Realization P C J H L τ xInf xs)

/-- **The time-local comparison of the limit distances** at a time `w` of the window: there is
`R₀ > 0` such that, for `σ` near `w` and `p ∈ closure M'`, `d_{g'_σ}(p, q) < c R₀` implies
`c d_{g'_w}(p, q) ≤ d_{g'_σ}(p, q)` (each `0 < c < 1`), and `d_{g'_w}(p, q) < R₀` implies
`d_{g'_σ}(p, q) ≤ 2 d_{g'_w}(p, q)` (the comparison
`exists_eventually_riemannianEDistOf_comparison` for the filter `𝓝 w`, fed by the continuity in time
of the limit metrics, `eventually_limitMetric_quadratic_bounds`). -/
theorem exists_eventually_limitMetric_comparison {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) :
    ∃ R₀ : ℝ, 0 < R₀ ∧
      (∀ c : ℝ, 0 < c → c < 1 → ∀ᶠ σ in 𝓝 w, ∀ p ∈ closure D.space, ∀ q : L.domain,
        riemannianEDistOf (D.limitMetric σ) p q < ENNReal.ofReal (c * R₀) →
          ENNReal.ofReal c * riemannianEDistOf (D.limitMetric w) p q ≤
            riemannianEDistOf (D.limitMetric σ) p q) ∧
      ∀ᶠ σ in 𝓝 w, ∀ p ∈ closure D.space, ∀ q : L.domain,
        riemannianEDistOf (D.limitMetric w) p q < ENNReal.ofReal R₀ →
          riemannianEDistOf (D.limitMetric σ) p q ≤ 2 * riemannianEDistOf (D.limitMetric w) p q :=
  exists_eventually_riemannianEDistOf_comparison (D.limitMetric w) (fun σ => D.limitMetric σ)
    (fun _ hK _ hε => D.eventually_limitMetric_quadratic_bounds hw hK hε)
    D.isCompact_closure_space

/-- **(U1) Closed balls of one radius near a time of the window**: near every time `w` of the
window, closed `g'_σ`-balls of one radius `R₁ > 0` about the points of `closure M'` lie in one
compact set, for all `σ` near `w`. -/
theorem exists_closedBall_subset_nhds {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) :
    ∃ R₁ : ℝ, 0 < R₁ ∧ ∃ K₁ : Set L.domain, IsCompact K₁ ∧ ∀ᶠ σ in 𝓝 w,
      ∀ p ∈ closure D.space, riemannianClosedBallOf (D.limitMetric σ) p R₁ ⊆ K₁ := by
  obtain ⟨R₂, hR₂, K₁, hK₁, hball⟩ :=
    exists_forall_riemannianClosedBallOf_subset (D.limitMetric w) D.isCompact_closure_space
  obtain ⟨R₀, hR₀, hlow, -⟩ := D.exists_eventually_limitMetric_comparison hw
  have hm₁ := min_le_left R₀ R₂
  have hm₂ := min_le_right R₀ R₂
  have hm₀ : 0 < min R₀ R₂ := lt_min hR₀ hR₂
  refine ⟨min R₀ R₂ / 4, by positivity, K₁, hK₁, ?_⟩
  filter_upwards [hlow (1 / 2) (by norm_num) (by norm_num)] with σ hσ p hp z hz
  refine hball p hp ?_
  change riemannianEDistOf (D.limitMetric σ) p z ≤ ENNReal.ofReal (min R₀ R₂ / 4) at hz
  change riemannianEDistOf (D.limitMetric w) p z ≤ ENNReal.ofReal R₂
  have hz' : riemannianEDistOf (D.limitMetric σ) p z < ENNReal.ofReal (1 / 2 * R₀) :=
    hz.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  have h2 : ENNReal.ofReal (1 / 2) * riemannianEDistOf (D.limitMetric w) p z ≤
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal R₂ := by
    refine (hσ p hp z hz').trans (hz.trans ?_)
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact (ENNReal.mul_le_mul_iff_right (by simp) ENNReal.ofReal_ne_top).1 h2

/-- **(U1) on a compact subwindow**: closed `g'_w`-balls of one radius `R₁ > 0` about the points of
`closure M'` lie in one compact set, for all `w` in a compact subwindow `[a, b] ⊆ (lo, hi)` (a
finite cover by the local form `exists_closedBall_subset_nhds`). -/
theorem exists_uniform_closedBall {a b : ℝ} (hab : Icc a b ⊆ Ioo D.lo D.hi) :
    ∃ R₁ : ℝ, 0 < R₁ ∧ ∃ K₁ : Set L.domain, IsCompact K₁ ∧
      ∀ w ∈ Icc a b, ∀ p ∈ closure D.space,
        riemannianClosedBallOf (D.limitMetric w) p R₁ ⊆ K₁ := by
  have h (x : ℝ) (hx : x ∈ Icc a b) := D.exists_closedBall_subset_nhds (hab hx)
  choose! R₂ hR₂ K₂ hK₂ hev using h
  obtain ⟨T, hTS, hT⟩ := isCompact_Icc.elim_nhds_subcover (fun x => {σ | ∀ p ∈ closure D.space,
    riemannianClosedBallOf (D.limitMetric σ) p (R₂ x) ⊆ K₂ x}) hev
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · refine ⟨1, one_pos, ∅, isCompact_empty, fun w hw => ?_⟩
    have hw' := hT hw
    simp [hTe] at hw'
  obtain ⟨x₀, hx₀T, hx₀⟩ := T.exists_min_image R₂ hTne
  refine ⟨R₂ x₀, hR₂ x₀ (hTS x₀ hx₀T), ⋃ x ∈ T, K₂ x,
    T.isCompact_biUnion fun x hx => hK₂ x (hTS x hx), fun w hw p hp => ?_⟩
  obtain ⟨x, hxT, hwx⟩ := mem_iUnion₂.1 (hT hw)
  exact ((riemannianClosedBallOf_mono _ _ (hx₀ x hxT)).trans (hwx p hp)).trans
    (subset_biUnion_of_mem (u := K₂) hxT)

/-- **The time-local lower comparison with a given radius**: if closed `g'_w`-balls of radius
`ρ` about the points of `closure M'` lie in a compact set, then for `0 < c < 1` and `σ` near `w`,
`d_{g'_σ}(p, q) < c ρ` implies `c d_{g'_w}(p, q) ≤ d_{g'_σ}(p, q)` for `p ∈ closure M'`. -/
theorem eventually_limitMetric_lower {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) {ρ : ℝ}
    {Kc : Set L.domain} (hKc : IsCompact Kc)
    (hball : ∀ p ∈ closure D.space, riemannianClosedBallOf (D.limitMetric w) p ρ ⊆ Kc)
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ σ in 𝓝 w, ∀ p ∈ closure D.space, ∀ q : L.domain,
      riemannianEDistOf (D.limitMetric σ) p q < ENNReal.ofReal (c * ρ) →
        ENNReal.ofReal c * riemannianEDistOf (D.limitMetric w) p q ≤
          riemannianEDistOf (D.limitMetric σ) p q := by
  filter_upwards [D.eventually_limitMetric_quadratic_bounds hw hKc (ε := 1 - c ^ 2)
    (by nlinarith)] with σ hσ p hp q hq
  refine ofReal_mul_riemannianEDistOf_le_of_closedBall_subset _ _ hc (hball p hp)
    (fun x hx v => ?_) hq
  have h' := (hσ x hx v).1
  rwa [show (1 : ℝ) - (1 - c ^ 2) = c ^ 2 by ring] at h'

/-- **The lower comparison of the pulled-back distances with a given radius**: if closed
`g'_w`-balls of radius `ρ` about the points of `closure M'` lie in a compact set, then for
`0 < c < 1` and `k` large, `d_{φ_k^* g^k_w}(p, q) < c ρ` implies
`c d_{g'_w}(p, q) ≤ d_{φ_k^* g^k_w}(p, q)` for `p ∈ closure M'`. -/
theorem eventually_pullback_lower {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) {ρ : ℝ}
    {Kc : Set L.domain} (hKc : IsCompact Kc)
    (hball : ∀ p ∈ closure D.space, riemannianClosedBallOf (D.limitMetric w) p ρ ⊆ Kc)
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ k in atTop, ∀ p ∈ closure D.space, ∀ q : L.domain,
      riemannianEDistOf (L.pullback k (w - τ (L.sub k))) p q < ENNReal.ofReal (c * ρ) →
        ENNReal.ofReal c * riemannianEDistOf (D.limitMetric w) p q ≤
          riemannianEDistOf (L.pullback k (w - τ (L.sub k))) p q := by
  filter_upwards [D.eventually_quadratic_bounds hw hKc (ε := 1 - c ^ 2) (by nlinarith)]
    with k hk p hp q hq
  refine ofReal_mul_riemannianEDistOf_le_of_closedBall_subset _ _ hc (hball p hp)
    (fun x hx v => ?_) hq
  have h' := (hk x hx v).1
  rwa [show (1 : ℝ) - (1 - c ^ 2) = c ^ 2 by ring] at h'

/-- **(U2) The time-local lower comparison with one radius on a compact subwindow**: there is
`R₁ > 0` such that for `0 < c < 1`, every `w ∈ [a, b] ⊆ (lo, hi)` and `σ` near `w`,
`d_{g'_σ}(p, q) < c R₁` implies `c d_{g'_w}(p, q) ≤ d_{g'_σ}(p, q)` for `p ∈ closure M'`. -/
theorem exists_uniform_limitMetric_lower {a b : ℝ} (hab : Icc a b ⊆ Ioo D.lo D.hi) :
    ∃ R₁ : ℝ, 0 < R₁ ∧ ∀ c : ℝ, 0 < c → c < 1 → ∀ w ∈ Icc a b, ∀ᶠ σ in 𝓝 w,
      ∀ p ∈ closure D.space, ∀ q : L.domain,
        riemannianEDistOf (D.limitMetric σ) p q < ENNReal.ofReal (c * R₁) →
          ENNReal.ofReal c * riemannianEDistOf (D.limitMetric w) p q ≤
            riemannianEDistOf (D.limitMetric σ) p q := by
  obtain ⟨R₁, hR₁, K₁, hK₁, hball⟩ := D.exists_uniform_closedBall hab
  exact ⟨R₁, hR₁, fun c hc hc1 w hw =>
    D.eventually_limitMetric_lower (hab hw) hK₁ (hball w hw) hc hc1⟩

/-- **Small balls about a point of `M'` stay compactly inside `M'` for times near `w`**: for
`p ∈ M'` and a time `w` of the window there is `r₀ > 0` such that, for `σ` near `w` and `ρ ≤ r₀`,
the closure of the `g'_σ`-ball `B(p, ρ)` is compact and lies in `M'` (the ball hypothesis of
Claim 9.23.5(b), `KernelExtension.exists_map_eq_of_isHCenter_of_le`, at base times near `w`). -/
theorem exists_closure_riemannianBallOf_subset_nhds {w : ℝ} (hw : w ∈ Ioo D.lo D.hi)
    {p : L.domain} (hp : p ∈ D.space) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ᶠ σ in 𝓝 w, ∀ ρ ≤ r₀,
      IsCompact (closure (riemannianBallOf (D.limitMetric σ) p ρ)) ∧
        closure (riemannianBallOf (D.limitMetric σ) p ρ) ⊆ D.space := by
  obtain ⟨r₁, hr₁, hr₁c, hr₁s⟩ := exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
    (D.limitMetric w) p (D.isOpen_space.mem_nhds hp)
  obtain ⟨R₀, hR₀, hlow, -⟩ := D.exists_eventually_limitMetric_comparison hw
  have hm₁ := min_le_left R₀ r₁
  have hm₂ := min_le_right R₀ r₁
  have hm₀ : 0 < min R₀ r₁ := lt_min hR₀ hr₁
  refine ⟨min R₀ r₁ / 4, by positivity, ?_⟩
  filter_upwards [hlow (1 / 2) (by norm_num) (by norm_num)] with σ hσ ρ hρ
  have hsub : closure (riemannianBallOf (D.limitMetric σ) p ρ) ⊆
      riemannianClosedBallOf (D.limitMetric w) p r₁ := by
    refine closure_minimal (fun z hz => ?_) (isClosed_riemannianClosedBallOf _ _ _)
    change riemannianEDistOf (D.limitMetric σ) p z < ENNReal.ofReal ρ at hz
    change riemannianEDistOf (D.limitMetric w) p z ≤ ENNReal.ofReal r₁
    have hz₁ : riemannianEDistOf (D.limitMetric σ) p z ≤ ENNReal.ofReal (min R₀ r₁ / 4) :=
      hz.le.trans (ENNReal.ofReal_le_ofReal hρ)
    have hz' : riemannianEDistOf (D.limitMetric σ) p z < ENNReal.ofReal (1 / 2 * R₀) :=
      hz₁.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
    have h2 : ENNReal.ofReal (1 / 2) * riemannianEDistOf (D.limitMetric w) p z ≤
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal r₁ := by
      refine (hσ p (subset_closure hp) z hz').trans (hz₁.trans ?_)
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (ENNReal.mul_le_mul_iff_right (by simp) ENNReal.ofReal_ne_top).1 h2
  exact ⟨hr₁c.of_isClosed_subset isClosed_closure hsub, hsub.trans hr₁s⟩

/-- `M'` as an open subset of the limit domain (the carrier of the chart `φ_∞`). -/
def spaceOpens : TopologicalSpace.Opens L.domain :=
  ⟨D.space, D.isOpen_space⟩

end Realization

/-! ### (U3) The limit maps on `Q`: short-range isometry with a radius uniform in time -/

variable {D : Realization P C J H L τ xInf xs}

namespace LimitMap

/-- **The short-range isometry of a limit map with an explicit radius**: at `σ ∈ Q`, if closed
`g'_σ`-balls of radius `ρ > 0` about the points of `closure M'` lie in a compact set, then
`d^∞_σ(φ_{∞,σ} p, φ_{∞,σ} q) < min ρ₀ (ρ / 2)` implies
`d^∞_σ(φ_{∞,σ} p, φ_{∞,σ} q) = d_{g'_σ}(p, q)`. The distance of the limit points is the limit of the
distances of the slice points (`LimitMap.tendsto_point`), which equal the pulled-back distances
below `ρ₀` (`Realization.edist_slice_eq_riemannianEDistOf`) and dominate `c d_{g'_σ}(p, q)` for
`c < 1` (`Realization.eventually_pullback_lower`). -/
theorem edist_map_eq_of_closedBall_subset (Φ : LimitMap D) {σ : ℝ} (hσ : σ ∈ Φ.Q) {ρ : ℝ}
    (hρ : 0 < ρ) {Kc : Set L.domain} (hKc : IsCompact Kc)
    (hball : ∀ p ∈ closure D.space, riemannianClosedBallOf (D.limitMetric σ) p ρ ⊆ Kc)
    {p q : D.space}
    (hpq : edist (Φ.map σ hσ p) (Φ.map σ hσ q) < ENNReal.ofReal (min D.ρ₀ (ρ / 2))) :
    edist (Φ.map σ hσ p) (Φ.map σ hσ q) = riemannianEDistOf (D.limitMetric σ) (p : L.domain) q := by
  obtain ⟨hσw, hσE, -, -, hint⟩ := Φ.good σ hσ
  refine le_antisymm (Φ.edist_le σ hσ p q) (le_of_forall_ofReal_mul_le_of_half fun c hc1 hc2 => ?_)
  have hc0 : 0 < c := by linarith
  -- indices of the diagonal subsequence at which `σ` is embedded
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Φ.strictMono_d.tendsto_atTop.eventually (D.eventually_mem_times_some hσw hσE))
  have hρN : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
  have hc : ∀ n : ℕ, σ ∈ C.times (some (D.idx (Φ.d (n + N)))) := fun n => hN _ (by omega)
  -- the distances of the slice points converge to that of the limit points
  have hT : Tendsto (fun n : ℕ => edist (D.slice (Φ.d (n + N)) hσw p)
      (D.slice (Φ.d (n + N)) hσw q)) atTop (𝓝 (edist (Φ.map σ hσ p) (Φ.map σ hσ q))) := by
    have h' := (Φ.tendsto_point hσ p hρN hc).edist (Φ.tendsto_point hσ q hρN hc)
    rw [(C.isometry_embedding _ _).edist_eq] at h'
    exact h'.congr fun n => (C.isometry_embedding _ _).edist_eq _ _
  refine ge_of_tendsto hT ?_
  filter_upwards [hT.eventually (gt_mem_nhds hpq), hρN.eventually
    (Φ.strictMono_d.tendsto_atTop.eventually (D.eventually_pullback_lower hσw hKc hball hc0 hc2))]
    with n hn hlow
  have heq := D.edist_slice_eq_riemannianEDistOf (Φ.d (n + N)) hσw (hint _) (subset_closure p.2) q
    (hn.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  rw [heq]
  refine hlow p (subset_closure p.2) q ?_
  rw [← heq]
  exact hn.trans_le (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (by nlinarith)))

/-- **(U3) The limit maps on `Q` are isometric at short range with one radius near every time of
the window**: for every time `w` of the window there is `δ > 0` such that, for all `σ ∈ Q` near
`w`, `d^∞_σ(φ_{∞,σ} p, φ_{∞,σ} q) < δ` implies `d^∞_σ(φ_{∞,σ} p, φ_{∞,σ} q) = d_{g'_σ}(p, q)`. -/
theorem exists_isometry_short_nhds (Φ : LimitMap D) {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ σ in 𝓝 w, ∀ hσ : σ ∈ Φ.Q, ∀ p q : D.space,
      edist (Φ.map σ hσ p) (Φ.map σ hσ q) < ENNReal.ofReal δ →
        edist (Φ.map σ hσ p) (Φ.map σ hσ q) =
          riemannianEDistOf (D.limitMetric σ) (p : L.domain) q := by
  obtain ⟨R₁, hR₁, K₁, hK₁, hball⟩ := D.exists_closedBall_subset_nhds hw
  refine ⟨min D.ρ₀ (R₁ / 2), lt_min D.ρ₀_pos (half_pos hR₁), ?_⟩
  filter_upwards [hball] with σ hσball hσ p q hpq
  exact Φ.edist_map_eq_of_closedBall_subset hσ hR₁ hK₁ hσball hpq

/-- **(U3) on a compact subwindow** (R-AIR7 A3): one radius `δ > 0` for all times of `Q` in a
compact subwindow `[a, b] ⊆ (lo, hi)`. -/
theorem exists_isometry_short_uniform (Φ : LimitMap D) {a b : ℝ}
    (hab : Icc a b ⊆ Ioo D.lo D.hi) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w (hw : w ∈ Φ.Q), w ∈ Icc a b → ∀ p q : D.space,
      edist (Φ.map w hw p) (Φ.map w hw q) < ENNReal.ofReal δ →
        edist (Φ.map w hw p) (Φ.map w hw q) =
          riemannianEDistOf (D.limitMetric w) (p : L.domain) q := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_of_eventually_nhds isCompact_Icc
    (Pr := fun δ σ => ∀ hσ : σ ∈ Φ.Q, ∀ p q : D.space,
      edist (Φ.map σ hσ p) (Φ.map σ hσ q) < ENNReal.ofReal δ →
        edist (Φ.map σ hσ p) (Φ.map σ hσ q) =
          riemannianEDistOf (D.limitMetric σ) (p : L.domain) q)
    (fun _ _ _ hδδ' hP hσ p q hpq => hP hσ p q (hpq.trans_le (ENNReal.ofReal_le_ofReal hδδ')))
    (fun w hw => Φ.exists_isometry_short_nhds (hab hw))
  exact ⟨δ, hδ, fun w hwQ hw p q => h w hw hwQ p q⟩

end LimitMap

/-! ### Claim 9.23.6 at every time of the window -/

namespace KernelExtension

variable {Φ : LimitMap D} {Cs : ℝ}

/-- **Claim 9.23.6 at one time, with explicit radii**: at a time `w` of the window, let closed
`g'_w`-balls of radius `ρ > 0` about the points of `closure M'` lie in a compact set, and let the
limit maps at the times of `Q` near `w` be isometric below `δ`. Then
`d^∞_w(φ_{∞,w} p, φ_{∞,w} q) < min δ (ρ / 2)` implies
`d^∞_w(φ_{∞,w} p, φ_{∞,w} q) = d_{g'_w}(p, q)`. Proof: for `σ_n ↗ w` in `Q`, (a) and the kernel
contraction give `d^∞_{σ_n}(φ p, φ q) ≤ 2 Cs √(w - σ_n) + d^∞_w(φ p, φ q)`, which is
`d_{g'_{σ_n}}(p, q)` below `δ` and dominates `c d_{g'_w}(p, q)` for `c < 1`. -/
theorem edist_map_eq_of_closedBall_subset (X : KernelExtension Φ Cs) {w : ℝ}
    (hw : w ∈ Ioo D.lo D.hi) {ρ δ : ℝ} (hρ : 0 < ρ) {Kc : Set L.domain} (hKc : IsCompact Kc)
    (hball : ∀ p ∈ closure D.space, riemannianClosedBallOf (D.limitMetric w) p ρ ⊆ Kc)
    (hiso : ∀ᶠ σ in 𝓝 w, ∀ hσ : σ ∈ Φ.Q, ∀ p q : D.space,
      edist (Φ.map σ hσ p) (Φ.map σ hσ q) < ENNReal.ofReal δ →
        edist (Φ.map σ hσ p) (Φ.map σ hσ q) =
          riemannianEDistOf (D.limitMetric σ) (p : L.domain) q)
    {p q : D.space}
    (hpq : edist (X.map w hw p) (X.map w hw q) < ENNReal.ofReal (min δ (ρ / 2))) :
    edist (X.map w hw p) (X.map w hw q) = riemannianEDistOf (D.limitMetric w) (p : L.domain) q := by
  refine le_antisymm (X.edist_le hw p q) (le_of_forall_ofReal_mul_le_of_half fun c hc1 hc2 => ?_)
  have hc0 : 0 < c := by linarith
  obtain ⟨σs, hσQ, hσ, hlim⟩ := Φ.exists_seq_left hw hw.1
  have hs : Tendsto (fun n => ENNReal.ofReal (Cs * Real.sqrt (w - σs n))) atTop (𝓝 0) := by
    have h' := ENNReal.tendsto_ofReal (((Real.continuous_sqrt.tendsto _).comp
      ((tendsto_const_nhds (x := w)).sub hlim)).const_mul Cs)
    rwa [sub_self, Real.sqrt_zero, mul_zero, ENNReal.ofReal_zero] at h'
  have hB := hs.add ((tendsto_const_nhds (x := edist (X.map w hw p) (X.map w hw q))).add hs)
  rw [zero_add, add_zero] at hB
  refine ge_of_tendsto hB ?_
  filter_upwards [hlim.eventually hiso, hB.eventually (gt_mem_nhds hpq),
    hlim.eventually (D.eventually_limitMetric_lower hw hKc hball hc0 hc2)] with n hn₁ hn₂ hn₃
  have hσw := (Φ.good (σs n) (hσQ n)).1
  have hle : (σs n) ≤ w := (hσ n).2.le
  -- the distance at `σ_n` through the kernels at `σ_n` of the points at `w`
  have hed : edist (X.map (σs n) hσw p) (X.map (σs n) hσw q) ≤
      ENNReal.ofReal (Cs * Real.sqrt (w - σs n)) + (edist (X.map w hw p) (X.map w hw q) +
        ENNReal.ofReal (Cs * Real.sqrt (w - σs n))) := by
    rw [← wassersteinOnePrimal_dirac_dirac_of_borel]
    refine (wassersteinOnePrimal_triangle _ ((P none).flow.kernelProbability
      ⟨σs n, D.times_none hσw⟩ ⟨w, D.times_none hw⟩ hle (X.map w hw p)) _).trans
        (add_le_add (X.kernel_le p (σs n) hσw w hw hle) ?_)
    refine (wassersteinOnePrimal_triangle _ ((P none).flow.kernelProbability
      ⟨σs n, D.times_none hσw⟩ ⟨w, D.times_none hw⟩ hle (X.map w hw q)) _).trans
        (add_le_add ((P none).flow.wassersteinOnePrimal_kernel_le_edist _ _ hle _ _) ?_)
    rw [wassersteinOnePrimal_comm]
    exact X.kernel_le q (σs n) hσw w hw hle
  rw [X.map_eq_apply (hσQ n) hσw, X.map_eq_apply (hσQ n) hσw] at hed
  have hsmall := hed.trans_lt hn₂
  rw [hn₁ (hσQ n) p q (hsmall.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))] at hed hsmall
  exact (hn₃ p (subset_closure p.2) q (hsmall.trans_le (ENNReal.ofReal_le_ofReal
    ((min_le_right _ _).trans (by nlinarith))))).trans hed

/-- **Claim 9.23.6 with a radius uniform near each time** (`Cl_chi_infty_local_isometric_emb`,
corrected): for every time `w` of the window there is `δ > 0` such that, for all times `w'` of the
window near `w`, `d^∞_{w'}(φ_{∞,w'} p, φ_{∞,w'} q) < δ` implies
`d^∞_{w'}(φ_{∞,w'} p, φ_{∞,w'} q) = d_{g'_{w'}}(p, q)`. **C**. -/
theorem exists_isometry_short_nhds (X : KernelExtension Φ Cs) {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ w' in 𝓝 w, ∀ hw' : w' ∈ Ioo D.lo D.hi, ∀ p q : D.space,
      edist (X.map w' hw' p) (X.map w' hw' q) < ENNReal.ofReal δ →
        edist (X.map w' hw' p) (X.map w' hw' q) =
          riemannianEDistOf (D.limitMetric w') (p : L.domain) q := by
  obtain ⟨R₁, hR₁, K₁, hK₁, hball⟩ := D.exists_closedBall_subset_nhds hw
  obtain ⟨δ₃, hδ₃, hiso⟩ := Φ.exists_isometry_short_nhds hw
  refine ⟨min δ₃ (R₁ / 2), lt_min hδ₃ (half_pos hR₁), ?_⟩
  filter_upwards [hball, hiso.eventually_nhds] with w' hw'ball hw'iso hw' p q hpq
  exact X.edist_map_eq_of_closedBall_subset hw' hR₁ hK₁ hw'ball hw'iso hpq

/-- **Claim 9.23.6** (`Cl_chi_infty_local_isometric_emb`, corrected) at every time `w` of the
window: `φ_{∞,w} : (M', d_{g'_w}) → (X^∞_w, d^∞_w)` is `1`-Lipschitz (`KernelExtension.edist_le`)
and isometric at short range: there is `δ > 0` with
`d^∞_w(φ_{∞,w} p, φ_{∞,w} q) < δ → d^∞_w(φ_{∞,w} p, φ_{∞,w} q) = d_{g'_w}(p, q)`. **C**. -/
theorem isometry_short (X : KernelExtension Φ Cs) {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p q : D.space,
      edist (X.map w hw p) (X.map w hw q) < ENNReal.ofReal δ →
        edist (X.map w hw p) (X.map w hw q) =
          riemannianEDistOf (D.limitMetric w) (p : L.domain) q := by
  obtain ⟨δ, hδ, h⟩ := X.exists_isometry_short_nhds hw
  exact ⟨δ, hδ, h.self_of_nhds hw⟩

/-- **Claim 9.23.6 with one radius on a compact subwindow** (R-AIR7 A3): one `δ > 0` for all
times of a compact subwindow `[a, b] ⊆ (lo, hi)`. **C**. -/
theorem exists_isometry_short (X : KernelExtension Φ Cs) {a b : ℝ}
    (hab : Icc a b ⊆ Ioo D.lo D.hi) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w (hw : w ∈ Ioo D.lo D.hi), w ∈ Icc a b → ∀ p q : D.space,
      edist (X.map w hw p) (X.map w hw q) < ENNReal.ofReal δ →
        edist (X.map w hw p) (X.map w hw q) =
          riemannianEDistOf (D.limitMetric w) (p : L.domain) q := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_of_eventually_nhds isCompact_Icc
    (Pr := fun δ w' => ∀ hw' : w' ∈ Ioo D.lo D.hi, ∀ p q : D.space,
      edist (X.map w' hw' p) (X.map w' hw' q) < ENNReal.ofReal δ →
        edist (X.map w' hw' p) (X.map w' hw' q) =
          riemannianEDistOf (D.limitMetric w') (p : L.domain) q)
    (fun _ _ _ hδδ' hP hw' p q hpq => hP hw' p q (hpq.trans_le (ENNReal.ofReal_le_ofReal hδδ')))
    (fun w hw => X.exists_isometry_short_nhds (hab hw))
  exact ⟨δ, hδ, fun w hw hwab p q => h w hwab hw p q⟩

/-- **Each `φ_{∞,w}` is a topological embedding** (Claim 9.23.6): it is continuous
(`KernelExtension.continuous_map`), and small `d^∞_w`-balls about `φ_{∞,w}(p)` pull back into
small `g'_w`-balls about `p` by the short-range isometry. -/
theorem isEmbedding_map (X : KernelExtension Φ Cs) {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) :
    Topology.IsEmbedding (X.map w hw) := by
  obtain ⟨δ, hδ, hiso⟩ := X.isometry_short hw
  have hind : Topology.IsInducing (X.map w hw) := by
    rw [Topology.isInducing_iff_nhds]
    intro p
    refine le_antisymm ((X.continuous_map hw).tendsto p).le_comap fun U hU => ?_
    obtain ⟨U', hU', hU'U⟩ := (mem_nhds_subtype D.space p U).1 hU
    obtain ⟨r', hr', hrU⟩ :=
      exists_pos_riemannianClosedBallOf_subset_of_mem_nhds (D.limitMetric w) (p : L.domain) hU'
    refine Filter.mem_comap.2 ⟨Metric.eball (X.map w hw p) (ENNReal.ofReal (min r' δ)),
      Metric.eball_mem_nhds _ (ENNReal.ofReal_pos.2 (lt_min hr' hδ)), fun q hq => hU'U (hrU ?_)⟩
    have hq' : edist (X.map w hw p) (X.map w hw q) < ENNReal.ofReal (min r' δ) := by
      rw [edist_comm]
      exact hq
    change riemannianEDistOf (D.limitMetric w) (p : L.domain) q ≤ ENNReal.ofReal r'
    rw [← hiso p q (hq'.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))]
    exact hq'.le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  exact hind.isEmbedding

/-- **Each `φ_{∞,w}` is injective** (Claim 9.23.6). -/
theorem injective_map (X : KernelExtension Φ Cs) {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) :
    Function.Injective (X.map w hw) :=
  (X.isEmbedding_map hw).injective

/-- **Definition 9.11(3) for `φ_∞`** (Claims 9.23.6 and 9.23.7(b), distance form): at every time
`w` of the window, every point of `M'` has a neighbourhood on which `φ_{∞,w}` preserves the length
distance of `g'_w` restricted to the open set `M'` (the chart metric). -/
theorem exists_mem_nhds_edist_eq (X : KernelExtension Φ Cs) {w : ℝ} (hw : w ∈ Ioo D.lo D.hi)
    (p : D.spaceOpens) :
    ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      edist (X.map w hw ⟨a.1, a.2⟩) (X.map w hw ⟨b.1, b.2⟩) =
        riemannianEDistOf ((D.limitMetric w).restrictOpen D.spaceOpens) a b := by
  have : LocallyCompactSpace L.domain := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  obtain ⟨δ, hδ, hiso⟩ := X.isometry_short hw
  obtain ⟨V, hV, hVeq⟩ :=
    exists_mem_nhds_riemannianEDistOf_restrictOpen_eq (D.limitMetric w) D.spaceOpens p
  have hB := setOf_riemannianEDistOf_lt_mem_nhds (D.limitMetric w) (p : L.domain)
    (ENNReal.ofReal_pos.2 (half_pos hδ))
  refine ⟨Subtype.val ⁻¹' (V ∩ {q | riemannianEDistOf (D.limitMetric w) (p : L.domain) q <
      ENNReal.ofReal (δ / 2)}), continuous_subtype_val.continuousAt.preimage_mem_nhds
      (inter_mem hV hB), fun a ha b hb => ?_⟩
  have hab : riemannianEDistOf (D.limitMetric w) (a : L.domain) b < ENNReal.ofReal δ := by
    have ha' : riemannianEDistOf (D.limitMetric w) (a : L.domain) p < ENNReal.ofReal (δ / 2) := by
      rw [riemannianEDistOf_comm]
      exact ha.2
    calc riemannianEDistOf (D.limitMetric w) (a : L.domain) b
        ≤ riemannianEDistOf (D.limitMetric w) (a : L.domain) p +
            riemannianEDistOf (D.limitMetric w) (p : L.domain) b :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := ENNReal.add_lt_add ha' hb.2
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
  rw [hVeq a b ha.1 hb.1]
  exact hiso ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ ((X.edist_le hw _ _).trans_lt hab)

end KernelExtension

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end
