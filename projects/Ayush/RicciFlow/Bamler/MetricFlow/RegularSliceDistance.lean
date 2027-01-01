/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.RegularPartSpacetime

/-!
# The Riemannian distance `d_{g_t}` of a regular slice, and `d_t ≤ d_{g_t}`

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.2:
the length metric `d_{g_t}` of the Riemannian metric `g_t` on a time slice `R_t` of the regular
part (introduced before Proposition 9.17, `Prop_RR_intrinsic`), Proposition 9.17(a):
`d_t ≤ d_{g_t}` on `R_t` (arXiv Lemma `Lem_dt_leq_dgt`; in the journal it is the first paragraph
of the proof of Proposition 9.17), and the local equality of `d_t` and `d_{g_t}`
(Theorem 9.12(b), `Thm_regular_part_XX_b`, read with `d_{g_t}`).

## Encoding of `d_{g_t}` without Theorem 9.12(a)

In the paper `g_t` is the Riemannian metric of the slice `R_t` of the Ricci flow spacetime `R`
of Theorem 9.12(a). In the repository that smooth structure is only conditional
(`regularPartSpacetimeOfTransitionsTimeIndependent` assumes `TransitionsTimeIndependent`), so
`d_{g_t}` is defined here **directly from regular charts**, with no conditional input.

A chart is *admissible at time `t`* when `t` lies in the relative interior `openTimes φ` of its
interval in `I` (`t ∈ I'` and `I' ∈ 𝓝[I] t`, the neighbourhood condition of Definition 9.11).
Every point of its slice image `φ_t(M')` is then regular (`RegularChart.isRegularPoint`), and
every point of `R_t` lies in the slice image of an admissible chart.
- `regularChartSliceEDist F t x y`: the infimum, over admissible charts `φ` and `a, b ∈ M'` with
  `φ_t(a) = x`, `φ_t(b) = y`, of the chart distance `d_{g'_t}(a, b)` (`riemannianEDistOf`,
  Mathlib's `Manifold.riemannianEDist`: the infimum of the `g'_t`-lengths of `C¹` paths in `M'`);
  `⊤` if there is no such chart.
- `regularSliceEDist F t x y` (**the paper's `d_{g_t}(x, y)`**): the infimum over finite chains
  `x = z₀, …, z_k = y` in `X_t` of the sums of these one-chart distances. Values lie in
  `[0, ∞]`; it is `∞` between points not joined by chains of admissible chart slices (for
  instance between different components of `R_t`) and from every point outside `R_t`
  (`regularSliceEDist_eq_top_of_not_mem`).

**Why this is the paper's `d_{g_t}`** (a mathematical argument, not formalized). Unwinding the
infima, `regularSliceEDist F t x y` is the infimum of the lengths of *chart-wise piecewise `C¹`
paths* in `R_t` from `x` to `y`: paths with a partition such that each piece is `φ_t ∘ c` for
an admissible chart `φ` and a `C¹` path `c` in `M'`, the piece measured by `∫ |c'|_{g'_t}`.
Such paths stay in `R_t` (each piece lies in an admissible chart slice). If the smooth structure
of Theorem 9.12(a) exists, each admissible `φ_t` is an isometric open embedding of
`(M', g'_t)` into `(R_t, g_t)`, so these lengths are `g_t`-lengths, and conversely every
piecewise `C¹` path of `R_t` splits (by compactness) into pieces inside admissible chart slices;
so the infimum is the length metric of `g_t`. The chart chosen for a piece does not matter:
slice transitions are smooth isometries (`RegularChart.exists_sliceTransition_isometry`), which
preserve lengths of curves (not formalized). Unconditionally, the formalized consistency check
is `RegularChart.exists_mem_nhds_regularSliceEDist_eq`: near every point of an admissible chart,
`d_{g_t}` *equals* that chart's distance `d_{g'_t}`; so no chart lowers the infimum below the
local Riemannian distance of any other.

## Main results

- `RicciFlow.Geometry.edist_le_riemannianEDistOf_of_locally_le`: a map from a Riemannian manifold
  to a pseudo-extended-metric space that is locally `1`-Lipschitz for the Riemannian distance is
  globally `1`-Lipschitz for it (a near-shortest `C¹` path, a Lebesgue number, additivity of
  length).
- `RegularChart.edist_slice_le_riemannianEDistOf`: every slice map of a regular chart is
  `1`-Lipschitz from `(M', d_{g'_t})` to `(X_t, d_t)` (from condition (3)).
- `edist_le_regularSliceEDist`: **journal Proposition 9.17(a)**, `d_t ≤ d_{g_t}`,
  at every time and for all points of `X_t` (trivially off `R_t`, where `d_{g_t} = ∞`). The
  paper's proof ("`d_t`, `d_{g_t}` are locally equal and `d_{g_t}` is a length metric") is
  replaced by the global `1`-Lipschitz property of each chart slice map plus the triangle
  inequality along chains; no hypothesis on `I` or on the flow is needed.
- `RegularChart.exists_mem_nhds_regularSliceEDist_eq`: near each point of an admissible chart,
  `d_{g_t} = d_t = d_{g'_t}`.
- `exists_isOpen_regularSliceEDist_eq`: **Theorem 9.12(b) with `d_{g_t}`**: at a
  left-accumulation time `t` of `I` (every time, when `I` is left-open), every point of `R_t`
  has a `d_t`-open neighbourhood in `X_t`, contained in `R_t`, on which `d_{g_t} = d_t`.
- Metric API: `regularSliceEDist_comm`, `regularSliceEDist_triangle`, `regularSliceEDist_self`
  (on `R_t`), `regularSliceEDist_le_riemannianEDistOf` (chart bound).

## Not formalized here

- That `regularSliceEDist` is the length metric of `g_t` when Theorem 9.12(a) holds, and its
  agreement with `sliceEDist` of the conditional spacetime `regularPartSpacetime` (both are
  chain distances of the same charts, restricted to `openTimes`; the comparison is bookkeeping
  between chains in `X_t` and chains in `R`).
- Proposition 9.17(b), (c): module `RegularPartIntrinsic`.
-/

open Set Filter Topology Manifold Bundle
open DifferentialGeometry
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RicciFlow.Geometry

section Lipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Y : Type*} [PseudoEMetricSpace Y]

omit [IsManifold I ∞ M] in
/-- Additivity of `pathELength` along a monotone partition. -/
private theorem sum_pathELength_eq_of_monotone [∀ x : M, ENorm (TangentSpace I x)]
    (γ : ℝ → M) {u : ℕ → ℝ} (hu : Monotone u) (n : ℕ) :
    ∑ i ∈ Finset.range n, pathELength I γ (u i) (u (i + 1)) = pathELength I γ (u 0) (u n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pathELength_add (hu (Nat.zero_le n)) (hu (Nat.le_succ n))]

/-- The uniform partition `u k = min (k / N) 1` of `[0, 1]` has steps at most `1 / N`. (Also
used by the partition arguments of module `RegularPartIntrinsic`.) -/
theorem uniformPartition_step {N : ℕ} (hN : (0 : ℝ) < N) (k : ℕ) :
    min (((k + 1 : ℕ) : ℝ) / N) 1 - min ((k : ℝ) / N) 1 ≤ 1 / N := by
  rcases le_total ((k : ℝ) / N) 1 with hk | hk
  · rw [min_eq_left hk]
    calc min (((k + 1 : ℕ) : ℝ) / N) 1 - k / N ≤ (k + 1 : ℕ) / N - k / N := by
          linarith [min_le_left ((((k + 1 : ℕ) : ℝ)) / N) 1]
      _ = 1 / N := by push_cast; ring
  · rw [min_eq_right hk]
    have h0 : (0 : ℝ) ≤ 1 / N := by positivity
    linarith [min_le_right ((((k + 1 : ℕ) : ℝ)) / N) 1]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **A locally `1`-Lipschitz map from a Riemannian manifold is `1`-Lipschitz for the Riemannian
distance.** If every point has a neighbourhood on which `edist (f a) (f b) ≤ d_g(a, b)`, then
`edist (f x) (f y) ≤ d_g(x, y)` for all `x, y`. Proof: a `C¹` path of length `< r`, a Lebesgue
number of the pulled-back cover of `[0, 1]`, and additivity of the length along a fine uniform
partition. -/
theorem edist_le_riemannianEDistOf_of_locally_le (g : SmoothRiemannianMetric I M) {f : M → Y}
    (hf : ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U, edist (f a) (f b) ≤ riemannianEDistOf g a b)
    (x y : M) : edist (f x) (f y) ≤ riemannianEDistOf g x y := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  change ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U, edist (f a) (f b) ≤ riemannianEDist I a b at hf
  change edist (f x) (f y) ≤ riemannianEDist I x y
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt (I := I) (x := x) (y := y) hr
  refine le_of_lt (lt_of_le_of_lt ?_ hlen)
  choose U hU hUf using hf
  have hloc : ∀ s : Icc (0 : ℝ) 1, ∃ ε > 0, ∀ s' ∈ Icc (0 : ℝ) 1, dist s' s < ε →
      γ s' ∈ U (γ s) := fun s =>
    Metric.mem_nhdsWithin_iff.1 (hγ.continuousOn s.1 s.2 (hU (γ s))) |>.imp
      fun ε ⟨hε, h⟩ => ⟨hε, fun s' hs' hd => h ⟨hd, hs'⟩⟩
  choose ε hε hεU using hloc
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ) 1)
    (c := fun s : Icc (0 : ℝ) 1 => Metric.ball (s : ℝ) (ε s)) isCompact_Icc
    (fun _ => Metric.isOpen_ball) fun s hs => mem_iUnion.2 ⟨⟨s, hs⟩, Metric.mem_ball_self (hε _)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  set u : ℕ → ℝ := fun k => min (k / N) 1 with hu
  have hmono : Monotone u := fun a b hab => min_le_min_right _
    (div_le_div_of_nonneg_right (Nat.cast_le.2 hab) hNpos.le)
  have hu0 : u 0 = 0 := by simp [hu]
  have huN : u N = 1 := by simp [hu, div_self hNpos.ne']
  have huI : ∀ k, u k ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hstep : ∀ k, dist (u (k + 1)) (u k) < δ := by
    intro k
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hmono (Nat.le_succ k)))]
    have h3 : 1 / (N : ℝ) < δ := by
      rw [div_lt_iff₀ hNpos]
      rw [div_lt_iff₀ hδ] at hN
      linarith
    exact (uniformPartition_step hNpos k).trans_lt h3
  calc edist (f x) (f y) = edist (f (γ (u 0))) (f (γ (u N))) := by rw [hu0, huN, hγ0, hγ1]
    _ ≤ ∑ k ∈ Finset.range N, edist (f (γ (u k))) (f (γ (u (k + 1)))) :=
        edist_le_range_sum_edist (fun k => f (γ (u k))) N
    _ ≤ ∑ k ∈ Finset.range N, pathELength I γ (u k) (u (k + 1)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        obtain ⟨s, hs⟩ := hleb (u k) (huI k)
        have hk : γ (u k) ∈ U (γ s) := hεU s _ (huI k) (hs (Metric.mem_ball_self hδ))
        have hk1 : γ (u (k + 1)) ∈ U (γ s) := hεU s _ (huI (k + 1)) (hs (hstep k))
        refine (hUf _ _ hk _ hk1).trans ?_
        exact riemannianEDist_le_pathELength
          (hγ.mono (Icc_subset_Icc (huI k).1 (huI (k + 1)).2)) rfl rfl (hmono (Nat.le_succ k))
    _ = pathELength I γ 0 1 := by rw [sum_pathELength_eq_of_monotone γ hmono N, hu0, huN]

end Lipschitz

end RicciFlow.Geometry

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

namespace RegularChart

/-- **Slice maps of regular charts are `1`-Lipschitz**: condition (3) of Definition 9.11 (local
isometry) globalizes to `d_t(φ_t a, φ_t b) ≤ d_{g'_t}(a, b)` for all `a, b ∈ M'`. -/
theorem edist_slice_le_riemannianEDistOf (φ : F.RegularChart) (t : φ.times) (a b : φ.Carrier) :
    edist (φ.slice t a) (φ.slice t b) ≤ riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) a b :=
  RicciFlow.Geometry.edist_le_riemannianEDistOf_of_locally_le _
    (fun p => (φ.localIsometry t p).imp fun _ ⟨hU, h⟩ =>
      ⟨hU, fun a ha b hb => (h a ha b hb).le⟩) a b

end RegularChart

section Definitions

variable (F : MetricFlow.{u} I)

/-- **The one-chart distance at time `t`**: the infimum, over regular charts `φ` admissible at `t`
(`t ∈ openTimes φ`: `t ∈ I'` and `I' ∈ 𝓝[I] t`) and `a, b ∈ M'` with `φ_t(a) = x`, `φ_t(b) = y`,
of the chart distance `d_{g'_t}(a, b)`; `⊤` if there is no such chart. -/
def regularChartSliceEDist (t : I) (x y : F.Slice t) : ℝ≥0∞ :=
  ⨅ (φ : F.RegularChart) (ht : (t : ℝ) ∈ φ.openTimes) (a : φ.Carrier) (b : φ.Carrier)
    (_ : φ.slice ⟨t, ht.1⟩ a = x) (_ : φ.slice ⟨t, ht.1⟩ b = y),
    riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) a b

/-- The length of the chain `x, z₁, …, z_k, y` in `X_t`: the sum of the one-chart distances of
consecutive points. -/
def regularChainEDist (t : I) : F.Slice t → List (F.Slice t) → F.Slice t → ℝ≥0∞
  | x, [], y => F.regularChartSliceEDist t x y
  | x, z :: l, y => F.regularChartSliceEDist t x z + regularChainEDist t z l y

/-- **The Riemannian distance `d_{g_t}` of the regular slice `R_t`** (Bamler, before
Proposition 9.17), with values in `[0, ∞]`: the infimum over finite chains in `X_t` from `x` to
`y`, whose consecutive points lie in one slice of a regular chart admissible at `t`, of the sums
of the chart distances. It is `∞` from points outside `R_t`. See the module docstring for why
this is the length metric of `g_t`. -/
def regularSliceEDist (t : I) (x y : F.Slice t) : ℝ≥0∞ :=
  ⨅ l : List (F.Slice t), F.regularChainEDist t x l y

end Definitions

variable {t : I}

theorem regularChartSliceEDist_le (φ : F.RegularChart) (ht : (t : ℝ) ∈ φ.openTimes)
    (a b : φ.Carrier) :
    F.regularChartSliceEDist t (φ.slice ⟨t, ht.1⟩ a) (φ.slice ⟨t, ht.1⟩ b) ≤
      riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) a b :=
  iInf_le_of_le φ <| iInf_le_of_le ht <| iInf_le_of_le a <| iInf_le_of_le b <|
    iInf_le_of_le rfl <| iInf_le_of_le rfl le_rfl

theorem regularSliceEDist_le_regularChartSliceEDist (x y : F.Slice t) :
    F.regularSliceEDist t x y ≤ F.regularChartSliceEDist t x y :=
  iInf_le_of_le [] le_rfl

/-- **Chart bound**: `d_{g_t}(φ_t a, φ_t b) ≤ d_{g'_t}(a, b)` for a regular chart admissible at
`t`. -/
theorem regularSliceEDist_le_riemannianEDistOf (φ : F.RegularChart)
    (ht : (t : ℝ) ∈ φ.openTimes) (a b : φ.Carrier) :
    F.regularSliceEDist t (φ.slice ⟨t, ht.1⟩ a) (φ.slice ⟨t, ht.1⟩ b) ≤
      riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) a b :=
  (F.regularSliceEDist_le_regularChartSliceEDist _ _).trans (F.regularChartSliceEDist_le φ ht a b)

theorem regularChartSliceEDist_comm (x y : F.Slice t) :
    F.regularChartSliceEDist t x y = F.regularChartSliceEDist t y x := by
  refine le_antisymm ?_ ?_ <;>
  · refine le_iInf fun φ => le_iInf fun ht => le_iInf fun a => le_iInf fun b =>
      le_iInf fun ha => le_iInf fun hb => ?_
    rw [riemannianEDistOf_comm]
    subst ha hb
    exact F.regularChartSliceEDist_le φ ht b a

theorem regularChainEDist_append (x : F.Slice t) (l₁ : List (F.Slice t)) (y : F.Slice t)
    (l₂ : List (F.Slice t)) (z : F.Slice t) :
    F.regularChainEDist t x (l₁ ++ y :: l₂) z =
      F.regularChainEDist t x l₁ y + F.regularChainEDist t y l₂ z := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons w l ih => simp only [List.cons_append, regularChainEDist, ih, add_assoc]

theorem regularChainEDist_reverse (x : F.Slice t) (l : List (F.Slice t)) (y : F.Slice t) :
    F.regularChainEDist t y l.reverse x = F.regularChainEDist t x l y := by
  induction l generalizing x with
  | nil => exact F.regularChartSliceEDist_comm y x
  | cons w l ih =>
    rw [List.reverse_cons, regularChainEDist_append, ih, regularChainEDist, regularChainEDist,
      F.regularChartSliceEDist_comm w x, add_comm]

theorem regularSliceEDist_comm (x y : F.Slice t) :
    F.regularSliceEDist t x y = F.regularSliceEDist t y x := by
  refine le_antisymm ?_ ?_ <;>
  · refine le_iInf fun l => ?_
    rw [← regularChainEDist_reverse]
    exact iInf_le _ _

/-- The triangle inequality for `d_{g_t}`. -/
theorem regularSliceEDist_triangle (x y z : F.Slice t) :
    F.regularSliceEDist t x z ≤ F.regularSliceEDist t x y + F.regularSliceEDist t y z := by
  refine ENNReal.le_iInf_add_iInf fun l₁ l₂ => ?_
  rw [← regularChainEDist_append]
  exact iInf_le _ _

/-- A point of `R_t` is the image of a point of an admissible regular chart. -/
theorem exists_slice_eq_of_mem_regularPart {x : F.Slice t}
    (hx : (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart) :
    ∃ (φ : F.RegularChart) (ht : (t : ℝ) ∈ φ.openTimes) (p : φ.Carrier),
      φ.slice ⟨t, ht.1⟩ p = x := by
  obtain ⟨φ, hφ, ⟨p, s⟩, hps⟩ := hx
  have hst : (s : ℝ) = t := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hps
  have htφ : (t : ℝ) ∈ φ.times := hst ▸ s.2
  have hs : s = ⟨t, htφ⟩ := Subtype.ext hst
  subst hs
  exact ⟨φ, ⟨htφ, hφ⟩, p,
    (φ.eq_slice_of_toSpaceTime_eq (p := (p, ⟨t, htφ⟩)) (t := ⟨t, htφ⟩) (y := x) hps).2⟩

/-- Image points of a regular chart admissible at `t` are regular. -/
theorem RegularChart.slice_mem_regularPart (φ : F.RegularChart) (ht : (t : ℝ) ∈ φ.openTimes)
    (a : φ.Carrier) : (⟨t, φ.slice ⟨t, ht.1⟩ a⟩ : F.SpaceTime) ∈ F.regularPart :=
  φ.isRegularPoint (a, ⟨t, ht.1⟩) ht.2

/-- `d_{g_t}(x, x) = 0` on `R_t`. -/
theorem regularSliceEDist_self {x : F.Slice t} (hx : (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart) :
    F.regularSliceEDist t x x = 0 := by
  obtain ⟨φ, ht, p, rfl⟩ := F.exists_slice_eq_of_mem_regularPart hx
  exact le_antisymm ((F.regularSliceEDist_le_riemannianEDistOf φ ht p p).trans_eq
    (riemannianEDistOf_self _ _)) bot_le

theorem regularChartSliceEDist_eq_top_of_not_mem {x : F.Slice t}
    (hx : (⟨t, x⟩ : F.SpaceTime) ∉ F.regularPart) (y : F.Slice t) :
    F.regularChartSliceEDist t x y = ⊤ := by
  refine eq_top_iff.2 (le_iInf fun φ => le_iInf fun ht => le_iInf fun a => le_iInf fun b =>
    le_iInf fun ha => ?_)
  subst ha
  exact absurd (φ.slice_mem_regularPart ht a) hx

/-- **`d_{g_t}` is infinite from every point outside `R_t`.** -/
theorem regularSliceEDist_eq_top_of_not_mem {x : F.Slice t}
    (hx : (⟨t, x⟩ : F.SpaceTime) ∉ F.regularPart) (y : F.Slice t) :
    F.regularSliceEDist t x y = ⊤ := by
  refine eq_top_iff.2 (le_iInf fun l => ?_)
  cases l with
  | nil => exact (F.regularChartSliceEDist_eq_top_of_not_mem hx y).ge
  | cons z l =>
    rw [regularChainEDist, F.regularChartSliceEDist_eq_top_of_not_mem hx z, top_add]

/-- A point at finite `d_{g_t}`-distance from some point lies in `R_t`. -/
theorem mem_regularPart_of_regularSliceEDist_ne_top {x y : F.Slice t}
    (h : F.regularSliceEDist t x y ≠ ⊤) : (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart := by
  by_contra hx
  exact h (F.regularSliceEDist_eq_top_of_not_mem hx y)

section Comparison

/-- `d_t` is at most the one-chart distance. -/
theorem edist_le_regularChartSliceEDist (x y : F.Slice t) :
    edist x y ≤ F.regularChartSliceEDist t x y := by
  refine le_iInf fun φ => le_iInf fun ht => le_iInf fun a => le_iInf fun b =>
    le_iInf fun ha => le_iInf fun hb => ?_
  subst ha hb
  exact φ.edist_slice_le_riemannianEDistOf ⟨t, ht.1⟩ a b

theorem edist_le_regularChainEDist (l : List (F.Slice t)) :
    ∀ x y : F.Slice t, edist x y ≤ F.regularChainEDist t x l y := by
  induction l with
  | nil => exact F.edist_le_regularChartSliceEDist
  | cons z l ih =>
    intro x y
    exact (edist_triangle x z y).trans
      (add_le_add (F.edist_le_regularChartSliceEDist x z) (ih z y))

/-- **Journal Proposition 9.17(a): `d_t ≤ d_{g_t}`** (arXiv `Lem_dt_leq_dgt`). For every metric
flow, every time `t` and all points of `X_t` (on `R_t` this is the printed statement; off `R_t`
the right side is `∞`). Each slice map of a regular chart is `1`-Lipschitz from `d_{g'_t}` to `d_t`
(`RegularChart.edist_slice_le_riemannianEDistOf`), and `d_t` satisfies the triangle inequality
along chains. No `H`-concentration, intrinsicness or condition on `I` is used. -/
theorem edist_le_regularSliceEDist (x y : F.Slice t) : edist x y ≤ F.regularSliceEDist t x y :=
  le_iInf fun l => F.edist_le_regularChainEDist l x y

/-- **Near each point of an admissible chart, `d_{g_t} = d_t = d_{g'_t}`.** For a regular chart
`φ` admissible at `t` and `p ∈ M'`, there is a neighbourhood `U` of `p` on which
`d_{g_t}(φ_t a, φ_t b) = d_{g'_t}(a, b)` and `d_t(φ_t a, φ_t b) = d_{g'_t}(a, b)`. In
particular no admissible chart lowers `d_{g_t}` below the local distance of another. -/
theorem RegularChart.exists_mem_nhds_regularSliceEDist_eq (φ : F.RegularChart)
    (ht : (t : ℝ) ∈ φ.openTimes) (p : φ.Carrier) :
    ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      F.regularSliceEDist t (φ.slice ⟨t, ht.1⟩ a) (φ.slice ⟨t, ht.1⟩ b) =
          riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) a b ∧
        edist (φ.slice ⟨t, ht.1⟩ a) (φ.slice ⟨t, ht.1⟩ b) =
          riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) a b := by
  obtain ⟨U, hU, hiso⟩ := φ.localIsometry ⟨t, ht.1⟩ p
  refine ⟨U, hU, fun a ha b hb => ⟨le_antisymm (F.regularSliceEDist_le_riemannianEDistOf φ ht a b)
    ?_, hiso a ha b hb⟩⟩
  rw [← hiso a ha b hb]
  exact F.edist_le_regularSliceEDist _ _

/-- **Journal Theorem 9.12(b) with `d_{g_t}`: `d_t` and `d_{g_t}` are locally equal on `R_t`.**
At a left-accumulation time `t` of `I` (every time, when `I` is left-open), each point of `R_t`
has an open neighbourhood `V` in `(X_t, d_t)`, consisting of regular points, on which
`d_{g_t} = d_t`. -/
theorem exists_isOpen_regularSliceEDist_eq {x : F.Slice t}
    (hx : (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart) (ht : IsLeftAccumulationTime I t) :
    ∃ V : Set (F.Slice t), IsOpen V ∧ x ∈ V ∧
      (∀ z ∈ V, (⟨t, z⟩ : F.SpaceTime) ∈ F.regularPart) ∧
      ∀ a ∈ V, ∀ b ∈ V, F.regularSliceEDist t a b = edist a b := by
  obtain ⟨φ, hxt, p, U, hφ, hp, hU, hpU, hVopen, hreg, hiso⟩ :=
    IsRegularPoint.exists_isOpen_image_edist_eq (x := (⟨t, x⟩ : F.SpaceTime)) hx ht
  refine ⟨φ.slice ⟨t, hxt⟩ '' U, hVopen, ⟨p, hpU, hp⟩, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact hreg a ha
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine le_antisymm ?_ (F.edist_le_regularSliceEDist _ _)
    rw [hiso a ha b hb]
    exact F.regularSliceEDist_le_riemannianEDistOf φ ⟨hxt, hφ⟩ a b

end Comparison

end Bamler.MetricFlow

end
