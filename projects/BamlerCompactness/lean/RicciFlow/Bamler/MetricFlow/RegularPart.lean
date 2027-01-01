/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChart
import RicciFlow.Bamler.MetricFlow.Separation

/-!
# Regular points, the regular part and the singular part of a metric flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.2:
Definition 9.11 (`Def_regular_pt`), the metric-flow parts of Theorem 9.12
(`Thm_regular_part_XX`), and Definition 9.13.

## Definitions

- `IsRegularPoint F x` (Definition 9.11): some regular chart `φ` (`RegularChart`, conditions
  (2)–(5)) has `x` in its image (condition (1)) and a time interval `I'` that is a neighbourhood
  of `t(x)` in `I`.
- `HasLocalDimension F x n`: such a chart of dimension `n` exists. `localDimension F x`, the
  least such `n`, is the paper's `dim x`. The paper's remark that `dim x` does not depend on the
  chart (from condition (3)) uses invariance of dimension under local isometries of Riemannian
  manifolds, which is not formalized; until then `localDimension` is the least chart dimension.
- `regularPart F` (`R`) and `singularPart F` (`S = X ∖ R`), Definition 9.13.

The paper states Definition 9.11 for a metric flow over a left-open interval `I`. The definitions
here make sense for any set of times; theorems state what they use about `I`. At a time isolated
in `I` (impossible for a left-open interval) a chart over that single time has vacuous conditions
(4) and (5). No theorem here assumes `H`-concentration.

## Theorem 9.12, metric-flow parts

- `isOpen_regularPart`: `R` is open in the natural topology (first assertion).
- `IsRegularPoint.eq_of_inseparable` and `t2Space_regularPart`: regular points are separated
  from every other point, and `R` is Hausdorff. The natural topology is `R₁`
  (`naturalR1Space`), so no `H`-concentration is needed.
- (b) `IsRegularPoint.exists_isOpen_image_edist_eq`: at a left-accumulation time `t` of `I`
  (every time, when `I` is left-open), each `x ∈ R_t` has a neighbourhood in `X_t`, contained in
  `R_t`, on which `d_t` is the length distance of the chart metric `g'_t`.
- (c) `RegularChart.isHeatOn_of_heatFlow`, `IsRegularPoint.exists_isHeatOn`: uniformly bounded
  heat flows pull back to classical solutions of `□ u = 0` in charts around regular points.
- (d) `RegularChart.exists_conjugateDensity`, `IsRegularPoint.exists_conjugateDensity`:
  conjugate heat flows are `v dg` with `□* v = 0` in charts around regular points.
- (e) `isClosed_of_isCompact_of_subset_regularPart`, `isClosed_image_coe_of_isCompact`: subsets of
  `R` compact in `R` are closed in `X`. The paper's covering argument is replaced by the `R₁`
  property: the closure of a compact set is the union of the inseparability classes of its
  points, and these classes are singletons at regular points.

Assertions (b)–(d) are stated chart-wise, since the smooth structure, `∂_t` and `g` on `R` come
from assertion (a).

## Left to the smooth lane

- (a): `R` is a Ricci flow spacetime (journal Definition 9.1) and assertions (a)–(c) determine
  its smooth structure, `∂_t` and `g` uniquely. The proof (Claim 9.12.1) needs smoothness and
  `∂_t`-invariance of chart transitions, and parabolic regularity up to the initial time. Second
  countability of `R` is argued via journal Proposition 3.34(i) (separability), which needs
  `H`-concentration (`separableSpace_of_isHConcentrated_interval`) although Theorem 9.12 assumes
  none (SCOPING §5 item 6); a repair uses separable slices at rational times.
- (f): the heat kernel `K` on `X × R` (journal Definition 9.14), which needs Lemma 9.15
  (standard parabolic estimates).
- Chart-independence of `dim x`.

Silent uses of Myers–Steenrod (distance-preserving maps between Riemannian manifolds are smooth
Riemannian isometries) in the paper, all in the smooth lane:
- Claim 9.12.1: "`χ''_t` is a family of isometries … so `χ''_t` is smooth";
- the remark after Definition 9.11 that `dim x` is well defined by condition (3) (or invariance
  of domain);
- through Claim 9.12.1: the smooth atlas, second countability and the uniqueness statement of
  Theorem 9.12.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ}

attribute [local instance] borelOf

section Definitions

variable (F : MetricFlow.{u} I)

/-- **Journal Definition 9.11: regular points.** `x` is regular if some regular chart `φ`
(conditions (2)–(5), `RegularChart`) has `x` in its image (condition (1)) and a time interval
`I' ⊆ I` that is a neighbourhood of `t(x)` in `I`. -/
def IsRegularPoint (x : F.SpaceTime) : Prop :=
  ∃ φ : F.RegularChart, φ.times ∈ 𝓝[I] (x.time : ℝ) ∧ x ∈ range φ.toSpaceTime

/-- `x` is regular with a chart of dimension `n` (journal Definition 9.11, `dim x = n`). -/
def HasLocalDimension (x : F.SpaceTime) (n : ℕ) : Prop :=
  ∃ φ : F.RegularChart, φ.dim = n ∧ φ.times ∈ 𝓝[I] (x.time : ℝ) ∧ x ∈ range φ.toSpaceTime

/-- **The local dimension `dim x`** (journal Definition 9.11): the least dimension of a regular
chart at `x`, and `0` at non-regular points. Chart-independence (the paper's remark after
Definition 9.11) is not formalized; once it is, every chart at `x` has this dimension. -/
def localDimension (x : F.SpaceTime) : ℕ :=
  sInf {n | F.HasLocalDimension x n}

/-- **Journal Definition 9.13: the regular part** `R`, the set of regular points. -/
def regularPart : Set F.SpaceTime :=
  {x | F.IsRegularPoint x}

/-- **Journal Definition 9.13: the singular part** `S = X ∖ R`. -/
def singularPart : Set F.SpaceTime :=
  (F.regularPart)ᶜ

end Definitions

variable {F : MetricFlow.{u} I}

theorem mem_regularPart {x : F.SpaceTime} : x ∈ F.regularPart ↔ F.IsRegularPoint x :=
  Iff.rfl

theorem mem_singularPart {x : F.SpaceTime} : x ∈ F.singularPart ↔ ¬ F.IsRegularPoint x :=
  Iff.rfl

theorem isRegularPoint_iff_exists_hasLocalDimension {x : F.SpaceTime} :
    F.IsRegularPoint x ↔ ∃ n, F.HasLocalDimension x n :=
  ⟨fun ⟨φ, hφ, hx⟩ => ⟨φ.dim, φ, rfl, hφ, hx⟩, fun ⟨_, φ, _, hφ, hx⟩ => ⟨φ, hφ, hx⟩⟩

/-- At a regular point, `localDimension` is the dimension of a regular chart. -/
theorem IsRegularPoint.hasLocalDimension_localDimension {x : F.SpaceTime}
    (hx : F.IsRegularPoint x) : F.HasLocalDimension x (F.localDimension x) :=
  Nat.sInf_mem (isRegularPoint_iff_exists_hasLocalDimension.mp hx)

theorem localDimension_le {x : F.SpaceTime} {n : ℕ} (h : F.HasLocalDimension x n) :
    F.localDimension x ≤ n :=
  Nat.sInf_le h

/-- Every image point of a regular chart at an interior time of its interval is regular. -/
theorem RegularChart.isRegularPoint (φ : F.RegularChart) (p : φ.Carrier × φ.times)
    (hp : φ.times ∈ 𝓝[I] (p.2 : ℝ)) : F.IsRegularPoint (φ.toSpaceTime p) :=
  ⟨φ, hp, p, rfl⟩

section Topology

/-- **Journal Theorem 9.12, first assertion: `R` is open** in the natural topology. Around a
regular point, the chart image over the relative interior of `I'` in `I` is an open set of regular
points. -/
theorem isOpen_regularPart (F : MetricFlow.{u} I) : IsOpen F.regularPart := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨φ, hφ, hx⟩
  have hT : Continuous fun z : F.SpaceTime => z.time := continuous_induced_rng.2 F.continuous_time
  let S : Set I := interior ((↑) ⁻¹' φ.times)
  have hS : ∀ z : F.SpaceTime, z.time ∈ S ↔ φ.times ∈ 𝓝[I] (z.time : ℝ) := fun z => by
    rw [mem_interior_iff_mem_nhds, preimage_coe_mem_nhds_subtype]
  have hW : IsOpen (range φ.toSpaceTime ∩ (fun z : F.SpaceTime => z.time) ⁻¹' S) :=
    φ.isOpen_range_toSpaceTime.inter (isOpen_interior.preimage hT)
  refine Filter.mem_of_superset (hW.mem_nhds ⟨hx, (hS x).2 hφ⟩) ?_
  rintro z ⟨hz, hzt⟩
  exact ⟨φ, (hS z).1 hzt, hz⟩

/-- **A regular point is inseparable only from itself.** Its chart image is an open
neighbourhood homeomorphic to the Hausdorff space `M' × I'`. -/
theorem IsRegularPoint.eq_of_inseparable {x z : F.SpaceTime} (hx : F.IsRegularPoint x)
    (h : Inseparable x z) : z = x := by
  obtain ⟨φ, -, p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := (h.mem_open_iff φ.isOpen_range_toSpaceTime).1 ⟨p, rfl⟩
  rw [(φ.isOpenEmbedding_toSpaceTime.isInducing.inseparable_iff.1 h).eq]

/-- **The regular part is Hausdorff** (proof of journal Theorem 9.12(a)). The natural topology
is `R₁` and regular points are inseparable only from themselves. No `H`-concentration is
needed. -/
instance t2Space_regularPart : T2Space F.regularPart := by
  have : T0Space F.regularPart := (t0Space_iff_inseparable _).2 fun a b h =>
    Subtype.ext (a.2.eq_of_inseparable (IsInducing.subtypeVal.inseparable_iff.2 h)).symm
  infer_instance

/-- **Journal Theorem 9.12(e): compact subsets of `R` are closed in `X`.** In the `R₁` natural
topology the closure of a compact set is the union of the inseparability classes of its points,
which are singletons at regular points. -/
theorem isClosed_of_isCompact_of_subset_regularPart {K : Set F.SpaceTime} (hK : IsCompact K)
    (hKR : K ⊆ F.regularPart) : IsClosed K := by
  refine isClosed_of_closure_subset ?_
  rw [hK.closure_eq_biUnion_inseparable]
  refine iUnion₂_subset fun x hx y hxy => ?_
  rw [IsRegularPoint.eq_of_inseparable (hKR hx) hxy]
  exact hx

/-- **Journal Theorem 9.12(e), subspace form:** a subset of `R` that is compact in the subspace
topology of `R` is closed in `X`. -/
theorem isClosed_image_coe_of_isCompact {K : Set F.regularPart} (hK : IsCompact K) :
    IsClosed ((↑) '' K : Set F.SpaceTime) :=
  isClosed_of_isCompact_of_subset_regularPart (hK.image continuous_subtype_val)
    (by rintro _ ⟨y, -, rfl⟩; exact y.2)

end Topology

section Distance

/-- **Journal Theorem 9.12(b), chart-wise: `d_t` is locally the length distance of the chart
metric.** Let `x` be regular at a left-accumulation time `t` of `I` (every time, when `I` is
left-open). Some chart `φ` through `x = φ_t(p)` and an open `U ∋ p` have: `φ_t(U)` is open in
`(X_t, d_t)`, consists of regular points, and `d_t(φ_t a, φ_t b) = d_{g'_t}(a, b)` on `U`. -/
theorem IsRegularPoint.exists_isOpen_image_edist_eq {x : F.SpaceTime} (hx : F.IsRegularPoint x)
    (ht : IsLeftAccumulationTime I x.time) :
    ∃ (φ : F.RegularChart) (hxt : (x.time : ℝ) ∈ φ.times) (p : φ.Carrier) (U : Set φ.Carrier),
      φ.times ∈ 𝓝[I] (x.time : ℝ) ∧ φ.slice ⟨x.time, hxt⟩ p = x.point ∧ IsOpen U ∧ p ∈ U ∧
      IsOpen (φ.slice ⟨x.time, hxt⟩ '' U : Set (F.Slice x.time)) ∧
      (∀ a ∈ U, (⟨x.time, φ.slice ⟨x.time, hxt⟩ a⟩ : F.SpaceTime) ∈ F.regularPart) ∧
      ∀ a ∈ U, ∀ b ∈ U, edist (φ.slice ⟨x.time, hxt⟩ a) (φ.slice ⟨x.time, hxt⟩ b) =
        riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric x.time) a b := by
  obtain ⟨φ, hφ, ⟨p, s⟩, rfl⟩ := hx
  obtain ⟨U₀, hU₀, hiso⟩ := φ.localIsometry s p
  refine ⟨φ, s.2, p, interior U₀, hφ, rfl, isOpen_interior, mem_interior_iff_mem_nhds.2 hU₀,
    ?_, fun a _ => φ.isRegularPoint (a, s) hφ, fun a ha b hb =>
      hiso a (interior_subset ha) b (interior_subset hb)⟩
  have hopen : IsOpen (φ.toSpaceTime '' (interior U₀ ×ˢ univ)) :=
    φ.isOpenEmbedding_toSpaceTime.isOpenMap _ (isOpen_interior.prod isOpen_univ)
  have hpre : (φ.slice s '' interior U₀ : Set (F.Slice _)) =
      (fun y : F.Slice _ => (⟨_, y⟩ : F.SpaceTime)) ⁻¹'
        (φ.toSpaceTime '' (interior U₀ ×ˢ univ)) := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(a, s), ⟨ha, trivial⟩, rfl⟩
    · rintro ⟨⟨a, s'⟩, ⟨ha, -⟩, h⟩
      obtain ⟨rfl, hy⟩ := φ.eq_slice_of_toSpaceTime_eq h
      exact ⟨a, ha, hy⟩
  change IsOpen (φ.slice s '' interior U₀ : Set (F.Slice _))
  rw [hpre]
  exact hopen.preimage (F.continuous_sliceInclusion _ ht)

end Distance

section HeatFlows

/-- The times of `I'' ∩ I'` above some other time of `I'' ∩ I'` form a left-open interval. -/
private theorem lowerTrim_props {A B : Set ℝ} (hA : A.OrdConnected) (hB : B.OrdConnected) :
    let J : Set ℝ := {t | t ∈ A ∧ t ∈ B ∧ ∃ r, r ∈ A ∧ r ∈ B ∧ r < t}
    J.OrdConnected ∧ ∀ t ∈ J, ∃ r ∈ J, r < t := by
  refine ⟨⟨fun a ha b hb t ht => ⟨hA.out ha.1 hb.1 ht, hB.out ha.2.1 hb.2.1 ht, ?_⟩⟩,
    fun t ht => ?_⟩
  · obtain ⟨r, hrA, hrB, hra⟩ := ha.2.2
    exact ⟨r, hrA, hrB, hra.trans_le ht.1⟩
  · obtain ⟨r, hrA, hrB, hrt⟩ := ht.2.2
    have hm : (r + t) / 2 ∈ Icc r t := ⟨by linarith, by linarith⟩
    exact ⟨(r + t) / 2, ⟨hA.out hrA ht.1 hm, hB.out hrB ht.2.1 hm, r, hrA, hrB, by linarith⟩,
      by linarith⟩

/-- The times of `I'' ∩ I'` below some other time of `I'' ∩ I'` form a right-open interval. -/
private theorem upperTrim_props {A B : Set ℝ} (hA : A.OrdConnected) (hB : B.OrdConnected) :
    let J : Set ℝ := {t | t ∈ A ∧ t ∈ B ∧ ∃ r, r ∈ A ∧ r ∈ B ∧ t < r}
    J.OrdConnected ∧ ∀ t ∈ J, ∃ r ∈ J, t < r := by
  refine ⟨⟨fun a ha b hb t ht => ⟨hA.out ha.1 hb.1 ht, hB.out ha.2.1 hb.2.1 ht, ?_⟩⟩,
    fun t ht => ?_⟩
  · obtain ⟨r, hrA, hrB, hbr⟩ := hb.2.2
    exact ⟨r, hrA, hrB, ht.2.trans_lt hbr⟩
  · obtain ⟨r, hrA, hrB, htr⟩ := ht.2.2
    have hm : (t + r) / 2 ∈ Icc t r := ⟨by linarith, by linarith⟩
    exact ⟨(t + r) / 2, ⟨hA.out ht.1 hrA hm, hB.out ht.2.1 hrB hm, r, hrA, hrB, by linarith⟩,
      by linarith⟩

/-- **Journal Theorem 9.12(c), chart-wise.** Let `φ` be a regular chart and `u` a uniformly
bounded heat flow on `X` over an interval `I'' ⊆ I`. On every `[c, d] ⊆ I'' ∩ I'` with an earlier
time `s < c` of `I'' ∩ I'`, every family `v` with `v_t = u_t ∘ φ_t` on `I'' ∩ I'` solves
`□ v = (∂_t - Δ_{g'_t}) v = 0` classically. -/
theorem RegularChart.isHeatOn_of_heatFlow (φ : F.RegularChart) {I'' : Set ℝ} (hI'' : I'' ⊆ I)
    (hcon : I''.OrdConnected) (u : (F.restrict hI'').HeatFlow)
    (hu : ∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) (v : ℝ → φ.Carrier → ℝ)
    (hv : ∀ (t : ℝ) (ht : t ∈ I'') (ht' : t ∈ φ.times) (y : φ.Carrier),
      v t y = u.value ⟨t, ht⟩ (φ.slice ⟨t, ht'⟩ y))
    {s c d : ℝ} (hs : s ∈ I'') (hs' : s ∈ φ.times) (hsc : s < c) (hd : d ∈ I'')
    (hd' : d ∈ φ.times) (hcd : c ≤ d) :
    IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily φ.metric) v := by
  obtain ⟨hJc, hJl⟩ := lowerTrim_props hcon φ.ordConnected_times
  set J : Set ℝ := {t | t ∈ I'' ∧ t ∈ φ.times ∧ ∃ r, r ∈ I'' ∧ r ∈ φ.times ∧ r < t} with hJdef
  have hJI'' : J ⊆ I'' := fun t ht => ht.1
  have hJ : J ⊆ φ.times := fun t ht => ht.2.1
  have hcm : c ∈ Icc s d := ⟨hsc.le, hcd⟩
  have hcJ : c ∈ J := ⟨hcon.out hs hd hcm, φ.ordConnected_times.out hs' hd' hcm, s, hs, hs', hsc⟩
  have hdJ : d ∈ J := ⟨hd, hd', s, hs, hs', hsc.trans_le hcd⟩
  obtain ⟨C, hC⟩ := hu
  exact φ.heat J hJ hJc hJl (u.restrict (F.restrict hI'') hJI'')
    ⟨C, fun t y => hC ⟨t, hJI'' t.2⟩ y⟩ v (fun t ht y => hv t ht.1 ht.2.1 y) c hcJ d hdJ hcd

/-- A neighbourhood of `t₀` in `I` meets every interval `B ⊆ I` through `t₀` strictly before
`t₀`, if `B` has an earlier time. -/
theorem exists_lt_mem_of_mem_nhdsWithin {A B : Set ℝ} (hB : B.OrdConnected) {t₀ : ℝ}
    (hA : A ∈ 𝓝[I] t₀) (hBI : B ⊆ I) (ht₀ : t₀ ∈ B) {r : ℝ} (hr : r ∈ B) (hrt : r < t₀) :
    ∃ s ∈ B, s ∈ A ∧ s < t₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hA
  have hm : max r (t₀ - ε / 2) ∈ Icc r t₀ := ⟨le_max_left _ _, max_le hrt.le (by linarith)⟩
  have hsB := hB.out hr ht₀ hm
  refine ⟨_, hsB, hball ⟨?_, hBI hsB⟩, max_lt hrt (by linarith)⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor
  · linarith [le_max_right r (t₀ - ε / 2)]
  · linarith [hm.2]

/-- A neighbourhood of `t₀` in `I` meets every interval `B ⊆ I` through `t₀` strictly after
`t₀`, if `B` has a later time. -/
theorem exists_gt_mem_of_mem_nhdsWithin {A B : Set ℝ} (hB : B.OrdConnected) {t₀ : ℝ}
    (hA : A ∈ 𝓝[I] t₀) (hBI : B ⊆ I) (ht₀ : t₀ ∈ B) {r : ℝ} (hr : r ∈ B) (htr : t₀ < r) :
    ∃ s ∈ B, s ∈ A ∧ t₀ < s := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hA
  have hm : min r (t₀ + ε / 2) ∈ Icc t₀ r := ⟨le_min htr.le (by linarith), min_le_left _ _⟩
  have hsB := hB.out ht₀ hr hm
  refine ⟨_, hsB, hball ⟨?_, hBI hsB⟩, lt_min htr (by linarith)⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor
  · linarith [hm.1]
  · linarith [min_le_right r (t₀ + ε / 2)]

/-- The time of a point in the image of a regular chart lies in the chart's interval. -/
theorem RegularChart.time_mem_times_of_mem_range (φ : F.RegularChart) {x : F.SpaceTime}
    (hx : x ∈ range φ.toSpaceTime) : (x.time : ℝ) ∈ φ.times := by
  obtain ⟨p, rfl⟩ := hx
  exact p.2.2

/-- **Journal Theorem 9.12(c) at a regular point.** Let `u` be a uniformly bounded heat flow on
`X` over an interval `I'' ⊆ I` containing `t(x)` and an earlier time (for example a left-open
`I''`), and `x` regular. Some chart `φ` through `x` and a time `c < t(x)` of `I'' ∩ I'` have:
every family `v` with `v_t = u_t ∘ φ_t` on `I'' ∩ I'` solves `□ v = 0` classically on every
`[c, d] ⊆ I'' ∩ I'`. In particular `u ∘ φ` is jointly smooth near `x` unless `t(x)` is the last
time of `I'' ∩ I'`, where it is continuous with smooth slices. -/
theorem IsRegularPoint.exists_isHeatOn {x : F.SpaceTime} (hx : F.IsRegularPoint x)
    {I'' : Set ℝ} (hI'' : I'' ⊆ I) (hcon : I''.OrdConnected) (hxI : (x.time : ℝ) ∈ I'')
    (hleft : ∃ s ∈ I'', s < x.time) (u : (F.restrict hI'').HeatFlow)
    (hu : ∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) :
    ∃ φ : F.RegularChart, φ.times ∈ 𝓝[I] (x.time : ℝ) ∧ x ∈ range φ.toSpaceTime ∧
      ∃ c, c ∈ I'' ∧ c ∈ φ.times ∧ c < x.time ∧
        ∀ v : ℝ → φ.Carrier → ℝ, (∀ (t : ℝ) (ht : t ∈ I'') (ht' : t ∈ φ.times) (y : φ.Carrier),
          v t y = u.value ⟨t, ht⟩ (φ.slice ⟨t, ht'⟩ y)) →
        ∀ d, d ∈ I'' → d ∈ φ.times → ∀ hcd : c ≤ d,
          IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily φ.metric) v := by
  obtain ⟨φ, hφ, hxφ⟩ := hx
  have hxt := φ.time_mem_times_of_mem_range hxφ
  obtain ⟨s₀, hs₀, hs₀x⟩ := hleft
  obtain ⟨s, hs, hs', hsx⟩ := exists_lt_mem_of_mem_nhdsWithin hcon hφ hI'' hxI hs₀ hs₀x
  have hm : (s + x.time) / 2 ∈ Icc s (x.time : ℝ) := ⟨by linarith, by linarith⟩
  refine ⟨φ, hφ, hxφ, (s + x.time) / 2, hcon.out hs hxI hm,
    φ.ordConnected_times.out hs' hxt hm, by linarith, fun v hv d hd hd' hcd => ?_⟩
  exact φ.isHeatOn_of_heatFlow hI'' hcon u hu v hv hs hs' (by linarith) hd hd' hcd

/-- **Journal Theorem 9.12(d), chart-wise.** Let `φ` be a regular chart and `μ` a conjugate heat
flow on `X` over an interval `I'' ⊆ I`. Some `v ≥ 0` has, at every time `t` of `I'' ∩ I'` with a
later time of `I'' ∩ I'`, `φ_t^* μ_t = v_t dg'_t`, and `v` solves
`□* v = (-∂_t - Δ_{g'_t} + R) v = 0` classically on every `[c, d] ⊆ I'' ∩ I'` with a later time
`d < r` of `I'' ∩ I'`. -/
theorem RegularChart.exists_conjugateDensity (φ : F.RegularChart) {I'' : Set ℝ} (hI'' : I'' ⊆ I)
    (hcon : I''.OrdConnected) (μ : (F.restrict hI'').ConjugateHeatFlow) :
    ∃ v : ℝ → φ.Carrier → ℝ,
      (∀ t, t ∈ I'' → t ∈ φ.times → (∃ r, r ∈ I'' ∧ r ∈ φ.times ∧ t < r) → ∀ y, 0 ≤ v t y) ∧
      (∀ (t : ℝ) (ht : t ∈ I'') (ht' : t ∈ φ.times), (∃ r, r ∈ I'' ∧ r ∈ φ.times ∧ t < r) →
        Measure.comap (φ.slice ⟨t, ht'⟩) (μ.probability ⟨t, ht⟩).toMeasure =
          (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity
            fun y => ENNReal.ofReal (v t y)) ∧
      ∀ c d, c ∈ I'' → c ∈ φ.times → d ∈ I'' → d ∈ φ.times →
        (∃ r, r ∈ I'' ∧ r ∈ φ.times ∧ d < r) → c ≤ d → IsConjugateHeatOn φ.metric c d v := by
  obtain ⟨hJc, hJr⟩ := upperTrim_props hcon φ.ordConnected_times
  set J : Set ℝ := {t | t ∈ I'' ∧ t ∈ φ.times ∧ ∃ r, r ∈ I'' ∧ r ∈ φ.times ∧ t < r} with hJdef
  have hJI'' : J ⊆ I'' := fun t ht => ht.1
  have hJ : J ⊆ φ.times := fun t ht => ht.2.1
  obtain ⟨v, hv0, hvμ, hveq⟩ := φ.conjugate J hJ hJc hJr (μ.restrict (F.restrict hI'') hJI'')
  refine ⟨v, fun t ht ht' hr => hv0 t ⟨ht, ht', hr⟩, fun t ht ht' hr => hvμ t ⟨ht, ht', hr⟩,
    fun c d hc hc' hd hd' hr hcd => hveq c ?_ d ⟨hd, hd', hr⟩ hcd⟩
  obtain ⟨r, hrI, hrφ, hdr⟩ := hr
  exact ⟨hc, hc', r, hrI, hrφ, hcd.trans_lt hdr⟩

/-- **Journal Theorem 9.12(d) at a regular point.** Let `μ` be a conjugate heat flow on `X` over
an interval `I'' ⊆ I` containing `t(x)` and a later time (for example a right-open `I''`), and
`x` regular. Some chart `φ` through `x`, a time `d > t(x)` of `I'' ∩ I'` and `v ≥ 0` have:
`φ_t^* μ_t = v_t dg'_t` at every time `t ≤ d` of `I'' ∩ I'`, and `v` solves `□* v = 0`
classically on every `[c, d] ⊆ I'' ∩ I'`. -/
theorem IsRegularPoint.exists_conjugateDensity {x : F.SpaceTime} (hx : F.IsRegularPoint x)
    {I'' : Set ℝ} (hI'' : I'' ⊆ I) (hcon : I''.OrdConnected) (hxI : (x.time : ℝ) ∈ I'')
    (hright : ∃ r ∈ I'', (x.time : ℝ) < r) (μ : (F.restrict hI'').ConjugateHeatFlow) :
    ∃ φ : F.RegularChart, φ.times ∈ 𝓝[I] (x.time : ℝ) ∧ x ∈ range φ.toSpaceTime ∧
      ∃ d, d ∈ I'' ∧ d ∈ φ.times ∧ (x.time : ℝ) < d ∧ ∃ v : ℝ → φ.Carrier → ℝ,
        (∀ t, t ∈ I'' → t ∈ φ.times → t ≤ d → ∀ y, 0 ≤ v t y) ∧
        (∀ (t : ℝ) (ht : t ∈ I'') (ht' : t ∈ φ.times), t ≤ d →
          Measure.comap (φ.slice ⟨t, ht'⟩) (μ.probability ⟨t, ht⟩).toMeasure =
            (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity
              fun y => ENNReal.ofReal (v t y)) ∧
        ∀ c, c ∈ I'' → c ∈ φ.times → c ≤ d → IsConjugateHeatOn φ.metric c d v := by
  obtain ⟨φ, hφ, hxφ⟩ := hx
  have hxt := φ.time_mem_times_of_mem_range hxφ
  obtain ⟨r₀, hr₀, hxr₀⟩ := hright
  obtain ⟨r, hr, hr', hxr⟩ := exists_gt_mem_of_mem_nhdsWithin hcon hφ hI'' hxI hr₀ hxr₀
  have hm : (x.time + r) / 2 ∈ Icc (x.time : ℝ) r := ⟨by linarith, by linarith⟩
  have hdr : (x.time + r) / 2 < r := by linarith
  obtain ⟨v, hv0, hvμ, hveq⟩ := φ.exists_conjugateDensity hI'' hcon μ
  refine ⟨φ, hφ, hxφ, (x.time + r) / 2, hcon.out hxI hr hm,
    φ.ordConnected_times.out hxt hr' hm, by linarith, v,
    fun t ht ht' htd => hv0 t ht ht' ⟨r, hr, hr', htd.trans_lt hdr⟩,
    fun t ht ht' htd => hvμ t ht ht' ⟨r, hr, hr', htd.trans_lt hdr⟩,
    fun c hc hc' hcd => hveq c _ hc hc' (hcon.out hxI hr hm)
      (φ.ordConnected_times.out hxt hr' hm) ⟨r, hr, hr', hdr⟩ hcd⟩

end HeatFlows

end Bamler.MetricFlow

end
