/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.RicciFlow
import Mathlib.Geometry.Manifold.Instances.Real
import DifferentialGeometry.Geometry.Metric.Distance.Basic

/-!
# Ricci flow spacetimes

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.1:
journal Definition 9.1 (Ricci flow spacetime, after Kleiner–Lott), Definition 9.2 (distances,
balls and lengths in a time slice), Definition 9.3 (survival `x(t')`), Definition 9.4 (time
slices and slabs of a subset), Definition 9.5 (product domains) and Definition 9.6 (parabolic
neighbourhoods, unscathed, parabolic balls).

## Encoding of Definition 9.1

The paper's `𝓜` is a disjoint union of smooth manifolds with boundary, of possibly different
dimensions, with a time function `𝔱 : 𝓜 → I` without critical points, `𝔱(∂𝓜) ⊂ ∂I`, a time vector
field `∂_𝔱` with `∂_𝔱 𝔱 = 1`, and a metric `g` on `ker d𝔱` with `ℒ_{∂_𝔱} g = -2 Ric(g)`. A Mathlib
manifold has one model space, so a space with components of different dimensions is not a
Mathlib manifold, and Mathlib has no level-set submanifolds on which to state `Ric(g_t)`.

We encode a Ricci flow spacetime structure on a topological space `𝓜` by a **time function and
an atlas of `∂_𝔱`-compatible product charts** (`RicciFlowSpacetime`):
- a product chart (`SpacetimeChart`) is an `n`-manifold `M'` without boundary (model `𝓡 n`,
  Hausdorff, σ-compact), an interval `I' ⊆ I` open in `I`, a smooth Ricci flow `(g'_s)_{s ∈ I'}`
  on `M'` (`RicciFlow.Geometry.IsRicciFlowOn`, as in `RegularChart`), and an open embedding
  `φ : M' × I' → 𝓜` with `𝔱(φ(y, s)) = s`; the dimension `n` depends on the chart;
- two charts are compatible (`SpacetimeChart.Compatible`) when near every pair of chart points
  with the same image the transition is `(y, s) ↦ (χ(y), s)` for a smooth local diffeomorphism
  `χ` with `χ^* g'_{2,s} = g'_{1,s}` at every nearby time `s`: transitions are smooth,
  time-preserving, `∂_𝔱`-preserving and slice-wise isometric;
- the atlas covers `𝓜`, its charts are pairwise compatible, `𝓜` is Hausdorff, `I` is an
  interval, and `I` is non-degenerate if `𝓜 ≠ ∅`. The last condition is "`𝔱` has no critical
  points": over a non-degenerate `I` a nonempty chart interval open in `I` is non-degenerate, so
  `𝔱`, the projection to it, is a submersion; over a one-point `I` every point is critical, so
  `𝓜 = ∅` there.

Why this is Definition 9.1 (a mathematical argument, not formalized):
- *From the paper to the atlas.* Slices of a Ricci flow spacetime have no boundary: at an
  interior point `𝔱` is a submersion and hence open, so `𝓜_{min I} ⊂ ∂𝓜`, and together with
  `𝔱(∂𝓜) ⊂ ∂I` this makes `∂𝓜` the union of the slices over the ends of `I` that lie in `I`.
  Flowing an open subset of a slice along `∂_𝔱` for a short time (inward at `min I`) gives a
  product chart; the metric `g` read in it is a smooth Ricci flow by `ℒ_{∂_𝔱} g = -2 Ric`. Two
  such charts differ by `(y, s) ↦ (χ(y), s)` since both are flows of `∂_𝔱`, and `χ` is an
  isometry since both carry `g`.
- *From the atlas to the paper.* The product charts are a smooth atlas of a manifold with
  boundary, components of different dimensions allowed; `𝔱` is the projection to `I'` (no
  critical points), `∂_𝔱` is `∂/∂s` (well defined since transitions preserve it), and `g` is
  `g'_s` on `ker d𝔱 = TM'` (well defined since transitions are isometric). The boundary of
  `M' × I'` lies over the closed ends of `I'`, which are ends of `I` because `I'` is open in
  `I`; so `𝔱(∂𝓜) ⊂ ∂I`.

Disclosed choices:
- The atlas is data (as in Mathlib's `ChartedSpace`), not a maximal atlas; derived notions are
  read in the atlas. Their independence of the atlas within an equivalence class (for example,
  that adding a compatible chart does not change `d_{g_t}`) uses that smooth isometries preserve
  lengths of curves, which is not formalized.
- Hausdorffness is a field. Second countability (part of "manifold" in the paper; Theorem 9.12
  proves it for the regular part) is not a field; consumers add `[SecondCountableTopology 𝓜]`.
- `I'` is open in `I` (`times_mem_nhdsWithin`); a chart over a half-open `I'` whose closed end
  is interior to `I` would create boundary at an interior time.

## Definitions 9.2–9.6

- `sliceEDist t x y` (Definition 9.2): the distance `d_{g_t}` in the slice `(𝓜_t, g_t)`, with
  values in `[0, ∞]` (the journal adds that it is infinite between components). It is the
  chain distance of the atlas: the infimum over finite chains `x = z_0, …, z_k = y` in which
  consecutive points lie in one chart slice `φ(M' × {t})` of the sum of the chart distances
  `d_{g'_t}` (`riemannianEDistOf`, Mathlib's `Manifold.riemannianEDist`). That this is the
  length distance of the glued slice is not formalized: a curve of `𝓜_t` splits into pieces
  inside chart slices, each at least as long as the chart distance of its ends, and chart slices
  are isometric to open pieces of `(𝓜_t, g_t)`. `SliceSpace t` is `𝓜_t` with this extended
  distance, `sliceBall x r` the ball `B_{g_t}(x, r)`, and `sliceLength` the length of a path in
  a slice, its variation for `d_{g_t}` (that this is the Riemannian length of piecewise `C¹`
  paths is not formalized).
- `IsWorldlineOn γ T`, `SurvivesTo x t' y`, `survivalTimes x`, `survivalPoint x t'`
  (Definition 9.3): integral curves of `∂_𝔱` are the curves that are locally `s ↦ φ(y, s)` in a
  chart; `x` survives until `t'` with `x(t') = y` when such a curve over the segment between
  `𝔱(x)` and `t'` runs from `x` to `y`. The point `x(t')` is unique
  (`SurvivesTo.unique`), so `survivalPoint` is well defined on `survivalTimes x = I'_x`.
- `SetSurvives S t'`, `survivalImage S t'` (Definition 9.3, `S(t')`).
- `slice`, `slab` (Definition 9.1) and `sliceOf S t = S_t`, `slabOf S J = S_J` (Definition 9.4).
- `IsProductDomain S J` (Definition 9.5).
- `parabolicNbhd x A T⁻ T⁺`, `IsUnscathed x A T⁻ T⁺`, `parabolicBall`,
  `backwardParabolicBall`, `forwardParabolicBall` (Definition 9.6).
-/

open Set Filter Topology
open DifferentialGeometry
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RicciFlow.Geometry

universe u

section Charts

variable (I : Set ℝ) (𝓜 : Type u) [TopologicalSpace 𝓜] (time : 𝓜 → ℝ)

/-- **A product chart of a Ricci flow spacetime** (journal Definition 9.1, encoding): an
`n`-manifold `M'` without boundary, an interval `I' ⊆ I` open in `I`, a smooth Ricci flow
`(g'_s)_{s ∈ I'}` on `M'`, and an open embedding `φ : M' × I' → 𝓜` that preserves time. -/
structure SpacetimeChart where
  /-- The dimension `n` of the chart manifold `M'` (of the time slices). -/
  dim : ℕ
  /-- The chart manifold `M'`. -/
  Carrier : Type u
  /-- The topology of `M'`. -/
  [topologicalSpace : TopologicalSpace Carrier]
  /-- The charts of `M'`, modelled on `ℝⁿ`. -/
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin dim)) Carrier]
  /-- `M'` is a smooth manifold without boundary. -/
  [isManifold : IsManifold (𝓡 dim) ∞ Carrier]
  /-- `M'` is Hausdorff. -/
  [t2Space : T2Space Carrier]
  /-- `M'` is σ-compact. -/
  [sigmaCompactSpace : SigmaCompactSpace Carrier]
  /-- The time interval `I'`. -/
  times : Set ℝ
  /-- `I'` is an interval. -/
  ordConnected_times : times.OrdConnected
  /-- `I' ⊆ I`. -/
  times_subset : times ⊆ I
  /-- `I'` is open in `I`. -/
  times_mem_nhdsWithin : ∀ t ∈ times, times ∈ 𝓝[I] t
  /-- The metrics `g'_s` of the chart's Ricci flow. -/
  metric : ℝ → SmoothRiemannianMetric (𝓡 dim) Carrier
  /-- `(M', (g'_s)_{s ∈ I'})` is a smooth Ricci flow. -/
  isRicciFlowOn : IsRicciFlowOn metric times
  /-- The chart map `φ : M' × I' → 𝓜`. -/
  toFun : Carrier × times → 𝓜
  /-- `φ` is a homeomorphism onto an open subset of `𝓜`. -/
  isOpenEmbedding : IsOpenEmbedding toFun
  /-- `φ` preserves time: `𝔱(φ(y, s)) = s`. -/
  time_toFun : ∀ p, time (toFun p) = p.2

attribute [instance] SpacetimeChart.topologicalSpace SpacetimeChart.chartedSpace
  SpacetimeChart.isManifold SpacetimeChart.t2Space SpacetimeChart.sigmaCompactSpace

variable {I 𝓜 time}

namespace SpacetimeChart

instance : CoeFun (SpacetimeChart I 𝓜 time) fun φ => φ.Carrier × φ.times → 𝓜 :=
  ⟨SpacetimeChart.toFun⟩

theorem time_apply (φ : SpacetimeChart I 𝓜 time) (p : φ.Carrier × φ.times) :
    time (φ p) = p.2 :=
  φ.time_toFun p

theorem time_eq_of_apply_eq (φ : SpacetimeChart I 𝓜 time) {p : φ.Carrier × φ.times} {x : 𝓜}
    (h : φ p = x) : time x = p.2 :=
  h ▸ φ.time_toFun p

theorem injective (φ : SpacetimeChart I 𝓜 time) : Function.Injective φ :=
  φ.isOpenEmbedding.injective

theorem isOpen_range (φ : SpacetimeChart I 𝓜 time) : IsOpen (range φ) :=
  φ.isOpenEmbedding.isOpen_range

theorem continuous (φ : SpacetimeChart I 𝓜 time) : Continuous φ :=
  φ.isOpenEmbedding.continuous

/-- **Compatibility of two product charts** (journal Definition 9.1, encoding): near every pair
of chart points `p`, `q` with `φ p = ψ q`, the transition is `(y, s) ↦ (χ(y), s)` on `U × J`,
where `U` is an open neighbourhood of `p.1`, `J` a neighbourhood of the time of `p` in `I`
contained in both time intervals, and `χ` a smooth local diffeomorphism on `U` with `χ(p.1) = q.1`
that pulls `g'_{ψ,s}` back to `g'_{φ,s}` for every `s ∈ J`. -/
def Compatible (φ ψ : SpacetimeChart I 𝓜 time) : Prop :=
  ∀ (p : φ.Carrier × φ.times) (q : ψ.Carrier × ψ.times), φ p = ψ q →
    ∃ (χ : φ.Carrier → ψ.Carrier) (U : Set φ.Carrier) (J : Set ℝ),
      IsOpen U ∧ p.1 ∈ U ∧ χ p.1 = q.1 ∧ J ∈ 𝓝[I] (p.2 : ℝ) ∧ J ⊆ φ.times ∧ J ⊆ ψ.times ∧
      IsLocalDiffeomorphOn (𝓡 φ.dim) (𝓡 ψ.dim) ∞ χ U ∧
      (∀ s ∈ J, ∀ y ∈ U, ∀ v w : TangentSpace (𝓡 φ.dim) y,
        (ψ.metric s).inner (χ y) (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ y v)
          (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ y w) = (φ.metric s).inner y v w) ∧
      ∀ y ∈ U, ∀ (s : ℝ) (hφ : s ∈ φ.times) (hψ : s ∈ ψ.times), s ∈ J →
        φ (y, ⟨s, hφ⟩) = ψ (χ y, ⟨s, hψ⟩)

/-- **Every product chart is compatible with itself**: the transition is the identity. -/
theorem compatible_self (φ : SpacetimeChart I 𝓜 time) : φ.Compatible φ := by
  intro p q hpq
  obtain rfl : p = q := φ.injective hpq
  refine ⟨id, univ, φ.times, isOpen_univ, mem_univ _, rfl, φ.times_mem_nhdsWithin _ p.2.2,
    subset_rfl, subset_rfl, ?_, ?_, fun y _ s _ _ _ => rfl⟩
  · exact (Diffeomorph.refl (𝓡 φ.dim) φ.Carrier ∞).isLocalDiffeomorph.isLocalDiffeomorphOn univ
  · intro s _ y _ v w
    rw [mfderiv_id]
    rfl

end SpacetimeChart

end Charts

/-- **Journal Definition 9.1: a Ricci flow spacetime over an interval `I`** on the topological
space `𝓜`: a time function `𝔱 : 𝓜 → ℝ` and an atlas of pairwise compatible product charts
(`SpacetimeChart`) covering `𝓜`; `𝓜` is Hausdorff, `I` is an interval, and `I` is non-degenerate
if `𝓜` is nonempty (`𝔱` has no critical points). See the module docstring for why this is the
paper's `(𝓜, 𝔱, ∂_𝔱, g)`. -/
structure RicciFlowSpacetime (I : Set ℝ) (𝓜 : Type u) [TopologicalSpace 𝓜] where
  /-- The time function `𝔱`. -/
  time : 𝓜 → ℝ
  /-- The atlas of product charts. -/
  atlas : Set (SpacetimeChart I 𝓜 time)
  /-- The atlas covers `𝓜`. -/
  exists_mem_range : ∀ x, ∃ φ ∈ atlas, x ∈ range φ
  /-- The charts of the atlas are pairwise compatible. -/
  compatible : ∀ φ ∈ atlas, ∀ ψ ∈ atlas, φ.Compatible ψ
  /-- `𝓜` is Hausdorff. -/
  t2Space : T2Space 𝓜
  /-- `I` is an interval. -/
  ordConnected : I.OrdConnected
  /-- `𝔱` has no critical points: a nonempty spacetime lives over a non-degenerate interval. -/
  nontrivial : Nonempty 𝓜 → I.Nontrivial

namespace RicciFlowSpacetime

/-- **A Ricci flow spacetime with a single chart** covering the Hausdorff space `𝓜`, over an
interval that is non-degenerate if `𝓜` is nonempty. -/
def ofChart {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] [T2Space 𝓜] {time : 𝓜 → ℝ}
    (φ : SpacetimeChart I 𝓜 time) (hφ : range φ = univ) (hI : I.OrdConnected)
    (hIn : Nonempty 𝓜 → I.Nontrivial) : RicciFlowSpacetime I 𝓜 where
  time := time
  atlas := {φ}
  exists_mem_range x := ⟨φ, rfl, hφ ▸ mem_univ x⟩
  compatible ψ hψ χ hχ := by
    rw [mem_singleton_iff] at hψ hχ
    rw [hψ, hχ]
    exact φ.compatible_self
  t2Space := inferInstance
  ordConnected := hI
  nontrivial := hIn

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜)

/-- A chart of the atlas through `x`. -/
def chartAt (x : 𝓜) : SpacetimeChart I 𝓜 𝓢.time :=
  (𝓢.exists_mem_range x).choose

theorem chartAt_mem_atlas (x : 𝓜) : 𝓢.chartAt x ∈ 𝓢.atlas :=
  (𝓢.exists_mem_range x).choose_spec.1

theorem mem_range_chartAt (x : 𝓜) : x ∈ range (𝓢.chartAt x) :=
  (𝓢.exists_mem_range x).choose_spec.2

/-- The time function takes values in `I`. -/
theorem time_mem (x : 𝓜) : 𝓢.time x ∈ I := by
  obtain ⟨p, hp⟩ := 𝓢.mem_range_chartAt x
  rw [(𝓢.chartAt x).time_eq_of_apply_eq hp]
  exact (𝓢.chartAt x).times_subset p.2.2

@[simp] theorem time_chart_apply (φ : SpacetimeChart I 𝓜 𝓢.time) (p : φ.Carrier × φ.times) :
    𝓢.time (φ p) = p.2 :=
  φ.time_toFun p

/-- The time function is continuous. -/
theorem continuous_time : Continuous 𝓢.time := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨p, hp⟩ := 𝓢.mem_range_chartAt x
  have hcomp : 𝓢.time ∘ (𝓢.chartAt x) = fun q => (q.2 : ℝ) :=
    funext fun q => (𝓢.chartAt x).time_apply q
  have h : ContinuousAt (𝓢.time ∘ (𝓢.chartAt x)) p := by
    rw [hcomp]
    exact (continuous_subtype_val.comp continuous_snd).continuousAt
  have h' := ((𝓢.chartAt x).isOpenEmbedding.continuousAt_iff).1 h
  rwa [show (𝓢.chartAt x).toFun p = x from hp] at h'

section Slices

/-- **The time-`t` slice** `𝓜_t = 𝔱⁻¹(t)` (journal Definition 9.1). -/
def slice (t : ℝ) : Set 𝓜 :=
  𝓢.time ⁻¹' {t}

/-- **The time slab** `𝓜_{J} = 𝔱⁻¹(J)` (journal Definition 9.1). -/
def slab (J : Set ℝ) : Set 𝓜 :=
  𝓢.time ⁻¹' J

@[simp] theorem mem_slice {t : ℝ} {x : 𝓜} : x ∈ 𝓢.slice t ↔ 𝓢.time x = t :=
  Iff.rfl

@[simp] theorem mem_slab {J : Set ℝ} {x : 𝓜} : x ∈ 𝓢.slab J ↔ 𝓢.time x ∈ J :=
  Iff.rfl

theorem isClosed_slice (t : ℝ) : IsClosed (𝓢.slice t) :=
  isClosed_singleton.preimage 𝓢.continuous_time

/-- **Journal Definition 9.4: the time-`t` slice of a subset**, `S_t := S ∩ 𝓜_t`. -/
def sliceOf (S : Set 𝓜) (t : ℝ) : Set 𝓜 :=
  S ∩ 𝓢.slice t

/-- **Journal Definition 9.4: the time slab of a subset**, `S_{J} := S ∩ 𝓜_{J}`. -/
def slabOf (S : Set 𝓜) (J : Set ℝ) : Set 𝓜 :=
  S ∩ 𝓢.slab J

end Slices

section Distance

/-- The one-chart distance at time `t`: the infimum, over charts of the atlas in whose time-`t`
slice both `x` and `y` lie, of the chart distance `d_{g'_t}`; `⊤` if there is no such chart. -/
def chartSliceEDist (t : ℝ) (x y : 𝓜) : ℝ≥0∞ :=
  ⨅ (φ ∈ 𝓢.atlas) (a : φ.Carrier) (b : φ.Carrier) (s : φ.times) (_ : (s : ℝ) = t)
    (_ : φ (a, s) = x) (_ : φ (b, s) = y), riemannianEDistOf (φ.metric t) a b

/-- The length of the chain `x, z_1, …, z_k, y` at time `t`: the sum of the one-chart distances
of consecutive points. -/
def chainEDist (t : ℝ) : 𝓜 → List 𝓜 → 𝓜 → ℝ≥0∞
  | x, [], y => 𝓢.chartSliceEDist t x y
  | x, z :: l, y => 𝓢.chartSliceEDist t x z + chainEDist t z l y

/-- **Journal Definition 9.2: the distance `d_{g_t}`** in the slice `(𝓜_t, g_t)`, with values in
`[0, ∞]`: the infimum of the lengths of finite chains from `x` to `y` whose consecutive points lie
in one chart slice. -/
def sliceEDist (t : ℝ) (x y : 𝓜) : ℝ≥0∞ :=
  ⨅ l : List 𝓜, 𝓢.chainEDist t x l y

theorem chartSliceEDist_le {t : ℝ} {φ : SpacetimeChart I 𝓜 𝓢.time} (hφ : φ ∈ 𝓢.atlas)
    (a b : φ.Carrier) (s : φ.times) (hs : (s : ℝ) = t) :
    𝓢.chartSliceEDist t (φ (a, s)) (φ (b, s)) ≤ riemannianEDistOf (φ.metric t) a b :=
  iInf₂_le_of_le φ hφ <| iInf_le_of_le a <| iInf_le_of_le b <| iInf_le_of_le s <|
    iInf_le_of_le hs <| iInf_le_of_le rfl <| iInf_le_of_le rfl le_rfl

theorem chartSliceEDist_comm (t : ℝ) (x y : 𝓜) :
    𝓢.chartSliceEDist t x y = 𝓢.chartSliceEDist t y x := by
  refine le_antisymm ?_ ?_ <;>
  · refine le_iInf₂ fun φ hφ => le_iInf fun a => le_iInf fun b => le_iInf fun s =>
      le_iInf fun hs => le_iInf fun ha => le_iInf fun hb => ?_
    rw [riemannianEDistOf_comm]
    subst ha hb
    exact 𝓢.chartSliceEDist_le hφ b a s hs

theorem chartSliceEDist_self {t : ℝ} {x : 𝓜} (hx : 𝓢.time x = t) :
    𝓢.chartSliceEDist t x x = 0 := by
  obtain ⟨p, hp⟩ := 𝓢.mem_range_chartAt x
  have hs : (p.2 : ℝ) = t := by rw [← hx, (𝓢.chartAt x).time_eq_of_apply_eq hp]
  refine le_antisymm ?_ bot_le
  calc 𝓢.chartSliceEDist t x x = 𝓢.chartSliceEDist t ((𝓢.chartAt x) (p.1, p.2))
        ((𝓢.chartAt x) (p.1, p.2)) := by rw [hp]
    _ ≤ riemannianEDistOf ((𝓢.chartAt x).metric t) p.1 p.1 :=
        𝓢.chartSliceEDist_le (𝓢.chartAt_mem_atlas x) _ _ _ hs
    _ = 0 := riemannianEDistOf_self _ _

theorem chainEDist_append (t : ℝ) (x : 𝓜) (l₁ : List 𝓜) (y : 𝓜) (l₂ : List 𝓜) (z : 𝓜) :
    𝓢.chainEDist t x (l₁ ++ y :: l₂) z = 𝓢.chainEDist t x l₁ y + 𝓢.chainEDist t y l₂ z := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons w l ih => simp only [List.cons_append, chainEDist, ih, add_assoc]

theorem chainEDist_reverse (t : ℝ) (x : 𝓜) (l : List 𝓜) (y : 𝓜) :
    𝓢.chainEDist t y l.reverse x = 𝓢.chainEDist t x l y := by
  induction l generalizing x with
  | nil => exact 𝓢.chartSliceEDist_comm t y x
  | cons w l ih =>
    rw [List.reverse_cons, chainEDist_append, ih, chainEDist, chainEDist,
      𝓢.chartSliceEDist_comm t w x, add_comm]

theorem sliceEDist_le_chartSliceEDist (t : ℝ) (x y : 𝓜) :
    𝓢.sliceEDist t x y ≤ 𝓢.chartSliceEDist t x y :=
  iInf_le_of_le [] le_rfl

/-- A chart slice distance bounds the slice distance from above. -/
theorem sliceEDist_le {t : ℝ} {φ : SpacetimeChart I 𝓜 𝓢.time} (hφ : φ ∈ 𝓢.atlas)
    (a b : φ.Carrier) (s : φ.times) (hs : (s : ℝ) = t) :
    𝓢.sliceEDist t (φ (a, s)) (φ (b, s)) ≤ riemannianEDistOf (φ.metric t) a b :=
  (𝓢.sliceEDist_le_chartSliceEDist t _ _).trans (𝓢.chartSliceEDist_le hφ a b s hs)

theorem sliceEDist_self {t : ℝ} {x : 𝓜} (hx : 𝓢.time x = t) : 𝓢.sliceEDist t x x = 0 :=
  le_antisymm ((𝓢.sliceEDist_le_chartSliceEDist t x x).trans_eq (𝓢.chartSliceEDist_self hx))
    bot_le

theorem sliceEDist_comm (t : ℝ) (x y : 𝓜) : 𝓢.sliceEDist t x y = 𝓢.sliceEDist t y x := by
  refine le_antisymm ?_ ?_ <;>
  · refine le_iInf fun l => ?_
    rw [← chainEDist_reverse]
    exact iInf_le _ _

theorem sliceEDist_triangle (t : ℝ) (x y z : 𝓜) :
    𝓢.sliceEDist t x z ≤ 𝓢.sliceEDist t x y + 𝓢.sliceEDist t y z := by
  refine ENNReal.le_iInf_add_iInf fun l₁ l₂ => ?_
  rw [← chainEDist_append]
  exact iInf_le _ _

/-- Points outside the slice `𝓜_t` lie in no chart slice at time `t`. -/
theorem chartSliceEDist_eq_top_of_time_ne {t : ℝ} {x : 𝓜} (hx : 𝓢.time x ≠ t) (y : 𝓜) :
    𝓢.chartSliceEDist t x y = ⊤ := by
  refine eq_top_iff.2 (le_iInf₂ fun φ _ => le_iInf fun a => le_iInf fun b => le_iInf fun s =>
    le_iInf fun hs => le_iInf fun ha => ?_)
  exact absurd ((φ.time_eq_of_apply_eq ha).trans hs) hx

/-- **The distance `d_{g_t}` is infinite from points outside the slice `𝓜_t`** (it is only
meaningful on `𝓜_t`). -/
theorem sliceEDist_eq_top_of_time_ne {t : ℝ} {x : 𝓜} (hx : 𝓢.time x ≠ t) (y : 𝓜) :
    𝓢.sliceEDist t x y = ⊤ := by
  refine eq_top_iff.2 (le_iInf fun l => ?_)
  cases l with
  | nil => exact (𝓢.chartSliceEDist_eq_top_of_time_ne hx y).ge
  | cons z l =>
    rw [chainEDist, 𝓢.chartSliceEDist_eq_top_of_time_ne hx z, top_add]

/-- **The slice `𝓜_t` as an extended pseudometric space** with the distance `d_{g_t}` (journal
Definition 9.2). A type synonym of the subtype `𝓜_t`; it carries the topology of `d_{g_t}`, not
the subspace topology. That the two topologies agree is not formalized (and not used). -/
def SliceSpace (t : ℝ) : Type u :=
  𝓢.slice t

/-- The point of `SliceSpace t` given by a point of the slice. -/
def toSliceSpace {t : ℝ} (x : 𝓢.slice t) : 𝓢.SliceSpace t :=
  x

/-- The point of `𝓜` underlying a point of `SliceSpace t`. -/
def ofSliceSpace {t : ℝ} (x : 𝓢.SliceSpace t) : 𝓜 :=
  (x : 𝓢.slice t).1

theorem time_ofSliceSpace {t : ℝ} (x : 𝓢.SliceSpace t) : 𝓢.time (𝓢.ofSliceSpace x) = t :=
  (x : 𝓢.slice t).2

instance (t : ℝ) : PseudoEMetricSpace (𝓢.SliceSpace t) where
  edist x y := 𝓢.sliceEDist t (𝓢.ofSliceSpace x) (𝓢.ofSliceSpace y)
  edist_self x := 𝓢.sliceEDist_self (𝓢.time_ofSliceSpace x)
  edist_comm x y := 𝓢.sliceEDist_comm t _ _
  edist_triangle x y z := 𝓢.sliceEDist_triangle t _ _ _

theorem edist_sliceSpace {t : ℝ} (x y : 𝓢.SliceSpace t) :
    edist x y = 𝓢.sliceEDist t (𝓢.ofSliceSpace x) (𝓢.ofSliceSpace y) :=
  rfl

/-- **Journal Definition 9.2: the distance ball** `B_{g_t}(x, r) = {y ∈ 𝓜_t : d_{g_t}(x, y) < r}`,
`t = 𝔱(x)`. -/
def sliceBall (x : 𝓜) (r : ℝ) : Set 𝓜 :=
  {y | 𝓢.time y = 𝓢.time x ∧ 𝓢.sliceEDist (𝓢.time x) x y < ENNReal.ofReal r}

theorem mem_sliceBall {x y : 𝓜} {r : ℝ} :
    y ∈ 𝓢.sliceBall x r ↔
      𝓢.time y = 𝓢.time x ∧ 𝓢.sliceEDist (𝓢.time x) x y < ENNReal.ofReal r :=
  Iff.rfl

theorem sliceBall_subset_slice (x : 𝓜) (r : ℝ) : 𝓢.sliceBall x r ⊆ 𝓢.slice (𝓢.time x) :=
  fun _ hy => hy.1

theorem mem_sliceBall_self {x : 𝓜} {r : ℝ} (hr : 0 < r) : x ∈ 𝓢.sliceBall x r :=
  ⟨rfl, by rw [𝓢.sliceEDist_self rfl]; exact ENNReal.ofReal_pos.2 hr⟩

/-- **Journal Definition 9.2: the length** `length_t(γ)` of a path `γ : [0, 1] → 𝓜_t`: its
variation for the distance `d_{g_t}`, the standard length of a continuous path in a length
space. That it equals the Riemannian length `∫ |γ'|_{g_t}` for piecewise `C¹` paths is a standard
fact that is not formalized here. -/
def sliceLength {t : ℝ} (γ : unitInterval → 𝓢.SliceSpace t) : ℝ≥0∞ :=
  eVariationOn γ univ

end Distance

section Survival

/-- **Integral curves of `∂_𝔱`** (journal Definition 9.3): near every time `s ∈ T`, within `T`,
`γ` is a curve `r ↦ φ(y, r)` of constant chart position in a chart of the atlas. In a product
chart `∂_𝔱 = ∂/∂s`, so these are exactly the integral curves of `∂_𝔱` defined on `T`. -/
def IsWorldlineOn (γ : ℝ → 𝓜) (T : Set ℝ) : Prop :=
  ∀ s ∈ T, ∃ φ ∈ 𝓢.atlas, ∃ y : φ.Carrier,
    ∀ᶠ r in 𝓝[T] s, ∃ hr : r ∈ φ.times, γ r = φ (y, ⟨r, hr⟩)

variable {𝓢}

theorem IsWorldlineOn.mono {γ : ℝ → 𝓜} {T T' : Set ℝ} (h : 𝓢.IsWorldlineOn γ T)
    (hT : T' ⊆ T) : 𝓢.IsWorldlineOn γ T' := fun s hs =>
  let ⟨φ, hφ, y, hy⟩ := h s (hT hs)
  ⟨φ, hφ, y, nhdsWithin_mono _ hT hy⟩

theorem IsWorldlineOn.time_eq {γ : ℝ → 𝓜} {T : Set ℝ} (h : 𝓢.IsWorldlineOn γ T) {s : ℝ}
    (hs : s ∈ T) : 𝓢.time (γ s) = s := by
  obtain ⟨φ, -, y, hy⟩ := h s hs
  obtain ⟨hr, hγ⟩ := hy.self_of_nhdsWithin hs
  rw [hγ, time_chart_apply]

theorem IsWorldlineOn.subset_interval {γ : ℝ → 𝓜} {T : Set ℝ} (h : 𝓢.IsWorldlineOn γ T) :
    T ⊆ I :=
  fun _ hs => h.time_eq hs ▸ 𝓢.time_mem _

theorem IsWorldlineOn.continuousOn {γ : ℝ → 𝓜} {T : Set ℝ} (h : 𝓢.IsWorldlineOn γ T) :
    ContinuousOn γ T := by
  intro s hs
  obtain ⟨φ, -, y, hy⟩ := h s hs
  obtain ⟨hs', hγs⟩ := hy.self_of_nhdsWithin hs
  classical
  let G : ℝ → 𝓜 := fun r => if hr : r ∈ φ.times then φ (y, ⟨r, hr⟩) else γ r
  have hG : ContinuousOn G φ.times := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : φ.times.domRestrict G = fun r : φ.times => φ (y, r) := by
      funext r
      simp [G, Set.domRestrict, r.2]
    rw [this]
    exact φ.continuous.comp (Continuous.prodMk_right y)
  have hle : 𝓝[T] s ≤ 𝓝[φ.times] s :=
    nhdsWithin_le_of_mem (hy.mono fun r ⟨hr, _⟩ => hr)
  have hγG : γ =ᶠ[𝓝[T] s] G := hy.mono fun r ⟨hr, e⟩ => by simp [G, hr, e]
  have hGs : G s = γ s := by simp [G, hs', hγs]
  refine (((hG s hs').tendsto.mono_left hle).congr' hγG.symm).trans ?_
  rw [hGs]

/-- **Uniqueness of integral curves of `∂_𝔱`**: two integral curves on a preconnected set of
times that agree at one time agree everywhere. -/
theorem IsWorldlineOn.eqOn {γ₁ γ₂ : ℝ → 𝓜} {T : Set ℝ} (hT : IsPreconnected T)
    (h₁ : 𝓢.IsWorldlineOn γ₁ T) (h₂ : 𝓢.IsWorldlineOn γ₂ T) {s₀ : ℝ} (hs₀ : s₀ ∈ T)
    (h0 : γ₁ s₀ = γ₂ s₀) : EqOn γ₁ γ₂ T := by
  have := 𝓢.t2Space
  have : PreconnectedSpace T := Subtype.preconnectedSpace hT
  let S : Set T := {s | γ₁ s = γ₂ s}
  have hclosed : IsClosed S :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.1 h₁.continuousOn)
      (continuousOn_iff_continuous_domRestrict.1 h₂.continuousOn)
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨s, hs⟩ (hS : γ₁ s = γ₂ s)
    rw [mem_nhds_subtype_iff_nhdsWithin]
    obtain ⟨φ₁, hφ₁, y₁, hy₁⟩ := h₁ s hs
    obtain ⟨φ₂, hφ₂, y₂, hy₂⟩ := h₂ s hs
    obtain ⟨hs₁, e₁⟩ := hy₁.self_of_nhdsWithin hs
    obtain ⟨hs₂, e₂⟩ := hy₂.self_of_nhdsWithin hs
    have heq : φ₁ (y₁, ⟨s, hs₁⟩) = φ₂ (y₂, ⟨s, hs₂⟩) := by rw [← e₁, ← e₂, hS]
    obtain ⟨χ, U, J, -, hyU, hχ, hJ, -, -, -, -, hcomm⟩ :=
      𝓢.compatible φ₁ hφ₁ φ₂ hφ₂ _ _ heq
    have hJT : J ∈ 𝓝[T] s := nhdsWithin_mono s h₁.subset_interval hJ
    filter_upwards [hy₁, hy₂, hJT, self_mem_nhdsWithin] with r ⟨hr₁, f₁⟩ ⟨hr₂, f₂⟩ hrJ hrT
    refine ⟨⟨r, hrT⟩, ?_, rfl⟩
    change γ₁ r = γ₂ r
    rw [f₁, f₂, hcomm y₁ hyU r hr₁ hr₂ hrJ]
    simp only at hχ
    rw [hχ]
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨s₀, hs₀⟩, h0⟩
  intro s hs
  have hmem : (⟨s, hs⟩ : T) ∈ S := huniv ▸ mem_univ _
  exact hmem

variable (𝓢)

/-- **Journal Definition 9.3: survival.** `x` survives until time `t'` with `x(t') = y`: an
integral curve of `∂_𝔱` over the closed segment between `𝔱(x)` and `t'` runs from `x` to `y`. -/
def SurvivesTo (x : 𝓜) (t' : ℝ) (y : 𝓜) : Prop :=
  ∃ γ : ℝ → 𝓜, 𝓢.IsWorldlineOn γ (uIcc (𝓢.time x) t') ∧ γ (𝓢.time x) = x ∧ γ t' = y

/-- **The set `I'_x` of times until which `x` survives** (journal Definitions 9.3 and 9.6): the
domain of the maximal integral curve of `∂_𝔱` through `x`. -/
def survivalTimes (x : 𝓜) : Set ℝ :=
  {t' | ∃ y, 𝓢.SurvivesTo x t' y}

/-- **The point `x(t')`** (journal Definition 9.3), for `t' ∈ I'_x`; it is unique
(`SurvivesTo.unique`). Junk value `x` for `t' ∉ I'_x`. -/
def survivalPoint (x : 𝓜) (t' : ℝ) : 𝓜 :=
  haveI := Classical.propDecidable (t' ∈ 𝓢.survivalTimes x)
  if h : t' ∈ 𝓢.survivalTimes x then h.choose else x

variable {𝓢}

theorem SurvivesTo.unique {x y₁ y₂ : 𝓜} {t' : ℝ} (h₁ : 𝓢.SurvivesTo x t' y₁)
    (h₂ : 𝓢.SurvivesTo x t' y₂) : y₁ = y₂ := by
  obtain ⟨γ₁, hγ₁, hx₁, hy₁⟩ := h₁
  obtain ⟨γ₂, hγ₂, hx₂, hy₂⟩ := h₂
  rw [← hy₁, ← hy₂]
  exact hγ₁.eqOn isPreconnected_uIcc hγ₂ left_mem_uIcc (hx₁.trans hx₂.symm) right_mem_uIcc

theorem SurvivesTo.time_eq {x y : 𝓜} {t' : ℝ} (h : 𝓢.SurvivesTo x t' y) : 𝓢.time y = t' := by
  obtain ⟨γ, hγ, -, hy⟩ := h
  rw [← hy]
  exact hγ.time_eq right_mem_uIcc

theorem SurvivesTo.mem_interval {x y : 𝓜} {t' : ℝ} (h : 𝓢.SurvivesTo x t' y) : t' ∈ I :=
  h.time_eq ▸ 𝓢.time_mem y

theorem SurvivesTo.mem_survivalTimes {x y : 𝓜} {t' : ℝ} (h : 𝓢.SurvivesTo x t' y) :
    t' ∈ 𝓢.survivalTimes x :=
  ⟨y, h⟩

theorem survivesTo_survivalPoint {x : 𝓜} {t' : ℝ} (h : t' ∈ 𝓢.survivalTimes x) :
    𝓢.SurvivesTo x t' (𝓢.survivalPoint x t') := by
  unfold survivalPoint
  split_ifs
  exact h.choose_spec

theorem SurvivesTo.survivalPoint_eq {x y : 𝓜} {t' : ℝ} (h : 𝓢.SurvivesTo x t' y) :
    𝓢.survivalPoint x t' = y :=
  (survivesTo_survivalPoint h.mem_survivalTimes).unique h

theorem survivesTo_iff {x y : 𝓜} {t' : ℝ} :
    𝓢.SurvivesTo x t' y ↔ t' ∈ 𝓢.survivalTimes x ∧ 𝓢.survivalPoint x t' = y :=
  ⟨fun h => ⟨h.mem_survivalTimes, h.survivalPoint_eq⟩,
    fun ⟨h, e⟩ => e ▸ survivesTo_survivalPoint h⟩

variable (𝓢)

/-- Every point survives until its own time, with `x(𝔱(x)) = x`. -/
theorem survivesTo_self (x : 𝓜) : 𝓢.SurvivesTo x (𝓢.time x) x := by
  obtain ⟨p, hp⟩ := 𝓢.mem_range_chartAt x
  have hpt : (p.2 : ℝ) = 𝓢.time x := ((𝓢.chartAt x).time_eq_of_apply_eq hp).symm
  refine ⟨fun _ => x, fun s hs => ⟨𝓢.chartAt x, 𝓢.chartAt_mem_atlas x, p.1, ?_⟩, rfl, rfl⟩
  rw [uIcc_self] at hs ⊢
  rw [mem_singleton_iff] at hs
  subst hs
  rw [nhdsWithin_singleton, eventually_pure]
  exact ⟨hpt ▸ p.2.2, hp.symm.trans (congrArg _ (Prod.ext rfl (Subtype.ext hpt)))⟩

theorem time_mem_survivalTimes (x : 𝓜) : 𝓢.time x ∈ 𝓢.survivalTimes x :=
  (𝓢.survivesTo_self x).mem_survivalTimes

@[simp] theorem survivalPoint_time (x : 𝓜) : 𝓢.survivalPoint x (𝓢.time x) = x :=
  (𝓢.survivesTo_self x).survivalPoint_eq

theorem time_survivalPoint {x : 𝓜} {t' : ℝ} (h : t' ∈ 𝓢.survivalTimes x) :
    𝓢.time (𝓢.survivalPoint x t') = t' :=
  (survivesTo_survivalPoint h).time_eq

theorem survivalTimes_subset (x : 𝓜) : 𝓢.survivalTimes x ⊆ I :=
  fun _ ⟨_, h⟩ => h.mem_interval

/-- **Journal Definition 9.3: a subset `S ⊆ 𝓜_t` survives until time `t'`** if every point of `S`
does. -/
def SetSurvives (S : Set 𝓜) (t' : ℝ) : Prop :=
  ∀ x ∈ S, t' ∈ 𝓢.survivalTimes x

/-- **Journal Definition 9.3: the set `S(t') = {x(t') : x ∈ S}`.** -/
def survivalImage (S : Set 𝓜) (t' : ℝ) : Set 𝓜 :=
  (fun x => 𝓢.survivalPoint x t') '' S

end Survival

section ProductDomain

/-- **Journal Definition 9.5: product domain.** `S` is a product domain over `J` if every `x ∈ S`
survives until every time `t ∈ J` and `x(t) ∈ S`. -/
def IsProductDomain (S : Set 𝓜) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, ∀ x ∈ S, t ∈ 𝓢.survivalTimes x ∧ 𝓢.survivalPoint x t ∈ S

end ProductDomain

section Parabolic

/-- **Journal Definition 9.6: the parabolic neighbourhood** `P(x; A, -T⁻, T⁺)`: the union over
`y ∈ B_{g_t}(x, A)`, `t = 𝔱(x)`, and over the times `t' ∈ [t - T⁻, t + T⁺] ∩ I'_y`, of the points
`y(t')`. -/
def parabolicNbhd (x : 𝓜) (A Tm Tp : ℝ) : Set 𝓜 :=
  ⋃ y ∈ 𝓢.sliceBall x A, ⋃ t' ∈ Icc (𝓢.time x - Tm) (𝓢.time x + Tp) ∩ 𝓢.survivalTimes y,
    {𝓢.survivalPoint y t'}

theorem mem_parabolicNbhd {x z : 𝓜} {A Tm Tp : ℝ} :
    z ∈ 𝓢.parabolicNbhd x A Tm Tp ↔
      ∃ y ∈ 𝓢.sliceBall x A, ∃ t' ∈ Icc (𝓢.time x - Tm) (𝓢.time x + Tp), 𝓢.SurvivesTo y t' z := by
  simp only [parabolicNbhd, mem_iUnion, mem_singleton_iff, exists_prop, mem_inter_iff,
    survivesTo_iff]
  constructor
  · rintro ⟨y, hy, t', ⟨ht', ht'y⟩, rfl⟩
    exact ⟨y, hy, t', ht', ht'y, rfl⟩
  · rintro ⟨y, hy, t', ht', ht'y, rfl⟩
    exact ⟨y, hy, t', ⟨ht', ht'y⟩, rfl⟩

/-- **Journal Definition 9.6: unscathed.** `P(x; A, -T⁻, T⁺)` is unscathed if `B_{g_t}(x, A)` is
relatively compact in the slice `𝓜_t`, `t = 𝔱(x)`, and every `y ∈ B_{g_t}(x, A)` survives until
every time of `[t - T⁻, t + T⁺] ∩ I`. The neighbourhood may be unscathed when the time window
leaves `I` (it is then truncated at the initial or final slice). -/
def IsUnscathed (x : 𝓜) (A Tm Tp : ℝ) : Prop :=
  IsCompact (closure (((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x A)) ∧
    ∀ y ∈ 𝓢.sliceBall x A, Icc (𝓢.time x - Tm) (𝓢.time x + Tp) ∩ I ⊆ 𝓢.survivalTimes y

/-- **Journal Definition 9.6: the parabolic ball** `P(x; r) = P(x; r, -r², r²)`. -/
def parabolicBall (x : 𝓜) (r : ℝ) : Set 𝓜 :=
  𝓢.parabolicNbhd x r (r ^ 2) (r ^ 2)

/-- **Journal Definition 9.6: the backward parabolic ball** `P⁻(x; r) = P(x; r, -r²)`. -/
def backwardParabolicBall (x : 𝓜) (r : ℝ) : Set 𝓜 :=
  𝓢.parabolicNbhd x r (r ^ 2) 0

/-- **Journal Definition 9.6: the forward parabolic ball** `P⁺(x; r) = P(x; r, r²)`. -/
def forwardParabolicBall (x : 𝓜) (r : ℝ) : Set 𝓜 :=
  𝓢.parabolicNbhd x r 0 (r ^ 2)

/-- The ball `B_{g_t}(x, A)` lies in the parabolic neighbourhood (for `T^± ≥ 0`). -/
theorem sliceBall_subset_parabolicNbhd {x : 𝓜} {A Tm Tp : ℝ} (hm : 0 ≤ Tm) (hp : 0 ≤ Tp) :
    𝓢.sliceBall x A ⊆ 𝓢.parabolicNbhd x A Tm Tp := by
  intro y hy
  rw [mem_parabolicNbhd]
  refine ⟨y, hy, 𝓢.time x, ⟨by linarith, by linarith⟩, ?_⟩
  rw [← hy.1]
  exact 𝓢.survivesTo_self y

end Parabolic

end RicciFlowSpacetime

end RicciFlow.Geometry

end
