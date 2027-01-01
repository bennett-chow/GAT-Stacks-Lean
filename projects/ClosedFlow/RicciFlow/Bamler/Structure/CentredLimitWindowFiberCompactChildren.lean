/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatTranslationSliceChildrenPrime

/-! # Children of (α3b′), the compact fiber of the window component

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7140–7144 (the flow-out `Σ⁰∞(t) ≅ ℛ'⁰_t × {0}` of the complete level set `Σ⁰∞`); Bamler II,
`synthflow31-arxiv-2.tex`, Theorem 9.24 (regular part, worldlines) and 9.58. Units as in
`CentredLimitFlatTranslationSliceChildren.lean`.

The frozen `CentredLimitWindowFiberCompactStatement'`
(`CentredLimitFlatTranslationSliceChildrenPrime.lean`) is closed by
`centredLimitWindowFiberCompact'_of_children` over six children.

## Refutation of the hand sketch (and why the split has a move-bound child)

The frozen sketch says the projection `P = Φ(·, -ȳ)` is `2`-Lipschitz "by `hiso`, `hlip`". That
needs `d(x, Φ(x, v)) ≤ |v|` (`hmove` of (α2b)), which is **not** a binder of (α3b′). From `hiso`
and `hlip` alone one gets only that `m_x(v) = d(x, Φ(x, v))` is continuous, subadditive,
`Φ`-invariant in `x` and `≥ |v|`; e.g. `|v| + √|v|` has all these properties. So a regularity
input is needed. On the flat `S` (flatness from the binder `hRm`) the continuous isometric
`ℝ²`-action is smooth (Myers–Steenrod), its generators are Killing fields with parallel
covariant derivative, hence grow at most linearly: child (β1a). Example showing the action need
not be the gradient translation: the screw action `((u, ȳ), v) ↦ (R_{⟨a, v⟩} u, ȳ + v)` on flat
`ℝ²_u × ℝ²_ȳ` satisfies every binder, has `m_x(v) = |v| (1 + |a|² |u|²)^{1/2}`-type growth in
`|u|`, so the bound must allow linear growth in `d(x₀, x)`.

The statement (α3b′) itself survived the attack: on `ℝ⁴` minus the screw orbit `Z` of a point
`(u₀, 0)` (a codimension-two helicoid), all `S`-side binders hold and the fiber `(ℝ² ∖ {u₀}) × 0`
is incomplete, but then the link images of a fiber sequence tending to `u₀` are `d_c`-Cauchy, by
`hfib` they converge in the component of `q`, and the closure clause produces a fiber point at
`u₀`, a contradiction; so the binders exclude it. No counterexample found.

## Children

* (β0) `WindowSliceFlatStatement`: the window slice metric is flat.
* (β1a) `FlatIsometricActionMoveBoundStatement` (generic): linear-growth move bound.
* (β1b) `ShiftActionFiberChainStatement` (generic): fiber chains of bounded length.
* (β2a) `WindowFiberLinkMapStatement`: the link map `F` of the fiber to the level set.
* (β2b) `WindowFiberLinkLipschitzStatement`: every link map is locally `1`-Lipschitz.
* (β3) `FiberCompactOfLinkMapStatement` (generic topology): compactness from the above.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] neZero_finrank_euclidean_four

/-- **Child (β0): the window slice is flat** (Bamler III line 7138; the flatness binder `hRm`).

*Route.* A point `x` of the window component lies at time `-5/8` on a chart `c'` of dimension `4`
(`windowSliceComponent_subset`, `SliceManifold.dim_eq_of_toSpaceTime_eq`); near `x` the slice
metric is the push-forward of `c'.metric (-5/8)` by `c'.toSliceManifold`
(`SliceManifold.flowBoxMetric_self`-type identification), and `metricRm04At` is natural under
local isometries; `hRm` at `s = -5/8 < -1/2` gives `0`. Size: 150–300 (naturality of `Rm04`
under a local isometry is the bulk).

*Refute verdict.* True: curvature is local and `-5/8 < -1/2`. Not vacuous (flat `ℝ⁴`). The
`H`-concentration binder is only for chart compatibility. -/
def WindowSliceFlatStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    (∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = 4 →
      ∀ q, metricRm04At (c.metric s) q = 0) →
    ∀ (x₀ : SliceManifold R.flow (-5 / 8) 4) (x : windowSliceComponent R.flow x₀),
      metricRm04At (windowSliceMetric R.flow x₀) x = 0

/-- **Child (β1a, generic): continuous isometric `ℝ²`-actions on flat manifolds move points
at most linearly.** On a flat Riemannian manifold, a jointly continuous action `Φ` of `ℝ²` by
distance-preserving maps satisfies `d(x, Φ(x, v)) ≤ (A + B d(x₀, x)) |v|` on the component
of `x₀`.

*Route.* Myers–Steenrod: each `Φ(·, v)` is a smooth isometry and the action is smooth, with
Killing generators `K_v = ∂_v Φ(·, 0)`, linear in `v`. On a flat manifold `∇∇K = R(·, K) = 0`, so
`∇K` is parallel and `|K_v(x)| ≤ |K_v(x₀)| + |∇K_v| d(x₀, x)`. Along its own orbit `|K_v|` is
constant (the action is abelian and isometric), so `d(x, Φ(x, v)) ≤ |K_v(x)|`. Size: 500–800;
planned split: (i) isometries of flat manifolds are locally affine in flat charts and the action
is `C¹` (local continuous homomorphisms into the Euclidean group), (ii) the Killing growth bound.

*Refute verdict.* True; the bound must grow in `d(x₀, x)` (screw motions on `ℝ⁴`). Only the
component of `x₀` is claimed (the hypothesis `d(x₀, x) ≠ ⊤`). Not vacuous (`ℝ^d`, translations).
`√|v|`-type moduli are excluded by the smoothness of isometric actions. -/
def FlatIsometricActionMoveBoundStatement : Prop :=
  ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (g : SmoothRiemannianMetric (𝓡 d) M),
    (∀ x, metricRm04At g x = 0) →
    ∀ Φ : M × EuclideanSpace ℝ (Fin 2) → M, Continuous Φ → (∀ x, Φ (x, 0) = x) →
      (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x x' v, riemannianEDistOf g (Φ (x, v)) (Φ (x', v)) = riemannianEDistOf g x x') →
    ∀ x₀ : M, ∃ A B : ℝ, ∀ x v, riemannianEDistOf g x₀ x ≠ ⊤ →
      riemannianEDistOf g x (Φ (x, v)) ≤
        ENNReal.ofReal ((A + B * (riemannianEDistOf g x₀ x).toReal) * ‖v‖)

/-- **Child (β1b, generic): fiber chains of bounded length.** With a continuous `ℝ²`-action `Φ`
shifting `ȳ`, isometric in `x`, `ȳ` `1`-Lipschitz, and a linear-growth move bound at `x₀`: for
every `r` there is `R_b` such that every map `F` into a space with a triangle inequality which is
locally `1`-Lipschitz on the fiber `{ȳ = 0}` moves fiber points of `closure B(x₀, r)` at most
`R_b` apart.

*Route.* `m_x(u) = d(x, Φ(x, u))` is `Φ`-invariant in `x` (`hadd`, `hiso`), so for the projection
`P = Φ(·, -ȳ)`, `d(Pz, Pz') ≤ d(z, z') + m_{z'}(ȳz - ȳz') ≤ (1 + |A| + |B|(3r + 1)) d(z, z')` for
`z, z'` within `3r + 1` of `x₀`. Join `x, x'` (`d ≤ 2r`) by a `C¹` path of length `≤ 2r + 1`
(`edistOf_iInf`); `P` of it is a continuous fiber path (`Px = x` on the fiber); a Lebesgue number
for the cover by the `F`-neighbourhoods gives a fine partition; sum. Size: 300–400.

*Refute verdict.* True as checked; `R_b` is chosen before `F` and works for all `F`. Not vacuous
(`N × ℝ²`, `F` the projection). Without a move bound it can fail to be provable (see module
docstring), which is why the bound is a hypothesis. -/
def ShiftActionFiberChainStatement : Prop :=
  ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (g : SmoothRiemannianMetric (𝓡 d) M)
    (yS : Fin 2 → M → ℝ), (∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (yS a)) →
    ∀ Φ : M × EuclideanSpace ℝ (Fin 2) → M, Continuous Φ → (∀ x, Φ (x, 0) = x) →
      (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x v, windowVec yS (Φ (x, v)) = windowVec yS x + v) →
      (∀ x x' v, riemannianEDistOf g (Φ (x, v)) (Φ (x', v)) = riemannianEDistOf g x x') →
      (∀ x x', edist (windowVec yS x) (windowVec yS x') ≤ riemannianEDistOf g x x') →
    ∀ (x₀ : M) (A B : ℝ), (∀ x v, riemannianEDistOf g x₀ x ≠ ⊤ →
      riemannianEDistOf g x (Φ (x, v)) ≤
        ENNReal.ofReal ((A + B * (riemannianEDistOf g x₀ x).toReal) * ‖v‖)) →
    ∀ r : ℝ, ∃ Rb : ℝ, ∀ (Y : Type u) (dY : Y → Y → ℝ≥0∞),
      (∀ a b c, dY a c ≤ dY a b + dY b c) → ∀ F : M → Y,
      (∀ z, windowVec yS z = 0 → ∃ U ∈ 𝓝 z, ∀ a ∈ U, ∀ b ∈ U, windowVec yS a = 0 →
        windowVec yS b = 0 → dY (F a) (F b) ≤ riemannianEDistOf g a b) →
      ∀ x x', windowVec yS x = 0 → windowVec yS x' = 0 →
        x ∈ closure (riemannianBallOf g x₀ r) → x' ∈ closure (riemannianBallOf g x₀ r) →
        dY (F x) (F x') ≤ ENNReal.ofReal Rb

/-- **Child (β2a): the link map of the fiber** (Bamler III lines 7140–7143; Bamler II 9.24:
worldlines in the regular part are unique). Under the binders of (α3b′) without `hfib`, there is
`F : S → c.Carrier` sending each fiber point `x` to its linked level point: `F x` lies in the
component of `q`, at finite `d_c`-distance from `q`, on `{yinf = 0}`, with
`WindowFiberLink c hq (F x) x`; `F` reflects convergence on the fiber; and every level point of
the component of `q` in the closure of `F(fiber)` is `F` of a fiber point.

*Route.* `F` is the choice of the forward clause. Links are unique: two charts over
`[-5/8, -1/2]` through `x` at `-5/8` agree at `-1/2` (integral curves of `∂_t`, compatible charts),
and `c(·, -1/2)` is injective. So `F '' fiber` is the set of the closure clause, which gives the
last item. Finite distance: a connected component of a manifold is `C¹`-path connected.
Reflection: the link chart `c''` of `x` has open slice images; for `F xₙ → F x`, `c(F xₙ, -1/2)`
lies in `c''(V, -1/2)`, so by backward uniqueness `xₙ = c''(bₙ, -5/8) → c''(b, -5/8) = x`.
Size: 300–400.

*Refute verdict.* True; uses only uniqueness of worldlines and openness of chart images. Not
vacuous (flat `ℝ⁴`, `F` the time-flow identity). The finiteness clause is not automatic for
`connectedComponent` in general topological spaces; it holds in manifolds. -/
def WindowFiberLinkMapStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier) (hc₀d : c₀.dim = 4)
      (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times)
      (c : R.flow.RegularChart) (q : c.Carrier) (hq : (-1 / 2 : ℝ) ∈ c.times)
      (yinf : Fin 2 → c.Carrier → ℝ), c.dim = 4 → (-1 / 2 : ℝ) ∈ interior c.times →
    ∀ yS : Fin 2 → windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) → ℝ,
      (∀ a, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (yS a)) →
      (∀ x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t), windowVec yS x = 0 →
        ∃ q' : c.Carrier, q' ∈ connectedComponent q ∧ (∀ a, yinf a q' = 0) ∧
          WindowFiberLink c hq q' (x : SliceManifold R.flow (-5 / 8) 4)) →
      (∀ q' : c.Carrier, q' ∈ connectedComponent q → (∀ a, yinf a q' = 0) →
        q' ∈ closure {q'' : c.Carrier | ∃ x : windowSliceComponent R.flow
          (windowCentrePoint c₀ q₀ hc₀d hc₀t), windowVec yS x = 0 ∧
            WindowFiberLink c hq q'' (x : SliceManifold R.flow (-5 / 8) 4)} →
        ∃ x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
          windowVec yS x = 0 ∧ WindowFiberLink c hq q' (x : SliceManifold R.flow (-5 / 8) 4)) →
    ∃ F : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) → c.Carrier,
      (∀ x, windowVec yS x = 0 → F x ∈ connectedComponent q ∧ (∀ a, yinf a (F x) = 0) ∧
        WindowFiberLink c hq (F x) (x : SliceManifold R.flow (-5 / 8) 4) ∧
        riemannianEDistOf (c.metric (-1 / 2)) q (F x) ≠ ⊤) ∧
      (∀ (xs : ℕ → windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) x,
        (∀ n, windowVec yS (xs n) = 0) → windowVec yS x = 0 →
        Tendsto (fun n => F (xs n)) atTop (𝓝 (F x)) → Tendsto xs atTop (𝓝 x)) ∧
      ∀ q' : c.Carrier, q' ∈ connectedComponent q → (∀ a, yinf a q' = 0) →
        q' ∈ closure (F '' {x | windowVec yS x = 0}) → ∃ x, windowVec yS x = 0 ∧ F x = q'

/-- **Child (β2b): a link map is locally `1`-Lipschitz on the fiber** (Bamler III line 7138:
the flow is static, `Ric = 0`, on `(-∞, -1/2)`; Bamler II 9.24). If `F` sends each fiber point
`x` to a point linked to it (`WindowFiberLink c hq (F x) x`), then near every fiber point
`d_c(F a, F b) ≤ d_S(a, b)` for fiber points `a, b`.

*Route.* The link chart `c'` of `x` has dimension `4`; `hRm` on `[-5/8, -1/2)` gives `Ric = 0`, so
`c'.metric` is constant there and, by continuity, at `-1/2`. For `a, b` near `x`, by uniqueness of
worldlines `F a`, `F b` are the `c`-reads of `c'(a', -1/2)`, `c'(b', -1/2)`; short `S`-paths stay
in the `c'`-image at `-5/8`, are carried isometrically to `-1/2`, and through the chart
transition (a local isometry) into `c.Carrier`. Size: 300–400.

*Refute verdict.* True; the inequality is only local (the transition is only local). Not vacuous
(flat `ℝ⁴`, equality). Only the forward clause enters. -/
def WindowFiberLinkLipschitzStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    (∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = 4 →
      ∀ q, metricRm04At (c.metric s) q = 0) →
    ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier) (hc₀d : c₀.dim = 4)
      (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times)
      (c : R.flow.RegularChart) (hq : (-1 / 2 : ℝ) ∈ c.times), c.dim = 4 →
      (-1 / 2 : ℝ) ∈ interior c.times →
    ∀ yS : Fin 2 → windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) → ℝ,
    ∀ F : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) → c.Carrier,
      (∀ x, windowVec yS x = 0 →
        WindowFiberLink c hq (F x) (x : SliceManifold R.flow (-5 / 8) 4)) →
    ∀ x, windowVec yS x = 0 → ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, windowVec yS a = 0 →
      windowVec yS b = 0 →
      riemannianEDistOf (c.metric (-1 / 2)) (F a) (F b) ≤
        riemannianEDistOf (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) a b

/-- **Child (β3, generic topology): compactness of the fiber from a link map.** Let `Fb ⊆ M` be
closed, `Cp ⊆ N` closed, `F : M → N` send `Fb` into `Lv ∩ Cp` at finite distance from `q`,
reflect convergence on `Fb`, with `Lv ∩ Cp ∩ closure (F '' Fb) ⊆ F '' Fb`, and with uniformly
bounded `F`-images of `Fb ∩ closure B(x₀, r)`. If `Lv ∩ closure B(q, r)` is compact for all `r`,
then every `Fb ∩ closure B(x₀, r)` is compact.

*Route.* For `K = Fb ∩ closure B(x₀, r) ≠ ∅` fix `x₁ ∈ K`; `F '' K` lies in
`L' = Lv ∩ closure B(q, d(q, F x₁) + R_b + 1)`, compact. `A = L' ∩ Cp ∩ closure (F '' Fb)` is a
closed subset of `L'` contained in `F '' Fb`, hence compact. `F` is injective on `Fb`
(reflection, constant sequence, `T2`), its inverse on `A` is sequentially continuous, hence
continuous (`N` first countable). So `F⁻¹(A) ∩ Fb` is compact and contains the closed `K`.
Size: 150–250.

*Refute verdict.* True; `Lv` need not be closed (only the compact `L'` is used). Not vacuous
(`M = N`, `F = id`, `Lv = Fb` with compact balls). -/
def FiberCompactOfLinkMapStatement : Prop :=
  ∀ (d d' : ℕ) (M N : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d')) N] [IsManifold (𝓡 d') ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric (𝓡 d) M) (G : SmoothRiemannianMetric (𝓡 d') N)
    (Fb : Set M), IsClosed Fb → ∀ (Lv Cp : Set N), IsClosed Cp → ∀ q : N,
    (∀ r : ℝ, IsCompact (Lv ∩ closure (riemannianBallOf G q r))) →
    ∀ F : M → N, (∀ x ∈ Fb, F x ∈ Lv ∧ F x ∈ Cp ∧ riemannianEDistOf G q (F x) ≠ ⊤) →
    (∀ (xs : ℕ → M) (x : M), (∀ n, xs n ∈ Fb) → x ∈ Fb →
      Tendsto (fun n => F (xs n)) atTop (𝓝 (F x)) → Tendsto xs atTop (𝓝 x)) →
    (∀ z ∈ Lv, z ∈ Cp → z ∈ closure (F '' Fb) → ∃ x ∈ Fb, F x = z) →
    (∀ (x₀ : M) (r : ℝ), ∃ Rb : ℝ, ∀ x ∈ Fb, ∀ x' ∈ Fb,
      x ∈ closure (riemannianBallOf g x₀ r) → x' ∈ closure (riemannianBallOf g x₀ r) →
      riemannianEDistOf G (F x) (F x') ≤ ENNReal.ofReal Rb) →
    ∀ (x₀ : M) (r : ℝ), IsCompact (Fb ∩ closure (riemannianBallOf g x₀ r))

/-! ## The assembly -/

/-- **(α3b′) over its six children.** The link map `F` of (β2a), locally `1`-Lipschitz by (β2b);
flatness (β0) and the move bound (β1a) at each centre feed the chain bound (β1b) with
`Y = c.Carrier`, `dY = d_c`; (β3) concludes. -/
theorem centredLimitWindowFiberCompact'_of_children
    (hFlat : WindowSliceFlatStatement.{u})
    (hMove : FlatIsometricActionMoveBoundStatement.{u})
    (hChain : ShiftActionFiberChainStatement.{u})
    (hLink : WindowFiberLinkMapStatement.{u})
    (hLip : WindowFiberLinkLipschitzStatement.{u})
    (hCpt : FiberCompactOfLinkMapStatement.{u}) :
    CentredLimitWindowFiberCompactStatement'.{u} E := by
  intro _ _ R H hH hRm c₀ q₀ hc₀d hc₀t c q hq yinf hcd hint hfib yS hsm _ _ Φ hΦ hΦ0 hadd
    hshift hiso hlip hfwd hback q' r
  obtain ⟨F, hF1, hF3, hF4⟩ :=
    hLink R hH c₀ q₀ hc₀d hc₀t c q hq yinf hcd hint yS hsm hfwd hback
  have hF2 := hLip R hH hRm c₀ q₀ hc₀d hc₀t c hq hcd hint yS F
    (fun x hx => (hF1 x hx).2.2.1)
  have hflat := hFlat R hH hRm (windowCentrePoint c₀ q₀ hc₀d hc₀t)
  have hcont : Continuous (windowVec yS) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => (hsm a).continuous)
  have hFb : IsClosed {x | windowVec yS x = 0} := isClosed_eq hcont continuous_const
  refine hCpt 4 c.dim _ c.Carrier _ (c.metric (-1 / 2)) _ hFb {q'' | ∀ a, yinf a q'' = 0}
    (connectedComponent q) isClosed_connectedComponent q hfib F
    (fun x hx => ⟨(hF1 x hx).2.1, (hF1 x hx).1, (hF1 x hx).2.2.2⟩) hF3
    (fun z hz hzc hzcl => by
      obtain ⟨x, hx, hFx⟩ := hF4 z hzc hz hzcl
      exact ⟨x, hx, hFx⟩) (fun x₀ r₀ => ?_) q' r
  obtain ⟨A, B, hm⟩ := hMove 4 _ _ hflat Φ hΦ hΦ0 hadd hiso x₀
  obtain ⟨Rb, hRb⟩ := hChain 4 _ _ yS hsm Φ hΦ hΦ0 hadd hshift hiso hlip x₀ A B hm r₀
  exact ⟨Rb, fun x hx x' hx' h1 h2 => hRb c.Carrier (riemannianEDistOf (c.metric (-1 / 2)))
    (riemannianEDistOf_triangle _) F hF2 x x' hx hx' h1 h2⟩

end RicciFlow.Bamler.Structure
