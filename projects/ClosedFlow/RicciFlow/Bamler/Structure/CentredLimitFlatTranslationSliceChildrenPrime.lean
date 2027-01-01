/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatTranslationSliceChildren

/-! # Repaired children of child 7b-1(α): the reach-tied coordinate and the fiber

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7131 and
lines 7140–7144. Units as in `CentredLimitFlatTranslationSliceChildren.lean` (shifted time is
paper time divided by two).

## OFF-ROUTE: (α3a) and (α3b) are false as stated (checked by hand)

* (α3a) `CentredLimitWindowFiberOriginStatement` quantifies over every slice convergence `Lc` onto
  the window component `S` and nothing ties `Lc.chart` to the correspondence `C`. On the static
  flat `ℝ⁴ = ℝ²_u × ℝ²_ȳ` limit, precompose a reach-tied `Lc` with a translation `Φ_v`, `v ≠ 0`:
  the result is again a slice convergence onto `S` (metrics, radius and density floors are
  translation invariant on compact sets), and its coordinate limit is `ȳ' = ȳ + v`. A point with
  `ȳ' = 0` has `ȳ = -v`; its worldline meets the slice `-1/2` at a point with `yinf = -v ≠ 0`
  (`yinf` is tied to `C` by `htie`), and the static worldlines are unique, so no `q'` with
  `yinf q' = 0` is linked to it.
* (α3b) `CentredLimitWindowFiberCompactStatement` does not tie `q` to the fiber, and the carrier
  of `c` may be disconnected. Static flat (cone `C(α)`, `α < 2π`) `× ℝ²`, `S` the whole slice,
  `ȳ` the `ℝ²`-coordinate minus `v`, `v ≠ 0`, so the fiber `(C \ tip) × {v}` is incomplete. Take
  `c` with carrier `A ⊔ B`, `A` a small ball about `q` (radius `< |v|`), `B` the complement of the
  closure of `A`, `yinf` on `A` with zero set `{q}` and `yinf = ȳ - v` on `B`. Balls about `q`
  stay in `A`, so `hfib` holds; every fiber point flows to `B`, so `horig` holds; the conclusion
  fails at fiber points near the tip.

Both nodes are kept unchanged and are no longer on the route of (α).

## Repaired children (frozen here)

* (α1′) `CentredLimitWindowCoordinateStatement'`: (α1) plus the **reach** of its `Lc`: the chart
  images of every `x ∈ S` converge within `C`, along `κ₁`, to `x` at time `-5/8`. Proved in
  `CentredLimitWindowCoordinateReachProof.lean` (the glued maps of Theorem 9.31 with
  `point_tendsto`, read on the flow-box chart of `S`).
* (α3a′) `CentredLimitWindowFiberOriginStatement'`: (α3a) with the reach of `Lc` along `κ ∘ κ'`
  as a binder; the linked level-set point `q'` lies in the connected component of `q`; and the
  closure clause: a point of the level set in that component which is a limit of linked points
  is itself linked to a fiber point of `S`.
* (α3b′) `CentredLimitWindowFiberCompactStatement'`: (α3b) with `horig` replaced by the two
  clauses of (α3a′).

`centredLimitFlatTranslationSlice_of_children'` closes the frozen
`CentredLimitFlatTranslationSliceStatement` over (α1′), (α2a) (unchanged, open), (α2b), (αL)
(proved), (α3a′) and (α3b′).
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

/-- **The window link** of a point `q'` of a chart `c` at time `-1/2` and a point `x` of the slice
`-5/8`: a regular chart over `[-5/8, -1/2]` whose point at `-1/2` is `c(q', -1/2)` and whose point
at `-5/8` is `x` (the worldline of `x` reaches `c(q', -1/2)`). -/
def WindowFiberLink {I : Set ℝ} {F : MetricFlow.{u} I} (c : F.RegularChart)
    (hq : (-1 / 2 : ℝ) ∈ c.times) (q' : c.Carrier) (x : SliceManifold F (-5 / 8) 4) : Prop :=
  ∃ (c' : F.RegularChart) (b : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times)
    (h₂ : (-5 / 8 : ℝ) ∈ c'.times),
    uIcc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times ∧
    c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩) ∧
    c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩) = ((x : F.regularPart) : F.SpaceTime)

/-- **Child (α1′): `y∞` on the window component, with the reach of its slice convergence**
(Bamler III lines 7123–7131; Bamler II Theorem 9.31(c)). As (α1), and the chart images of every
point `x ∈ S` converge within `C`, along `κ₁`, to `x` itself at time `-5/8`.

*Truth check.* The slice convergence of the glued maps `Dg` of Theorem 9.31 read on the flow-box
chart of `S` has charts `Dg.map i x`, and `Dg.point_tendsto` is exactly this reach (along the
whole sequence, hence along `κ₁`). Not vacuous (flat `ℝ⁴`, identity charts). Proved in
`CentredLimitWindowCoordinateReachProof.lean`. -/
def CentredLimitWindowCoordinateStatement' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ (x₀ : SliceManifold R.flow (-5 / 8) 4) (κ₁ : ℕ → ℕ), StrictMono κ₁ →
    ∃ Lc : SliceConvergence (h.limitRow Y hent) φ (-5 / 8) (windowSliceMetric R.flow x₀),
      (∀ x : windowSliceComponent R.flow x₀, CentredLimitPointsConverge C κ₁ (fun _ => -5 / 8)
        (fun n => Lc.chart (κ₁ n) x)
        (((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) : R.flow.SpaceTime)) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ yS : Fin 2 → windowSliceComponent R.flow x₀ → ℝ,
        Lc.CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p) (κ₁ ∘ ψ) yS ∧
        (∀ a b x, (windowSliceMetric R.flow x₀).inner x
          (gradientFun (windowSliceMetric R.flow x₀) (yS a) x)
          (gradientFun (windowSliceMetric R.flow x₀) (yS b) x) = if a = b then 1 else 0) ∧
        ∀ a x, hessTensorAt (windowSliceMetric R.flow x₀) (yS a) x = 0

/-- **Child (α3a′): the fiber `{ȳ = 0}` of `S` and the level set `Σ∞` of `yinf` correspond**
(Bamler III lines 7140–7143: "the image `Σ⁰∞(t)` of `Σ⁰∞` under the flow of the time vector
field corresponds to `ℛ'⁰_t × {0}`"). The binders of (α3a), with the reach of `Lc` along `κ ∘ κ'`.
(Forward) every `x ∈ S` with `ȳ(x) = 0` is linked (`WindowFiberLink`) to a point `q'` of the
connected component of `q` in `c` with `yinf(q') = 0`. (Closure) a point `q'` of that component
with `yinf(q') = 0` that lies in the closure of the linked level points is itself linked to a
fiber point of `S`.

*Route.* (i) Time constancy: `y∞` is parallel and solves the heat equation (`Lem_conv_P_star`), so
the rows' coordinates at the same manifold point at row times `T - 5/8` and `T - 1/2` differ by
`o(1)` locally; the reach (at `-5/8`) and `htie` (at `-1/2`) identify `ȳ` on `S` with `yinf`
along worldlines. Hence `ȳ(x₀) = yinf(q) = 0` through `hconv`, and linked points have equal
values. (ii) Let `Σ'` be the fiber points linked to the level set in the component of `q`. It
contains `x₀`; it is open in the fiber (the level set is a `2`-manifold, flows are open
embeddings, (i)); it is closed in the fiber: for `xₖ → x` in the fiber the linked points are
Cauchy for `c.metric (-1/2)` (the time flow is an isometry on `[-5/8, -1/2]` by flatness and
continuity at `-1/2`; continuation along short fiber paths), so by `hfib` they converge in the
component, and `hsurv` flows the limit back to `x`. The fiber is connected (`Φ`-projection of
the connected `S`), so `Σ'` is the fiber. The closure clause: the limit of linked level points
flows back (`hsurv`) to a limit of fiber points of `S` (continuity of the flow box). Size:
300–400 per clause; split (i)/(ii)/(closure) if needed.

*Hand truth check.* The translation counterexample to (α3a) is excluded by the reach (`Lc.chart`
images of `x` converge to `x`, so `ȳ` is the true coordinate). Disconnected carriers: the
forward clause asserts `q'` in the component of `q` only, which (ii) gives from `hfib` about
`q`; other components of `c` are never claimed complete. Not vacuous (flat `ℝ⁴`: the fiber is
`ℝ² × {0}`, linked to the plane `yinf = 0`). Risk: the closure clause needs that a fiber point of
the closure of `S` whose worldline survives `(-3/4, -1/2]` (per time, `hsurv`) lies on one chart
over `(-3/4, -1/2)`, i.e. is a window point; in the paper's picture (the product region
`ℛ'⁰ × ℝ²` over the window) it is, and no counterexample is known. -/
def CentredLimitWindowFiberOriginStatement' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    (∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = 4 →
      ∀ q, metricRm04At (c.metric s) q = 0) →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times) (hc₀d : c₀.dim = 4) (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times),
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (c : R.flow.RegularChart) (q : c.Carrier)
      (hq : (-1 / 2 : ℝ) ∈ c.times) (yinf : Fin 2 → c.Carrier → ℝ),
      c.dim = 4 → (-1 / 2 : ℝ) ∈ interior c.times →
      c.toSpaceTime (q, ⟨-1 / 2, hq⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (yinf a)) →
      (∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
        (∀ a b q', (c.metric (-1 / 2)).inner q' (gradientFun (c.metric (-1 / 2)) (yinf a) q')
          (gradientFun (c.metric (-1 / 2)) (yinf b) q') = if a = b then 1 else 0) ∧
        ∀ a q', hessTensorAt (c.metric (-1 / 2)) (yinf a) q' = 0) →
      (∀ a, yinf a q = 0) →
      (∀ (q' : c.Carrier) (xs : ∀ n, (X (φ (κ (κ' n)))).data.M),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
        ∀ a, Tendsto (fun n => centredSplitCoord (B (φ (κ (κ' n)))) (y (φ (κ (κ' n))))
          (z (φ (κ (κ' n)))).time (p (φ (κ (κ' n)))) a (xs n)) atTop (𝓝 (yinf a q'))) →
      (∀ r : ℝ, IsCompact ({q' | ∀ a, yinf a q' = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))) →
      (∀ q' : c.Carrier, (∀ a, yinf a q' = 0) → ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
        ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          t ∈ c'.times ∧ uIcc t (-1 / 2) ⊆ c'.times ∧
          c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
    ∀ (Lc : SliceConvergence (h.limitRow Y hent) φ (-5 / 8)
        (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))),
      (∀ x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -5 / 8)
          (fun n => Lc.chart ((κ ∘ κ') n) x)
          (((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) : R.flow.SpaceTime)) →
    ∀ (ψ : ℕ → ℕ), StrictMono ψ →
    ∀ yS : Fin 2 → windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) → ℝ,
      Lc.CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p) (κ ∘ κ' ∘ ψ) yS →
      (∀ a b x, (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)).inner x
        (gradientFun (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) (yS a) x)
        (gradientFun (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) (yS b) x) =
          if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))
        (yS a) x = 0) →
    ∀ Φ : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) ×
        EuclideanSpace ℝ (Fin 2) → windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
      Continuous Φ → (∀ x, Φ (x, 0) = x) → (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x v, windowVec yS (Φ (x, v)) = windowVec yS x + v) →
    (∀ x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t), windowVec yS x = 0 →
      ∃ q' : c.Carrier, q' ∈ connectedComponent q ∧ (∀ a, yinf a q' = 0) ∧
        WindowFiberLink c hq q' (x : SliceManifold R.flow (-5 / 8) 4)) ∧
    ∀ q' : c.Carrier, q' ∈ connectedComponent q → (∀ a, yinf a q' = 0) →
      q' ∈ closure {q'' : c.Carrier | ∃ x : windowSliceComponent R.flow
        (windowCentrePoint c₀ q₀ hc₀d hc₀t), windowVec yS x = 0 ∧
          WindowFiberLink c hq q'' (x : SliceManifold R.flow (-5 / 8) 4)} →
      ∃ x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t), windowVec yS x = 0 ∧
        WindowFiberLink c hq q' (x : SliceManifold R.flow (-5 / 8) 4)

/-- **Child (α3b′): the fiber `{ȳ = 0}` meets closed balls of `S` in compact sets** (Bamler III
lines 7140–7143). The binders of (α3b), with `horig` replaced by the two clauses of (α3a′): every
fiber point is linked to the level set of `yinf` in the component of `q`, and a level point of
that component in the closure of the linked ones is linked to a fiber point.

*Route.* Let `f` send a fiber point to its linked level point (unique: `c` is injective and the
worldlines are unique, the charts being compatible under `H`-concentration). `f` is continuous and
locally `1`-Lipschitz from `d_S` to `d_c` (the time flow over `[-5/8, -1/2]` is an isometry by
flatness, `Ric = 0`, and continuity at `-1/2`). For fiber points `x₁, xₖ` in `closure B(q', r)`,
project a path of `S` of length `≤ 2r + ε` by `P = Φ(·, -ȳ)` (`2`-Lipschitz by `hiso`, `hlip`) to a
fiber path; its `f`-image is a path of `c` of length `≤ 4r + 2ε`. As `f(x₁)` lies in the
component of `q` (finite distance), the `f(xₖ)` lie in one compact set of `hfib`; a subsequence
converges to `z` in the component (components are closed); by the closure clause `z = f(x∞)`
for a fiber point `x∞`, and the local inverse flow gives `xₖ → x∞`. So the closed set
`{ȳ = 0} ∩ closure B(q', r)` of the metrizable `S` is sequentially compact. Size: 300–400.

*Hand truth check.* The two-piece counterexample to (α3b) is excluded: fiber points must be linked
into the component of `q`, and there an incomplete fiber would give, by the isometric flow, a
`d_c`-Cauchy sequence of level points without limit, against `hfib`. Not vacuous (flat `ℝ⁴`:
closed discs). The translated fiber (`ȳ(x₀) ≠ 0`) is harmless: it must still be linked into the
component of `q`, and the argument does not use `x₀`. -/
def CentredLimitWindowFiberCompactStatement' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    (∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = 4 →
      ∀ q, metricRm04At (c.metric s) q = 0) →
    ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier) (hc₀d : c₀.dim = 4)
      (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times)
      (c : R.flow.RegularChart) (q : c.Carrier) (hq : (-1 / 2 : ℝ) ∈ c.times)
      (yinf : Fin 2 → c.Carrier → ℝ),
      c.dim = 4 → (-1 / 2 : ℝ) ∈ interior c.times →
      (∀ r : ℝ, IsCompact ({q' | ∀ a, yinf a q' = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))) →
    ∀ yS : Fin 2 → windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) → ℝ,
      (∀ a, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (yS a)) →
      (∀ a b x, (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)).inner x
        (gradientFun (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) (yS a) x)
        (gradientFun (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) (yS b) x) =
          if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))
        (yS a) x = 0) →
    ∀ Φ : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) ×
        EuclideanSpace ℝ (Fin 2) → windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
      Continuous Φ → (∀ x, Φ (x, 0) = x) → (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x v, windowVec yS (Φ (x, v)) = windowVec yS x + v) →
      (∀ x x' v, riemannianEDistOf (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))
        (Φ (x, v)) (Φ (x', v)) =
          riemannianEDistOf (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) x x') →
      (∀ x x', edist (windowVec yS x) (windowVec yS x') ≤
        riemannianEDistOf (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) x x') →
      (∀ x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t), windowVec yS x = 0 →
        ∃ q' : c.Carrier, q' ∈ connectedComponent q ∧ (∀ a, yinf a q' = 0) ∧
          WindowFiberLink c hq q' (x : SliceManifold R.flow (-5 / 8) 4)) →
      (∀ q' : c.Carrier, q' ∈ connectedComponent q → (∀ a, yinf a q' = 0) →
        q' ∈ closure {q'' : c.Carrier | ∃ x : windowSliceComponent R.flow
          (windowCentrePoint c₀ q₀ hc₀d hc₀t), windowVec yS x = 0 ∧
            WindowFiberLink c hq q'' (x : SliceManifold R.flow (-5 / 8) 4)} →
        ∃ x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
          windowVec yS x = 0 ∧ WindowFiberLink c hq q' (x : SliceManifold R.flow (-5 / 8) 4)) →
    ∀ (q' : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) (r : ℝ),
      IsCompact ({x | windowVec yS x = 0} ∩ closure (riemannianBallOf
        (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) q' r))

/-! ## The assembly -/

/-- **`CentredLimitFlatTranslationSliceStatement` (child 7b-1(α)) over the repaired children.**
As `centredLimitFlatTranslationSlice_of_children`, with (α1′) giving `Lc` once together with its
reach along `κ ∘ κ'`, which is passed to (α3a′); (α3a′)'s two clauses are passed to (α3b′). The
open child (α2a) is applied to the same `Lc`, `ψ`, `y∞` (its binder is universal in `Lc`). -/
theorem centredLimitFlatTranslationSlice_of_children'
    (h1 : CentredLimitWindowCoordinateStatement'.{u} E)
    (h2a : CentredLimitWindowGradientLinesStatement.{u} E)
    (h2b : ParallelGradientTranslationStatement.{u})
    (hL : OrthonormalGradientLipschitzStatement.{u})
    (h3a : CentredLimitWindowFiberOriginStatement'.{u} E)
    (h3b : CentredLimitWindowFiberCompactStatement'.{u} E) :
    CentredLimitFlatTranslationSliceStatement.{u} E := by
  intro _ hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv
  obtain ⟨Lc, hreach, ψ, hψ, yS, hcl, hgr, hhe⟩ := h1 hdim A X e y w T₀ L z p B δ D h Y hent φ R
    C hlim (windowCentrePoint c₀ q₀ hc₀d hc₀t) (κ ∘ κ') (hκ.comp hκ')
  have hlines := h2a hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim
    (windowCentrePoint c₀ q₀ hc₀d hc₀t) Lc ((κ ∘ κ') ∘ ψ) ((hκ.comp hκ').comp hψ) yS hcl hgr hhe
  obtain ⟨Φ, hΦ, hΦ0, hadd, hshift, hiso, hmove⟩ :=
    h2b 4 _ (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) yS hcl.1 hgr hhe
      hlines
  have hlip := hL 4 _ (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) yS hcl.1 hgr
  obtain ⟨hfwd, hback⟩ := h3a hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ
    c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc
    hreach ψ hψ yS hcl hgr hhe Φ hΦ hΦ0 hadd hshift
  have hcpt := h3b hdim R (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated hRm c₀ q₀ hc₀d hc₀t c q
    hq yinf hcd hint hfib yS hcl.1 hgr hhe Φ hΦ hΦ0 hadd hshift hiso hlip hfwd hback
  refine ⟨windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
    ⟨windowCentrePoint c₀ q₀ hc₀d hc₀t, windowCentrePoint_mem c₀ q₀ hc₀d hc₀t⟩,
    (window_subset_Ioo.trans hc₀t) ⟨by norm_num, by norm_num⟩, windowVec yS, Φ, rfl,
    fun x hx => windowSliceComponent_subset _ _ hx, hΦ, fun x => ?_, fun x => ?_, hmove, hlip,
    hcpt⟩
  · rw [hshift]
    exact add_neg_cancel _
  · rw [hadd, neg_add_cancel, hΦ0]

end RicciFlow.Bamler.Structure
