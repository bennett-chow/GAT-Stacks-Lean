/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberOriginChildren
import DifferentialGeometry.Geometry.Metric.Comparison.Finiteness

/-! # Child (κ3) of (α3a′): the linked fiber points are closed in the fiber

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7131 and 7140–7143 (the time flow is an isometry on the flat window; the level set `Σ⁰∞` is
complete). The frozen (κ3) `CentredLimitWindowFiberClosedStatement`
(`CentredLimitWindowFiberOriginChildren.lean`) is closed by
`centredLimitWindowFiberClosed_of_children` over the sibling (κ1)
`CentredLimitWindowFiberConstancyStatement` (owned elsewhere) and two new children:

* (κ3a) `CentredLimitWindowFiberChainStatement`: near a fiber point `x`, every fiber point is
  joined to `x` by chains in the fiber of arbitrarily small mesh and bounded total length.
* (κ3b) `CentredLimitWindowFiberStepStatement`: near every level point of the component of `q`,
  linked fiber points can be moved by a uniform small step along the fiber, with the linked level
  point moving at most as far (the time flow is a local isometry, `Rm = 0`).

## Phase 1: the statement is true (checked by hand)

Let `Σ` be the level set `{yinf = 0}` in the component of `q`. By `hfib` its closed
`d_c`-balls are compact. The back-flow `β : Σ → S` (the point at `-5/8` of the worldline,
`hsurv` at `t = -5/8`, unique by compatibility) is a local isometry onto open subsets of the
fiber `F₀ = {ȳ = 0}` (flat window, `hRm`; continuity at `-1/2`). A local isometry from a space
with compact closed balls lifts rectifiable paths: the lift of a path of length `ℓ` from `q₁`
stays in the compact `Σ ∩ B̄(q₁, ℓ)`, so it has a uniform step size there. Given `x ∈ F₀` in
the closure of `Λ`, pick `x₁ ∈ Λ` near `x`, linked to `q₁`, and lift a short fiber path from
`x₁` to `x`; its end is linked to `x`. Not vacuous (flat `ℝ⁴`: `Λ = F₀ = ℝ² × 0`). A
disconnected carrier does not break it: only the component of `q` is used, and `β` of it is
open-closed in the connected `F₀`. The difficulty is not `S`-side completeness (which is not
assumed) but properness on the `c`-side, which `hfib` supplies.

## The assembly (proved here)

Pick `x₁ ∈ Λ` in the (κ3a) neighbourhood of `x`, linked to `q₁`, and the chain bound `C`.
The set `K = Σ ∩ B̄(q, d(q, q₁) + C + 1)` is compact (`hfib`); cover it by the (κ3b)
neighbourhoods and take the least step `ρ₀` of a finite subcover. A (κ3a) chain of mesh `ρ₀`
from `x₁` to `x` is lifted step by step by (κ3b): the lifted points stay within the chain
length `≤ C` of `q₁` (triangle inequality), so in `K` (levels by (κ1)), and the last one is
linked to `x`.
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

/-- **Child (κ3a): fiber chains of bounded length.** The binders of (α3a′). Near a fiber point
`x` of `S`, every fiber point `a` is joined to `x` by chains in the fiber `{ȳ = 0}` of every
mesh `ρ > 0` (in the intrinsic distance of `S`) whose total length is bounded independently
of `ρ`.

*Truth check.* `yS` is smooth (`hcl`) with orthonormal gradients (`hgr`), so the fiber is an
embedded smooth surface; near `x` it is the graph of a smooth map in a chart, so `a` and `x`
are joined by a `C¹` path in the fiber of finite length `ℓ`, and subdividing it gives chains
of every mesh with total length `≤ ℓ`. (With `hhe` and the flatness of `S`, `hRm` at `-5/8`,
the fiber is even totally geodesic and flat, and straight segments work.) Only `S`-side data is
used; `Φ` is not (it carries no metric information). Not vacuous (flat `ℝ⁴`, segments).
Size: 250–400 (implicit-function chart of the fiber and the length of a `C¹` path). -/
def CentredLimitWindowFiberChainStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t), windowVec yS x = 0 →
      ∀ᶠ a in 𝓝 x, windowVec yS a = 0 → ∃ C : ℝ, ∀ ρ : ℝ≥0∞, 0 < ρ →
        ∃ (m : ℕ) (zs : ℕ → windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)),
          zs 0 = a ∧ zs m = x ∧ (∀ i, windowVec yS (zs i) = 0) ∧
          (∀ i < m, riemannianEDistOf
            (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) (zs i) (zs (i + 1)) <
              ρ) ∧
          ∑ i ∈ Finset.range m, riemannianEDistOf
            (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) (zs i) (zs (i + 1)) ≤
              ENNReal.ofReal C

/-- **Child (κ3b): the uniform lifting step** (Bamler III lines 7131, 7140–7143). The binders of
(α3a′). Every level point `q''` of the component of `q` has a neighbourhood `W` and a step
`ρ > 0` such that: if `x'` is a fiber point linked to `q' ∈ W` and `x₂` a fiber point with
`d_S(x', x₂) < ρ`, then `x₂` is linked to a point `q₂` of the component of `q` with
`d_c(q', q₂) ≤ d_S(x', x₂)`.

*Truth check.* `hsurv` at `t = -5/8` gives a chart `c''` over `[-5/8, -1/2]` through
`c(q'', -1/2)`, of dimension `4`. By `hRm` (`Ric = 0` on `[-5/8, -1/2)`) its metric is constant
there and, by continuity, at `-1/2`. Take `W` with `c(W, -1/2)` inside `c''(V, -1/2)` for a
relatively compact `V`; by uniqueness of worldlines (compatible charts) a point `x'` linked to
`q' ∈ W` is `c''(b', -5/8)`. Choose `ρ` so that `S`-balls of radius `2ρ` about `c''(V, -5/8)`
lie in the `c''`-image (compactness of `V̄`); then `x₂ = c''(b₂, -5/8)` and `q₂` with
`c(q₂, -1/2) = c''(b₂, -1/2)` (open image of `c`) is linked to `x₂` through `c''`, at
`d_c(q', q₂) = d_{c''}(b', b₂) = d_S(x', x₂)` (local isometries, constant metric); finite
distance keeps `q₂` in the component of `q`. Not vacuous (flat `ℝ⁴`, equality). Size: over 400
expected; split off the constancy of the metric under `Rm = 0` and the worldline uniqueness. -/
def CentredLimitWindowFiberStepStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ q'' : c.Carrier, q'' ∈ connectedComponent q → (∀ a, yinf a q'' = 0) →
      ∃ W ∈ 𝓝 q'', ∃ ρ : ℝ≥0∞, 0 < ρ ∧ ∀ q' ∈ W,
        ∀ x' x₂ : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
        WindowFiberLink c hq q' (x' : SliceManifold R.flow (-5 / 8) 4) → windowVec yS x' = 0 →
        windowVec yS x₂ = 0 → riemannianEDistOf
          (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) x' x₂ < ρ →
        ∃ q₂ : c.Carrier, q₂ ∈ connectedComponent q ∧
          WindowFiberLink c hq q₂ (x₂ : SliceManifold R.flow (-5 / 8) 4) ∧
          riemannianEDistOf (c.metric (-1 / 2)) q' q₂ ≤ riemannianEDistOf
            (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) x' x₂

/-- Riemannian distance is finite within a connected component: the points at finite distance
from `x` form a clopen set. -/
private theorem windowFiberClosed_edist_ne_top {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 d) M) {x z : M} (hz : z ∈ connectedComponent x) :
    riemannianEDistOf g x z ≠ ⊤ := by
  have hnear : ∀ {O w : M}, riemannianEDistOf g O w ≠ ⊤ →
      ∀ᶠ w' in 𝓝 w, riemannianEDistOf g O w' ≠ ⊤ := by
    intro O w hw
    have h := eventually_riemannianEDistOf_ne_top (P := Unit) (fun _ => g) g (τ := ()) hw
    exact ((continuous_const.prodMk continuous_id).tendsto w).eventually h
  have hA : IsClopen {w | riemannianEDistOf g x w ≠ ⊤} := by
    refine ⟨?_, isOpen_iff_mem_nhds.2 fun w hw => hnear hw⟩
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun w hw => ?_)
    have hww : riemannianEDistOf g w w ≠ ⊤ := by rw [riemannianEDistOf_self]; simp
    filter_upwards [hnear hww] with w' hw' hxw'
    refine hw (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hxw', ?_⟩)
      (riemannianEDistOf_triangle g x w' w))
    rwa [riemannianEDistOf_comm]
  have hx : x ∈ {w | riemannianEDistOf g x w ≠ ⊤} := by
    change riemannianEDistOf g x x ≠ ⊤
    rw [riemannianEDistOf_self]; simp
  exact hA.connectedComponent_subset hx hz

/-! ## The assembly -/

/-- **(κ3) over (κ1), (κ3a), (κ3b).** Lift a (κ3a) chain from a nearby linked fiber point to `x`
by the (κ3b) steps, with a uniform step from a finite subcover of the compact
`Σ ∩ B̄(q, d(q, q₁) + C + 1)` (`hfib`). -/
theorem centredLimitWindowFiberClosed_of_children
    (h1 : CentredLimitWindowFiberConstancyStatement.{u} E)
    (hchain : CentredLimitWindowFiberChainStatement.{u} E)
    (hstep : CentredLimitWindowFiberStepStatement.{u} E) :
    CentredLimitWindowFiberClosedStatement.{u} E := by
  intro _ hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe Φ hΦ hΦ0 hadd hshift x hx0 hxcl
  have hcon := h1 hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS
    hcl hgr hhe Φ hΦ hΦ0 hadd hshift
  have hch := hchain hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS
    hcl hgr hhe Φ hΦ hΦ0 hadd hshift x hx0
  have hst := hstep hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS
    hcl hgr hhe Φ hΦ hΦ0 hadd hshift
  set dS := riemannianEDistOf (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))
    with hdS
  set dc := riemannianEDistOf (c.metric (-1 / 2)) with hdc
  -- a linked fiber point has a level partner (κ1)
  have hlev : ∀ (x' : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))
      (q' : c.Carrier), windowVec yS x' = 0 →
      WindowFiberLink c hq q' (x' : SliceManifold R.flow (-5 / 8) 4) → ∀ a, yinf a q' = 0 := by
    intro x' q' h0 hl a
    rw [← hcon x' q' hl a]
    simpa [windowVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v a) h0
  -- a linked point near `x`, and its chain bound
  obtain ⟨x₁, hx₁V, hx₁Λ⟩ := mem_closure_iff_nhds.1 hxcl _ hch
  obtain ⟨hx₁0, q₁, hq₁, hl₁⟩ := hx₁Λ
  obtain ⟨Cc, hCc⟩ := hx₁V hx₁0
  -- the compact piece of the level set
  have hfin : dc q q₁ ≠ ⊤ := windowFiberClosed_edist_ne_top _ hq₁
  set Rr : ℝ := (dc q q₁).toReal + max Cc 0 + 1 with hRr
  set K : Set c.Carrier := ({q' | ∀ a, yinf a q' = 0} ∩
    closure (riemannianBallOf (c.metric (-1 / 2)) q Rr)) ∩ connectedComponent q with hKdef
  have hK : IsCompact K := (hfib Rr).inter_right isClosed_connectedComponent
  have hloc : ∀ q'' ∈ K, ∃ W ∈ 𝓝 q'', ∃ ρ : ℝ≥0∞, 0 < ρ ∧ ∀ q' ∈ W,
      ∀ x' x₂ : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
      WindowFiberLink c hq q' (x' : SliceManifold R.flow (-5 / 8) 4) → windowVec yS x' = 0 →
      windowVec yS x₂ = 0 → dS x' x₂ < ρ →
      ∃ q₂ : c.Carrier, q₂ ∈ connectedComponent q ∧
        WindowFiberLink c hq q₂ (x₂ : SliceManifold R.flow (-5 / 8) 4) ∧
        dc q' q₂ ≤ dS x' x₂ :=
    fun q'' hq'' => hst q'' hq''.2 hq''.1.1
  choose! W hW ρ hρ hP using hloc
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover W hW
  have hρ₀ : 0 < t.inf ρ := (Finset.lt_inf_iff ENNReal.zero_lt_top).2 fun j hj => hρ j (htK j hj)
  obtain ⟨m, zs, hz0, hzm, hzf, hzs, hsum⟩ := hCc (t.inf ρ) hρ₀
  -- the distance budget
  have hbudget : ∀ q' : c.Carrier, dc q₁ q' ≤ ENNReal.ofReal Cc →
      q' ∈ riemannianBallOf (c.metric (-1 / 2)) q Rr := by
    intro q' hq'
    change dc q q' < ENNReal.ofReal Rr
    have h0 : (0 : ℝ) ≤ (dc q q₁).toReal := ENNReal.toReal_nonneg
    calc dc q q' ≤ dc q q₁ + dc q₁ q' := riemannianEDistOf_triangle _ q q₁ q'
      _ ≤ ENNReal.ofReal (dc q q₁).toReal + ENNReal.ofReal (max Cc 0) := by
          rw [ENNReal.ofReal_toReal hfin]
          exact add_le_add le_rfl (hq'.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      _ = ENNReal.ofReal ((dc q q₁).toReal + max Cc 0) :=
          (ENNReal.ofReal_add h0 (le_max_right _ _)).symm
      _ < ENNReal.ofReal Rr := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          linarith
  -- lift the chain step by step
  have key : ∀ i ≤ m, ∃ q' ∈ connectedComponent q,
      WindowFiberLink c hq q' ((zs i : windowSliceComponent R.flow
        (windowCentrePoint c₀ q₀ hc₀d hc₀t)) : SliceManifold R.flow (-5 / 8) 4) ∧
      dc q₁ q' ≤ ∑ j ∈ Finset.range i, dS (zs j) (zs (j + 1)) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨q₁, hq₁, ?_, by simp [hdc, riemannianEDistOf_self]⟩
      rw [hz0]
      exact hl₁
    | succ i ih =>
      intro hi
      obtain ⟨q', hq', hl', hd'⟩ := ih (by omega)
      have hsumi : ∑ j ∈ Finset.range i, dS (zs j) (zs (j + 1)) ≤
          ∑ j ∈ Finset.range m, dS (zs j) (zs (j + 1)) :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
      have hq'K : q' ∈ K :=
        ⟨⟨hlev (zs i) q' (hzf i) hl', subset_closure (hbudget q' (hd'.trans (hsumi.trans hsum)))⟩,
          hq'⟩
      obtain ⟨j, hjt, hq'W⟩ := mem_iUnion₂.1 (hcov hq'K)
      obtain ⟨q₂, hq₂, hl₂, hd₂⟩ := hP j (htK j hjt) q' hq'W (zs i) (zs (i + 1)) hl' (hzf i)
        (hzf (i + 1)) ((hzs i (by omega)).trans_le (Finset.inf_le hjt))
      refine ⟨q₂, hq₂, hl₂, ?_⟩
      rw [Finset.sum_range_succ]
      exact (riemannianEDistOf_triangle _ q₁ q' q₂).trans (add_le_add hd' hd₂)
  obtain ⟨q', hq', hl', -⟩ := key m le_rfl
  refine ⟨hx0, q', hq', ?_⟩
  rw [← hzm]
  exact hl'

end RicciFlow.Bamler.Structure
