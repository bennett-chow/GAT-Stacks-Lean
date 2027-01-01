/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatTranslationSliceChildrenPrime

/-! # Children of (α3a′): the fiber of `S` and the level set of `yinf`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7131–7144. Units as in `CentredLimitFlatTranslationSliceChildren.lean`.

The frozen (α3a′) `CentredLimitWindowFiberOriginStatement'`
(`CentredLimitFlatTranslationSliceChildrenPrime.lean`) is closed by
`centredLimitWindowFiberOrigin_of_children` over four named children. Each takes the binders of
(α3a′) verbatim; only the conclusion changes. `Λ = windowFiberLinkedSet` is the set of fiber
points `x ∈ S` (`ȳ(x) = 0`) linked (`WindowFiberLink`) to a point `q'` of the connected
component of `q` in `c`.

* (κ1) `CentredLimitWindowFiberConstancyStatement` (time constancy): a linked pair has equal
  coordinates, `ȳ(x) = yinf(q')`.
* (κ2) `CentredLimitWindowFiberOpenStatement`: `Λ` is open in the fiber `{ȳ = 0}`.
* (κ3) `CentredLimitWindowFiberClosedStatement`: `Λ` is closed in the fiber.
* (κ4) `CentredLimitWindowLevelSurvivalStatement` (the survival step): a level point of the
  component of `q` in the closure of the linked level points has its worldline point at `-5/8`
  in `S`, linked to it.

## The assembly (proved here)

`x₀ = c₀(q₀, -5/8)` is linked to `q` through `c₀` (whose times contain `(-3/2, 0)`), so by (κ1)
`ȳ(x₀) = yinf(q) = 0` and `x₀ ∈ Λ`. The fiber is the image of the connected `S` under the
continuous `x ↦ Φ(x, -ȳ(x))`, hence preconnected; `Λ` is clopen in it by (κ2), (κ3); so `Λ` is
the whole fiber: the forward clause. The closure clause is (κ4) followed by (κ1).

## Phase 1: no counterexample (checked by hand)

The risk named in (α3a′) is the closure clause: a limit `q'` of linked level points has a
worldline surviving each time of `(-3/4, -1/2]` (`hsurv`), maybe on charts that shrink as
`t ↓ -3/4`. Candidates examined: (a) per-time survival on shrinking charts with singular points
`s_t` approaching the worldline as `t ↓ -3/4`; (b) a neckpinch at the window's end; (c) tip or
boundary points of a cone factor; (d) a chart `c` whose carrier is a finite cover of
`ℝ⁴ \ P`, `P` a plane parallel to `{y∞ = 0}` (several complete level sheets in the component of
`q`). (d) satisfies `hfib` but the clause holds (`WindowFiberLink` reads only the spacetime image).
(a)–(c) are excluded in the true limit: by `Thm_limit_from_strong_splitting` and
`Prop_eps_reg_codim_2` (line 7131), `ℛ_{(-∞,-1/2)} ≅ ℛ' × ℝ²`, so the singular set near the
window is `ℝ²`-invariant, of codimension `≤ 2`, hence empty there; with `Rm = 0` (`hRm`) the
component `Σ⁰` of the level set is complete (`hfib`: intrinsic balls lie in `c`-balls) and
flows (`hsurv`, isometrically) to complete slices `ℛ'⁰_t × ℝ²` for every `t` in the window
(lines 7140–7143). So the component of `ℛ_{(-3/4,-1/2)}` through the worldline of `x∞` is a
constant flat flow, every point of it is a window point, and its slice `-5/8` lies in `S`. The
worldline of `q'` meets that component (through `c × (-1/2 - ε, -1/2)`, `q'` in the component of
`q`), so its point at `-5/8` is in `S`, linked to `q'` by the `hsurv` chart at `t = -5/8`.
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

/-- **The linked fiber points** `Λ`: the points `x` of the window component `S` with `ȳ(x) = 0`
linked (`WindowFiberLink`) to a point `q'` of the connected component of `q` in `c` (by (κ1),
`yinf(q') = ȳ(x) = 0`). -/
def windowFiberLinkedSet {I : Set ℝ} {F : MetricFlow.{u} I} (c : F.RegularChart) (q : c.Carrier)
    (hq : (-1 / 2 : ℝ) ∈ c.times) (x₀ : SliceManifold F (-5 / 8) 4)
    (yS : Fin 2 → windowSliceComponent F x₀ → ℝ) :
    Set (windowSliceComponent F x₀) :=
  {x | windowVec yS x = 0 ∧ ∃ q' : c.Carrier, q' ∈ connectedComponent q ∧
    WindowFiberLink c hq q' (x : SliceManifold F (-5 / 8) 4)}

/-- **Child (κ1): time constancy along links** (Bamler III lines 7127–7131; `Lem_conv_P_star`).
The binders of (α3a′). If `x ∈ S` is linked to `q' ∈ c` then `ȳ(x) = yinf(q')`.

*Truth check.* The rows' coordinates converge locally smoothly on `ℛ` to `y∞`, a solution of the
heat equation with `∇²y∞ = 0` on `ℛ_{(-∞,-1/2)}` (`Thm_limit_from_strong_splitting`), so
`∂ₜ y∞ = Δ y∞ = 0` along the worldline of the link chart over `[-5/8, -1/2)`, and `y∞` is
continuous at `-1/2`. The reach of `Lc` identifies `ȳ(x)` with `y∞(x)`, and `htie` identifies
`yinf(q')` with `y∞(c(q', -1/2))`. Not vacuous (flat `ℝ⁴`, identity charts, `ȳ = yinf = ` the
last two coordinates). Size: 300–400 (row-level heat equation on a compact tube). -/
def CentredLimitWindowFiberConstancyStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ (x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))
      (q' : c.Carrier), WindowFiberLink c hq q' (x : SliceManifold R.flow (-5 / 8) 4) →
        ∀ a, yS a x = yinf a q'

/-- **Child (κ2): the linked fiber points are open in the fiber.** The binders of (α3a′). Every
point of `Λ` has a neighbourhood in `S` whose fiber points lie in `Λ`.

*Truth check.* If `x = c'(b, -5/8)` is linked to `q'` by `c'` over `[-5/8, -1/2]`, the slice map
of `c'` at `-5/8` is open, so a fiber point `x₁` near `x` is `c'(b₁, -5/8)` with `b₁` near `b`;
then `c'(b₁, -1/2) = c(q₁, -1/2)` with `q₁` near `q'` (`c` is an open embedding of
`Carrier × times`), hence in the open component of `q`. Pure chart topology (condition (2) of
a regular chart). Not vacuous (flat `ℝ⁴`). Proved in `CentredLimitWindowFiberOriginProof.lean`. -/
def CentredLimitWindowFiberOpenStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ x ∈ windowFiberLinkedSet c q hq (windowCentrePoint c₀ q₀ hc₀d hc₀t) yS,
      ∀ᶠ x₁ in 𝓝 x, windowVec yS x₁ = 0 →
        x₁ ∈ windowFiberLinkedSet c q hq (windowCentrePoint c₀ q₀ hc₀d hc₀t) yS

/-- **Child (κ3): the linked fiber points are closed in the fiber.** The binders of (α3a′). A
fiber point of `S` in the closure of `Λ` lies in `Λ`.

*Truth check.* For `xₖ ∈ Λ`, `xₖ → x`, the linked `qₖ` are level points (time constancy, as in
(κ1)) and `d_c`-bounded from `q` (the time flow over `[-5/8, -1/2]` is an isometry: `Rm = 0`
before `-1/2`, continuity at `-1/2`), so by `hfib` a subsequence converges to a level point `q'`
in the component of `q` (components are closed); `hsurv` at `t = -5/8` gives a chart through
`c(q', -1/2)` containing the worldlines of the `qₖ` for large `k`, so `x` is its point at
`-5/8`, linked to `q'`. Not vacuous (flat `ℝ⁴`). Size: 350–450; split off the isometry of the
time flow if longer. -/
def CentredLimitWindowFiberClosedStatement (E : Type uE) [NormedAddCommGroup E]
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
      x ∈ closure (windowFiberLinkedSet c q hq (windowCentrePoint c₀ q₀ hc₀d hc₀t) yS) →
      x ∈ windowFiberLinkedSet c q hq (windowCentrePoint c₀ q₀ hc₀d hc₀t) yS

/-- **Child (κ4): the survival step.** The binders of (α3a′). A level point `q'` of `yinf` in
the component of `q`, in the closure of the linked level points, has its worldline point at
`-5/8` in `S`, linked to `q'`.

*Truth check.* See the module docstring, Phase 1: in the true limit the component of
`ℛ_{(-3/4,-1/2)}` through the worldline of `x∞` is a constant flat flow (the product
`ℛ'⁰ × ℝ²` of lines 7140–7143, complete slices by `hfib`, `hsurv`, and the empty codimension-two
singular set of `Prop_eps_reg_codim_2`), so all its points are window points; the worldline of
`q'` meets it through `c` near time `-1/2`. Locally: the linked fiber points `xₖ` of a sequence
`qₖ → q'` converge (the `hsurv` chart of `q'` at `-5/8`) to the worldline point `x'` of `q'`; the
remaining claim is that `x'` lies on one chart over `(-3/4, -1/2)`. Not vacuous (flat `ℝ⁴`).
Size: over 400; the open part is the uniform window chart, which needs the product structure of
`ℛ_{(-3/4,-1/2)}` (a further child). -/
def CentredLimitWindowLevelSurvivalStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ q' : c.Carrier, q' ∈ connectedComponent q → (∀ a, yinf a q' = 0) →
      q' ∈ closure {q'' : c.Carrier | ∃ x : windowSliceComponent R.flow
        (windowCentrePoint c₀ q₀ hc₀d hc₀t), windowVec yS x = 0 ∧
          WindowFiberLink c hq q'' (x : SliceManifold R.flow (-5 / 8) 4)} →
      ∃ x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
        WindowFiberLink c hq q' (x : SliceManifold R.flow (-5 / 8) 4)

/-! ## The assembly -/

/-- **(α3a′) over (κ1)–(κ4).** The base point `x₀` is linked to `q` through `c₀`, so it lies in
`Λ` by (κ1). The fiber `{ȳ = 0}` is the image of the connected `S` under `x ↦ Φ(x, -ȳ(x))`;
`Λ` is clopen in it by (κ2), (κ3), hence the whole fiber, and (κ1) gives `yinf = 0` at the
linked points. The closure clause is (κ4) with (κ1). -/
theorem centredLimitWindowFiberOrigin_of_children
    (h1 : CentredLimitWindowFiberConstancyStatement.{u} E)
    (h2 : CentredLimitWindowFiberOpenStatement.{u} E)
    (h3 : CentredLimitWindowFiberClosedStatement.{u} E)
    (h4 : CentredLimitWindowLevelSurvivalStatement.{u} E) :
    CentredLimitWindowFiberOriginStatement'.{u} E := by
  intro _ hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe Φ hΦ hΦ0 hadd hshift
  have hcon := h1 hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS
    hcl hgr hhe Φ hΦ hΦ0 hadd hshift
  have hopen := h2 hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS
    hcl hgr hhe Φ hΦ hΦ0 hadd hshift
  have hclosed := h3 hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS
    hcl hgr hhe Φ hΦ hΦ0 hadd hshift
  have hsurv' := h4 hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS
    hcl hgr hhe Φ hΦ hΦ0 hadd hshift
  -- a linked point with `yinf = 0` has `ȳ = 0`
  have hvec : ∀ (x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))
      (q' : c.Carrier), (∀ a, yinf a q' = 0) →
      WindowFiberLink c hq q' (x : SliceManifold R.flow (-5 / 8) 4) → windowVec yS x = 0 := by
    intro x q' hq' hl
    ext a
    simp [windowVec, hcon x q' hl a, hq' a]
  -- the base point lies in `Λ`
  have h58 : (-5 / 8 : ℝ) ∈ c₀.times := hc₀t ⟨by norm_num, by norm_num⟩
  have hI : uIcc (-5 / 8 : ℝ) (-1 / 2) ⊆ c₀.times := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    exact hc₀t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let x₀ : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) :=
    ⟨windowCentrePoint c₀ q₀ hc₀d hc₀t, windowCentrePoint_mem c₀ q₀ hc₀d hc₀t⟩
  have hl₀ : WindowFiberLink c hq q (x₀ : SliceManifold R.flow (-5 / 8) 4) :=
    ⟨c₀, q₀, hq₀, h58, hI, hx.symm, rfl⟩
  have hx₀ : x₀ ∈ windowFiberLinkedSet c q hq (windowCentrePoint c₀ q₀ hc₀d hc₀t) yS :=
    ⟨hvec x₀ q hzero hl₀, q, mem_connectedComponent, hl₀⟩
  -- the fiber is preconnected
  have hvc : Continuous (windowVec yS) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => (hcl.1 a).continuous)
  have : PreconnectedSpace (windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) :=
    Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have hfibre : {x | windowVec yS x = 0} =
      range (fun x => Φ (x, -windowVec yS x)) := by
    ext x
    refine ⟨fun hx0 => ⟨x, ?_⟩, ?_⟩
    · simp only [mem_ofPred_eq] at hx0
      simp only [hx0, neg_zero, hΦ0]
    · rintro ⟨x', rfl⟩
      simp only [mem_ofPred_eq, hshift, add_neg_cancel]
  have hpc : IsPreconnected {x | windowVec yS x = 0} := by
    rw [hfibre]
    exact isPreconnected_range (hΦ.comp (continuous_id.prodMk hvc.neg))
  have := Subtype.preconnectedSpace hpc
  -- `Λ` is clopen in the fiber
  let T : Set {x | windowVec yS x = 0} :=
    {x | (x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) ∈
      windowFiberLinkedSet c q hq (windowCentrePoint c₀ q₀ hc₀d hc₀t) yS}
  have hTo : IsOpen T := by
    refine isOpen_iff_mem_nhds.2 fun x hxT => ?_
    exact Filter.mem_of_superset
      (continuous_subtype_val.continuousAt.preimage_mem_nhds (hopen x hxT))
      fun x' hx' => hx' x'.2
  have hTc : IsClosed T := by
    refine closure_subset_iff_isClosed.1 fun x hxT => ?_
    exact hclosed x x.2 (map_mem_closure continuous_subtype_val hxT fun _ h => h)
  have hTu : T = univ := by
    rcases isClopen_iff.1 ⟨hTc, hTo⟩ with hT | hT
    · exact absurd (hT ▸ (show (⟨x₀, hx₀.1⟩ : {x | windowVec yS x = 0}) ∈ T from hx₀))
        (notMem_empty _)
    · exact hT
  refine ⟨fun x hx0 => ?_, fun q' hq' hz' hcl' => ?_⟩
  · have hxT : (⟨x, hx0⟩ : {x | windowVec yS x = 0}) ∈ T := hTu ▸ mem_univ _
    obtain ⟨-, q', hq', hl⟩ := hxT
    refine ⟨q', hq', fun a => ?_, hl⟩
    rw [← hcon x q' hl a]
    simpa [windowVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v a) hx0
  · obtain ⟨x, hl⟩ := hsurv' q' hq' hz' hcl'
    exact ⟨x, hvec x q' hz' hl, hl⟩

end RicciFlow.Bamler.Structure
