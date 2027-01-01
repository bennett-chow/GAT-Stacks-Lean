/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatTranslationSliceChildrenPrime
import RicciFlow.Bamler.Structure.Thm1550Full

/-! # Child (α2a), complete gradient lines on the window component: the reach-tied sibling

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7131
(`Thm_limit_from_strong_splitting` (v), the splitting `eq_RR_RR_star_R_n_2`), and Theorem 15.50
(TeX line 5331, proof paragraphs 4–6); Bamler II 9.24 (worldlines, regular part). Units as in
`CentredLimitFlatTranslationSliceChildren.lean`.

## Refutation pass on the frozen (α2a): a quantifier risk, the same shape as (α3a)

`CentredLimitWindowGradientLinesStatement` quantifies over **every** slice convergence `Lc` onto
the window component `S`, and nothing ties `Lc.chart` to `C`. Through Theorem 15.50 one controls
`y∞` on the limit `R` (tied to `C`); for an untied `Lc` the coordinate limit is only
`yS = y∞ ∘ ι` for an isometric open embedding `ι : S → ℛ_{-5/8}` (limit of `D⁻¹ ∘ Lc`), and the
lines of `yS` are complete in `S` iff the `y∞`-lines from `ι(S)` stay in `ι(S)`. This fails in the
following configuration, which no binder of (α2a) visibly excludes: `ℛ_{-5/8} = ℝ⁴` flat, the
window component `S = ℝ⁴ ∖ P` with `P = {p} × ℝ²` the points whose worldlines leave the window
(`P` is a union of `y∞`-lines, so tied lines are fine), and `Lc = D ∘ ι` with `ι` a rotation of
`ℝ⁴` moving `P` to a plane `P'` transverse to the `y∞`-directions: `ι(S) = ℝ⁴ ∖ P'`, and the
`yS`-lines hit `P'`. Excluding it needs global geometry of the limit (static past, so window
points are all of `ℛ_{-5/8}`, plus rigidity of isometric embeddings of `N × ℝ²`). No concrete
centred rows realising it were constructed, so (α2a) is **not shown false**; but its proof is not
reachable by the Thm 15.50 route.

The consumer (`centredLimitFlatTranslationSlice_of_children'`) applies (α2a) only to the `Lc` of
(α1′), which carries its **reach** along `κ ∘ κ'`. So this file adds (add-only):

* (α2a′) `CentredLimitWindowGradientLinesStatement'`: (α2a) with the reach of `Lc` along `κ₁`
  and the coordinate limit along `κ₁ ∘ ψ`;
* `centredLimitWindowGradientLines'_of_children`: (α2a′) over three children and the
  statement-level premises `Thm1550CompletenessStatement E 4 2 2`,
  `Thm1550KernelIdentityStatement E 2`;
* `centredLimitFlatTranslationSlice_of_children''`: the frozen consumer (α) over (α1′), (α2a′),
  (α2b), (αL), (α3a′), (α3b′).

## Children of (α2a′)

* (γ1a) `CentredWindowLimitLinesStatement`: Theorem 15.50 at the window, on `R`.
* (γ1b) `WindowLineComponentStatement`: the slice lines from the window component stay in it.
* (γ2) `CalibratedLineIntegralCurveStatement` (generic): calibrated `1`-Lipschitz curves are
  integral curves of the gradient.

The glue identifies `yS = y∞` on `S` from the reach and the tie
(`CentredLimitPointTieAt`, as in `CentredLimitPointTieAt.eq_of_coordinateLimit`).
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

/-! ## Vocabulary -/

/-- **The window line data of `y∞` on a metric flow** (Theorem 15.50 (i)–(iii), (v), read at the
forward window `(-3/4, -1/2)`): orthonormal gradients and vanishing Hessians on every chart slice
at a window time, `∂_t y∞ = 0` at interior chart times in the window, and through every regular
point of a window slice a `1`-Lipschitz (for `d_t`) curve of regular points along which `y∞_l`
increases at unit rate. -/
def WindowLineData {I : Set ℝ} (F : MetricFlow.{u} I) (yinf : Fin 2 → F.SpaceTime → ℝ) : Prop :=
  (∀ (c : F.RegularChart) (s : ℝ) (hs : s ∈ c.times), s ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
    (∀ (j l : Fin 2) (p : c.Carrier), (c.metric s).inner p
      (gradientFun (c.metric s) (fun q => yinf j (c.toSpaceTime (q, ⟨s, hs⟩))) p)
      (gradientFun (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) p) =
        if j = l then 1 else 0) ∧
    ∀ (l : Fin 2) (p : c.Carrier),
      hessTensorAt (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) p = 0) ∧
  (∀ (c : F.RegularChart) (s : ℝ), s ∈ interior c.times → s ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
    ∀ (p : c.Carrier) (l : Fin 2), deriv (fun σ => c.chartValue (yinf l) σ p) s = 0) ∧
  ∀ t : I, (t : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) → ∀ x : F.Slice t,
    (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart → ∀ l : Fin 2,
      ∃ γ : ℝ → F.Slice t, γ 0 = x ∧ (∀ σ, (⟨t, γ σ⟩ : F.SpaceTime) ∈ F.regularPart) ∧
        LipschitzWith 1 γ ∧ ∀ σ, yinf l ⟨t, γ σ⟩ = yinf l ⟨t, x⟩ + σ

/-! ## The sibling statement -/

/-- **(α2a′): the gradient lines of a reach-tied `y∞` are complete in the window component.**
The binders of (α2a), with a subsequence `κ₁` along which the chart images of every `x ∈ S`
converge within `C` to `x` at time `-5/8` (the reach, as produced by (α1′)), and the coordinate
limit taken along `κ₁ ∘ ψ`.

*Truth check.* With the reach, `yS = y∞|_S` for the tied `y∞` of Theorem 15.50 (v) on `R`, whose
lines are complete in each window slice and preserve the window component (translations commute
with the time flow). Not vacuous (flat `ℝ⁴`). The untied counterexample shape of the module
docstring is excluded by the reach (`ι = id`). -/
def CentredLimitWindowGradientLinesStatement' (E : Type uE) [NormedAddCommGroup E]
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
    ∀ (x₀ : SliceManifold R.flow (-5 / 8) 4)
      (Lc : SliceConvergence (h.limitRow Y hent) φ (-5 / 8) (windowSliceMetric R.flow x₀))
      (κ₁ : ℕ → ℕ), StrictMono κ₁ →
      (∀ x : windowSliceComponent R.flow x₀, CentredLimitPointsConverge C κ₁ (fun _ => -5 / 8)
        (fun n => Lc.chart (κ₁ n) x)
        (((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) : R.flow.SpaceTime)) →
      ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ yS : Fin 2 → windowSliceComponent R.flow x₀ → ℝ,
      Lc.CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p) (κ₁ ∘ ψ) yS →
      (∀ a b x, (windowSliceMetric R.flow x₀).inner x
        (gradientFun (windowSliceMetric R.flow x₀) (yS a) x)
        (gradientFun (windowSliceMetric R.flow x₀) (yS b) x) = if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetric R.flow x₀) (yS a) x = 0) →
      ∀ a (x : windowSliceComponent R.flow x₀), ∃ γ : ℝ → windowSliceComponent R.flow x₀,
        γ 0 = x ∧ IsMIntegralCurve γ (gradientFun (windowSliceMetric R.flow x₀) (yS a))

/-! ## The children -/

/-- **Child (γ1a): Theorem 15.50 at the window, on the forward limit `R`** (Bamler III TeX line
5331, (i)–(v); line 7131). For every subsequence `κ₁` there are a further subsequence `ξ` and
`y∞ : Fin 2 → 𝒳 → ℝ` on the space-time of `R`, tied at every regular point of the slice
`-5/8` along `κ₁ ∘ ξ` (`CentredLimitPointTieAt`), with the window line data.

*Route.* The base rows `CentredPastRows.baseRow` (pole `(pᵢ, zᵢ)`, strong splitting `h.split`)
along `φ ∘ κ₁` converge to `R'` with `R'_{< 0} ≅ R_{< -1/2}` shifted by `-1/2` (K1,
`CentredBaseChangeFlowIsometryStatement`). On a window `(a, 0)`, `a < -1/4`, take glued maps with
the kernel tie (`LimitRowSpacetimeMaps'`, `LimitRowSpacetimeGlueKernel.lean`), the compactness
child for `ξ`, `y∞`, the proved Gram/Hessian/time children, the premise
`Thm1550KernelIdentityStatement` for (iv) and the premise `Thm1550CompletenessStatement` at
`Δ = 2` (`canonicalSplittingRegularity_two_proved`) for (v). Transport along K1: forward window
`(-3/4, -1/2)` is base `(-1/4, 0)`. The tie: the glued maps are tied to `C` (`point_tendsto`), and
the coordinates are locally equicontinuous, so every within-`C` sequence gives the same limit.
Size: 400–600; planned split: (a) the instance on the base limit `R'`, (b) transport along K1 and
the tie.

*Refute verdict.* True in the paper's setting (Theorem 15.50 applies to every subsequence).
Not vacuous (static flat rows: `y∞` the `ℝ²`-coordinates). Quantifier order: `ξ`, `y∞` after
`κ₁`. The tie is claimed only at regular points of the slice `-5/8` (dimension `4`), where the
glued maps are defined. -/
def CentredWindowLimitLinesStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Thm1550CompletenessStatement.{u} E 4 2 2 →
  Thm1550KernelIdentityStatement.{u} E 2 → Module.finrank ℝ E = 4 →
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
    ∀ κ₁ : ℕ → ℕ, StrictMono κ₁ → ∃ ξ : ℕ → ℕ, StrictMono ξ ∧
      ∃ yinf : Fin 2 → R.flow.SpaceTime → ℝ,
        (∀ x : SliceManifold R.flow (-5 / 8) 4,
          CentredLimitPointTieAt C (κ₁ ∘ ξ) (-5 / 8)
            (fun a => yinf a ((x : R.flow.regularPart) : R.flow.SpaceTime))
            ((x : R.flow.regularPart) : R.flow.SpaceTime)) ∧
        WindowLineData R.flow yinf

/-- **Child (γ1b): the window lines stay in the window component** (Bamler III line 7131: the
translations of `ℛ_{(-∞,-1/2)} ≅ ℛ' × ℝ²` commute with the time flow; Bamler II 9.24). With the
window line data of `y∞`, through every `x` of a window component `S` passes a continuous curve
`γ : ℝ → S`, `1`-Lipschitz for the Riemannian distance of `S`, with `y∞_a(γ σ) = y∞_a(x) + σ`.

*Route.* (i) Each slice line is the integral curve of `∇y∞_a` (locally `d_t = d_g`,
`exists_mem_nhds_edist_toSlice_eq`, and (γ2)), hence unique. (ii) `∇²y∞ = 0` gives
`Ric(∇y∞) = 0`, and with `∂_t y∞ = 0` the fields `∂_t` and `∇y∞_a` commute in every chart; by
uniqueness, for `x` on a chart `c'` over the window, the slice lines from the worldline points of
`x` form the worldline of `γ(σ)`, which therefore survives `(-3/4, -1/2)`; translating the whole
carrier of `c'` gives an open set of surviving points, a flow box over the window, so `γ(σ)` is a
window point. (iii) `σ ↦ γ σ` is a path of window points from `x`, so it stays in `S`; unit speed
gives the `d_S` bound. Size: 400–600; planned split (i)/(ii)/(iii).

*Refute verdict.* True; the lines are only claimed through points of `S`, which survive the
window, and survival of the translates is proved, not assumed. Not vacuous (flat `ℝ⁴`). Counter-
example attempt: `S = ℝ⁴ ∖ P`, `P` the non-surviving points — `P` is a union of lines by (ii),
so lines from `S` avoid it. -/
def WindowLineComponentStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    ∀ yinf : Fin 2 → R.flow.SpaceTime → ℝ, WindowLineData R.flow yinf →
    ∀ (x₀ : SliceManifold R.flow (-5 / 8) 4) (x : windowSliceComponent R.flow x₀) (a : Fin 2),
      ∃ γ : ℝ → windowSliceComponent R.flow x₀, γ 0 = x ∧ Continuous γ ∧
        (∀ σ, yinf a (((γ σ : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) :
            R.flow.SpaceTime) =
          yinf a (((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) :
            R.flow.SpaceTime) + σ) ∧
        ∀ σ σ', riemannianEDistOf (windowSliceMetric R.flow x₀) (γ σ) (γ σ') ≤
          ENNReal.ofReal |σ - σ'|

/-- **Child (γ2, generic): calibrated `1`-Lipschitz curves are gradient lines.** On a Riemannian
manifold let `f` be smooth with `|∇f| = 1`, and `γ : ℝ → M` continuous, `1`-Lipschitz for the
Riemannian distance, with `f(γ σ) = f(γ 0) + σ`. Then `γ` is an integral curve of `∇f`.

*Route.* In a chart `γ` is Lipschitz, so differentiable a.e. (Rademacher); at such `σ`,
`|γ'|_g ≤ 1` (the Riemannian distance is first-order the chart norm at the base point,
`riemannianEDistOf_bounds_of_inner_bounds`) and `⟨∇f, γ'⟩ = (f ∘ γ)' = 1 = |∇f|`, so `γ' = ∇f(γ)`
(equality in Cauchy–Schwarz). An absolutely continuous solution of `γ' = ∇f(γ)` a.e. is `C¹`
and solves it everywhere. Size: 300–400.

*Refute verdict.* True on every Riemannian manifold (no completeness). Not vacuous (`ℝ`,
`f = id`, `γ = id`). The Lipschitz hypothesis is necessary (a curve jumping between level sets
is excluded by continuity plus the bound). -/
def CalibratedLineIntegralCurveStatement : Prop :=
  ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (g : SmoothRiemannianMetric (𝓡 d) M) (f : M → ℝ),
    ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f → (∀ x, g.inner x (gradientFun g f x) (gradientFun g f x) = 1) →
    ∀ γ : ℝ → M, Continuous γ →
      (∀ σ σ', riemannianEDistOf g (γ σ) (γ σ') ≤ ENNReal.ofReal |σ - σ'|) →
      (∀ σ, f (γ σ) = f (γ 0) + σ) → IsMIntegralCurve γ (gradientFun g f)

/-! ## The assembly -/

/-- Within-`C` convergence passes to subsequences (file-local copy of
`LimitRowPointsConvergeWithin.comp`). -/
private theorem parallelLinesPointsConvergeComp [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    {σ : ℕ → ℕ} {s : ℝ} {x : ∀ n, (Z (φ (σ n))).M} {q : R.flow.SpaceTime}
    (hc : CentredLimitPointsConverge C σ (fun _ => s) x q) {κ : ℕ → ℕ} (hκ : StrictMono κ) :
    CentredLimitPointsConverge C (σ ∘ κ) (fun _ => s) (fun k => x (κ k)) q := by
  obtain ⟨xs, hxs, hc⟩ := hc
  exact ⟨fun k => xs (κ k), fun k => hxs (κ k),
    MetricFlow.SmoothConvergence.pointConvergesWithin_reindex_comp hκ hc⟩

/-- **(α2a′) over its children.** (γ1a) along `κ₁ ∘ ψ` gives `ξ` and the tied `y∞`; the reach
along `κ₁ ∘ ψ ∘ ξ` and the coordinate limit give `yS = y∞` on `S`; (γ1b) gives the calibrated
`1`-Lipschitz line in `S`, which (γ2) turns into an integral curve of `∇yS_a`. -/
theorem centredLimitWindowGradientLines'_of_children
    (hComp : Thm1550CompletenessStatement.{u} E 4 2 2)
    (hKer : Thm1550KernelIdentityStatement.{u} E 2)
    (hT : CentredWindowLimitLinesStatement.{u} E)
    (hW : WindowLineComponentStatement.{u})
    (hC : CalibratedLineIntegralCurveStatement.{u}) :
    CentredLimitWindowGradientLinesStatement'.{u} E := by
  intro _ _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim x₀ Lc κ₁ hκ₁ hreach ψ hψ yS hcl
    hgr _ a x
  obtain ⟨ξ, hξ, yinf, htie, hdata⟩ := hT hComp hKer hdim A X e y w T₀ L z p B δ D h Y hent φ R
    C hlim (κ₁ ∘ ψ) (hκ₁.comp hψ)
  have hid : ∀ (x' : windowSliceComponent R.flow x₀) (b : Fin 2), yS b x' =
      yinf b (((x' : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) :
        R.flow.SpaceTime) := by
    intro x' b
    have hr := parallelLinesPointsConvergeComp (hreach x') (hψ.comp hξ)
    have h1 := htie (x' : SliceManifold R.flow (-5 / 8) 4) _ hr b
    have h2 := (hcl.tendsto_at b x').comp hξ.tendsto_atTop
    exact tendsto_nhds_unique h2 h1
  obtain ⟨γ, hγ0, hγc, hγy, hγL⟩ :=
    hW R (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated yinf hdata x₀ x a
  refine ⟨γ, hγ0, hC 4 _ (windowSliceMetric R.flow x₀) (yS a) (hcl.1 a)
    (fun x' => by simpa using hgr a a x') γ hγc hγL fun σ => ?_⟩
  rw [hid, hid, hγy, hγ0]

/-- **The frozen child 7b-1(α), `CentredLimitFlatTranslationSliceStatement`, over the reach-tied
(α2a′).** As `centredLimitFlatTranslationSlice_of_children'`, with (α2a′) applied to the `Lc` of
(α1′) and its reach along `κ ∘ κ'`. -/
theorem centredLimitFlatTranslationSlice_of_children''
    (h1 : CentredLimitWindowCoordinateStatement'.{u} E)
    (h2a : CentredLimitWindowGradientLinesStatement'.{u} E)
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
    (windowCentrePoint c₀ q₀ hc₀d hc₀t) Lc (κ ∘ κ') (hκ.comp hκ') hreach ψ hψ yS hcl hgr hhe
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
