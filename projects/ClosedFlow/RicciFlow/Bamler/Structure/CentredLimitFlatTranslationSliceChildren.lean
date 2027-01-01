/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatTranslationChartChildren
import RicciFlow.Bamler.Structure.CentredLimitPastSplittingPrime
import RicciFlow.Bamler.MetricFlow.FlowBoxMap

/-! # Children of child 7b-1(α), the translations on the slice `-5/8`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7131
(`Thm_limit_from_strong_splitting`, `Prop_eps_reg_codim_2`, `Lem_conv_P_star`, the splitting
`eq_RR_RR_star_R_n_2`) and lines 7140–7144 (the flow-out of `Σ⁰∞`). Units as in
`CentredLimitFlatComponentChildren.lean`: shifted time is paper time divided by two, so the
paper's window `(-3/2, -1)` is `(-3/4, -1/2)`.

The frozen `CentredLimitFlatTranslationSliceStatement` (child 7b-1(α),
`CentredLimitFlatTranslationChartChildren.lean`) is closed by
`centredLimitFlatTranslationSlice_of_children` over the following.

## The open set `S`: canonical, proved here

`S = windowSliceComponent R.flow x₀` is the connected component, through the worldline point
`x₀ = c₀(q₀, -5/8)`, of the set `windowSlicePoints` of points of `SliceManifold R.flow (-5/8) 4`
lying at time `-5/8` on a regular chart whose times contain `(-3/4, -1/2)`. It is open
(`isOpen_windowSlicePoints`, the slice manifold is locally connected), contains `x₀`, and each of
its points lies on such a chart. So the point and survival clauses of (α) are proved
(`windowCentrePoint_mem`, `windowSliceComponent_subset`). In the paper's picture `S` is the
slice `ℛ'⁰_{-5/8} × ℝ²` of the component of `ℛ_{(-3/4,-1/2)}` through the worldline of `x∞`.

## Named children (open unless stated)

* (α1) `CentredLimitWindowCoordinateStatement`: `y∞` on `S`, a coordinate limit of the rows'
  normalized splitting maps along a subsequence of any given subsequence, with orthonormal
  parallel gradients. Binds Lane A's proved `CentredLimitPastSplittingStatement'` (route).
* (α2a) `CentredLimitWindowGradientLinesStatement`: the gradient lines of `y∞_a` are complete
  in `S` (Prop 16.1; line 7131).
* (α2b) `ParallelGradientTranslationStatement` (generic): complete parallel orthonormal
  gradients generate the `ℝ²`-translations `Φ` (over the proved `commutingFlowAction`).
* (αL) `OrthonormalGradientLipschitzStatement` (generic): `ȳ` is `1`-Lipschitz.
* (α3a) `CentredLimitWindowFiberOriginStatement`: every point of `{ȳ = 0} ⊆ S` is the
  time-`-5/8` point of a worldline through `Σ∞ = {yinf = 0}` (lines 7140–7143).
* (α3b) `CentredLimitWindowFiberCompactStatement`: `{ȳ = 0}` meets closed balls of `S` in
  compact sets (7a's fiber completeness, lines 7140–7143).

`ȳ = windowVec y∞` and the clauses `ȳ(Φ(x, -ȳx)) = 0`, `Φ(Φ(x, -ȳx), ȳx) = x` follow from the
action identities of (α2b). The flatness binder of (α) is passed only to (α3a), (α3b), which
read it at slices in `[-5/8, -1/2)`. No child takes `CentredPastRadiusFloorStatement`,
`CentredPastWindowCurvatureBoundStatement`, `CentredPastEnlarged*`,
`CentredPastCurvatureDecayStatement`, a Nash or radius transfer, `ℛ = ℛ*`, `Unif`, or an
all-`φ`/all-`Δ` hypothesis.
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

/-! ## The canonical open set `S` (proved) -/

section Window

variable {I : Set ℝ}

/-- The time `-5/8` is an open time of a chart whose times contain `(-3/4, -1/2)`. -/
theorem mem_openTimes_of_window {F : MetricFlow.{u} I} (c' : F.RegularChart)
    (h : Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c'.times) : (-5 / 8 : ℝ) ∈ c'.openTimes :=
  ⟨h ⟨by norm_num, by norm_num⟩, mem_nhdsWithin_of_mem_nhds
    (Filter.mem_of_superset (Ioo_mem_nhds (by norm_num) (by norm_num)) h)⟩

/-- **The window points of the slice `-5/8`**: the points of `SliceManifold F (-5/8) 4` lying at
time `-5/8` on a regular chart whose times contain `(-3/4, -1/2)`. -/
def windowSlicePoints (F : MetricFlow.{u} I) : Set (SliceManifold F (-5 / 8) 4) :=
  {x | ∃ (c' : F.RegularChart) (b : c'.Carrier) (h₁ : (-5 / 8 : ℝ) ∈ c'.times),
    Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c'.times ∧
    c'.toSpaceTime (b, ⟨-5 / 8, h₁⟩) = ((x : F.regularPart) : F.SpaceTime)}

/-- The window points are open in the slice manifold: each lies in the open range of its chart's
slice map, all of whose points are window points. -/
theorem isOpen_windowSlicePoints (F : MetricFlow.{u} I) : IsOpen (windowSlicePoints F) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨c', b, h₁, hJ, hb⟩
  have ht := mem_openTimes_of_window c' hJ
  have hn : c'.dim = 4 := SliceManifold.dim_eq_of_toSpaceTime_eq x c' h₁ hb
  refine ⟨range (c'.toSliceManifold ht hn), ?_, c'.isOpen_range_toSliceManifold ht hn, b, ?_⟩
  · rintro _ ⟨b', rfl⟩
    exact ⟨c', b', ht.1, hJ, rfl⟩
  · exact SliceManifold.ext (Subtype.ext hb)

/-- **The window component through `x₀`**, an open set of the slice manifold. -/
def windowSliceComponent (F : MetricFlow.{u} I) (x₀ : SliceManifold F (-5 / 8) 4) :
    Opens (SliceManifold F (-5 / 8) 4) :=
  haveI := ChartedSpace.locallyConnectedSpace (H := EuclideanSpace ℝ (Fin 4))
    (M := SliceManifold F (-5 / 8) 4)
  ⟨connectedComponentIn (windowSlicePoints F) x₀,
    (isOpen_windowSlicePoints F).connectedComponentIn⟩

/-- The restricted slice metric on the window component. -/
def windowSliceMetric (F : MetricFlow.{u} I) (x₀ : SliceManifold F (-5 / 8) 4) :
    SmoothRiemannianMetric (𝓡 4) (windowSliceComponent F x₀) :=
  (SliceManifold.metric F (-5 / 8) 4).restrictOpen (windowSliceComponent F x₀)

/-- Every point of the window component is a window point. -/
theorem windowSliceComponent_subset (F : MetricFlow.{u} I) (x₀ : SliceManifold F (-5 / 8) 4) :
    ((windowSliceComponent F x₀ : Opens _) : Set (SliceManifold F (-5 / 8) 4)) ⊆
      windowSlicePoints F :=
  connectedComponentIn_subset _ _

/-- The window `(-3/4, -1/2)` lies in `(-3/2, 0)`. -/
theorem window_subset_Ioo : Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ Ioo (-3 / 2 : ℝ) 0 :=
  Ioo_subset_Ioo (by norm_num) (by norm_num)

/-- **The worldline point `c₀(q₀, -5/8)`** of the Claim's chart, as a point of the slice
manifold. -/
def windowCentrePoint {F : MetricFlow.{u} I} (c₀ : F.RegularChart) (q₀ : c₀.Carrier)
    (hc₀d : c₀.dim = 4) (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times) : SliceManifold F (-5 / 8) 4 :=
  c₀.toSliceManifold (mem_openTimes_of_window c₀ (window_subset_Ioo.trans hc₀t)) hc₀d q₀

/-- The worldline point is a window point, so it lies in its window component. -/
theorem windowCentrePoint_mem {F : MetricFlow.{u} I} (c₀ : F.RegularChart) (q₀ : c₀.Carrier)
    (hc₀d : c₀.dim = 4) (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times) :
    windowCentrePoint c₀ q₀ hc₀d hc₀t ∈
      windowSliceComponent F (windowCentrePoint c₀ q₀ hc₀d hc₀t) :=
  mem_connectedComponentIn ⟨c₀, q₀, (window_subset_Ioo.trans hc₀t) ⟨by norm_num, by norm_num⟩,
    window_subset_Ioo.trans hc₀t, rfl⟩

end Window

/-- The `ℝ²`-vector of two real functions. -/
def windowVec {M : Type*} (yS : Fin 2 → M → ℝ) (x : M) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun a => yS a x


/-- `EuclideanSpace ℝ (Fin 4)` has nonzero dimension. -/
theorem neZero_finrank_euclidean_four : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) :=
  ⟨by simp⟩

attribute [local instance] neZero_finrank_euclidean_four

/-! ## The children -/

/-- **Child (α1): `y∞` on the window component** (Bamler III lines 7127–7131,
`Lem_conv_P_star`, `Thm_limit_from_strong_splitting`, `eq_y_infty_identities`). For every
window component `S = windowSliceComponent R.flow x₀` of the slice `-5/8` and every subsequence
`κ₁`, there are a slice convergence `Lc` of the forward rows at shifted time `-5/8` onto
`(S, g_{-5/8}|_S)`, a further subsequence `ψ`, and a coordinate limit `y∞ : S → ℝ²` of the rows'
normalized splitting maps along `κ₁ ∘ ψ`, with orthonormal parallel gradients.

*Route.* Every point of `S` lies on a chart over `(-3/4, -1/2)` (`windowSliceComponent_subset`),
so `RegularChart.flowBox` (as in `flowOutTranslationChart`) is a regular chart `c₁` with carrier
`S`, dimension `4`, times `(-3/4, -1/2)` and `c₁.metric (-5/8) = g|_S`
(`SliceManifold.flowBoxMetric_self`). Lane A's `CentredLimitPastSplittingStatement'`
(`CentredLimitPastSplittingPrime.lean`, PROVED over Lane B's kernel floor `hD`,
`centredLimitPastSplitting'_of_kernelFloor`) at `c₁`, `s = -5/8` gives `Lc` and the identities
for every coordinate limit along every subsequence. The coordinate limit along a subsequence of
`κ₁` is the compactness half of the proved `limitFromStrongSplitting` applied to
`h.baseSlice` of the reindexed `Lc` (`coordinateLimit_baseSlice_iff`). Size: 150–250.

*Truth check.* Not vacuous (flat `ℝ⁴` rows: `S = ℝ⁴`, `y∞` the last two coordinates). The
identities are claimed for one coordinate limit, which Statement' gives for all. Junk: the slice
`-5/8 < -1/2` is inside the splitting window; `S` is any window component (no row data enter its
definition). Quantifiers: `Lc`, `ψ`, `y∞` after `κ₁`, as in Statement'. -/
def CentredLimitWindowCoordinateStatement (E : Type uE) [NormedAddCommGroup E]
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
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ yS : Fin 2 → windowSliceComponent R.flow x₀ → ℝ,
        Lc.CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p) (κ₁ ∘ ψ) yS ∧
        (∀ a b x, (windowSliceMetric R.flow x₀).inner x
          (gradientFun (windowSliceMetric R.flow x₀) (yS a) x)
          (gradientFun (windowSliceMetric R.flow x₀) (yS b) x) = if a = b then 1 else 0) ∧
        ∀ a x, hessTensorAt (windowSliceMetric R.flow x₀) (yS a) x = 0

/-- **Child (α2a): the gradient lines of `y∞` are complete in the window component** (Bamler III
line 7131: "by `Thm_limit_from_strong_splitting` and `Prop_eps_reg_codim_2` the map `y∞` restricted
to `ℛ_{(-∞,-1)}` induces a splitting `ℛ_{(-∞,-1)} ≅ ℛ' × ℝ^{n-2}`", eq. `eq_RR_RR_star_R_n_2`).
For every coordinate limit `y∞` on a window component `S` with orthonormal parallel gradients,
each `∇y∞_a` has a global integral curve in `S` through every point.

*Route.* A maximal integral curve `γ` of `∇y∞_a` in `S` has unit speed. If its time is finite,
it leaves every compact set of `S`. Along the rows, the normalized splitting maps are strong
`(δᵢ)`-splittings at the static point; translating the chart images of `γ(t)` along `∇yᵢ_a`, the
rows stay strongly split and almost static, so Prop 16.1 (the binder
`EpsRegCodimTwoDomainStatement E`, proved `epsRegCodimTwoDomain`) bounds `r_Rm` below at the
translated points, uniformly in `t`. Then (`Lem_conv_P_star`, `SYNConvParabNbhd`) the limit
points are regular, survive the window, and extend `γ`; the extension stays in the component `S`.
Size: 300–400 (the uniform `r_Rm` floor along the translated row points is the core; a further
split is (i) the row-level `r_Rm` floor along translates, (ii) the limit extension).

*Truth check.* Not vacuous (flat `ℝ⁴`). In the paper's picture `S = ℛ'⁰_{-5/8} × ℝ²` and
`∇y∞_a` is a coordinate field of the `ℝ²` factor, so its lines are complete in `S`. For a general
window component, the splitting of `ℛ_{(-∞,-1/2)}` maps window components to themselves
(translations commute with the time flow, so preserve survival over the window, and `Φ(x, t v)`
joins `x` to `Φ(x, v)`). Quantifiers: for every `Lc`, `ψ` and coordinate limit, as
Theorem 15.50 applies to every subsequence. Junk: none (all data live on `S`). -/
def CentredLimitWindowGradientLinesStatement (E : Type uE) [NormedAddCommGroup E]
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
      (ψ : ℕ → ℕ), StrictMono ψ → ∀ yS : Fin 2 → windowSliceComponent R.flow x₀ → ℝ,
      Lc.CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p) ψ yS →
      (∀ a b x, (windowSliceMetric R.flow x₀).inner x
        (gradientFun (windowSliceMetric R.flow x₀) (yS a) x)
        (gradientFun (windowSliceMetric R.flow x₀) (yS b) x) = if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetric R.flow x₀) (yS a) x = 0) →
      ∀ a (x : windowSliceComponent R.flow x₀), ∃ γ : ℝ → windowSliceComponent R.flow x₀,
        γ 0 = x ∧ IsMIntegralCurve γ (gradientFun (windowSliceMetric R.flow x₀) (yS a))

/-- **Child (α2b): complete parallel orthonormal gradients generate the `ℝ²`-translations**
(generic Riemannian geometry; Bamler III line 7131, the splitting `ℛ' × ℝ^{n-2}`). On a
Hausdorff Riemannian manifold, let `y₀, y₁` be smooth with orthonormal parallel gradients whose
integral curves are complete. Then there is a continuous `ℝ²`-action `Φ` with
`ȳ(Φ(x, v)) = ȳ(x) + v`, each `Φ(·, v)` preserving the Riemannian distance, and
`d(x, Φ(x, v)) ≤ |v|`.

*Route.* Parallel gradients commute (`[∇y₀, ∇y₁] = ∇_{∇y₀}∇y₁ - ∇_{∇y₁}∇y₀ = 0`, torsion
free), so the proved `commutingFlowAction` (`FlowPreservesFieldProof.lean`, Lee Thm 9.42) with
`U = univ` gives a smooth action with `∂_v Φ(x, v) b = Σ b_a ∇y_a(Φ(x, v))`. Then
`d/dt y_a(Φ(x, t v)) = Σ v_b ⟨∇y_a, ∇y_b⟩ = v_a`; the path `t ↦ Φ(x, t v)`, `t ∈ [0, 1]`, has
speed `|v|` (`edistOf_iInf`); `Φ(·, v)` is the time-one flow of the parallel (hence Killing)
field `Σ v_a ∇y_a`, so it pulls `g` back to itself and, with inverse `Φ(·, -v)`, preserves
lengths of paths. Size: 300–400 (the Killing/isometry clause is the larger part; split it off if
needed).

*Truth check.* Standard; true on every manifold (no completeness of `g` needed, only of the two
fields). Not vacuous (`ℝ² × N`). -/
def ParallelGradientTranslationStatement : Prop :=
  ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 d) M) (yS : Fin 2 → M → ℝ),
    (∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (yS a)) →
    (∀ a b x, g.inner x (gradientFun g (yS a) x) (gradientFun g (yS b) x) =
      if a = b then 1 else 0) →
    (∀ a x, hessTensorAt g (yS a) x = 0) →
    (∀ a x, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ (gradientFun g (yS a))) →
    ∃ Φ : M × EuclideanSpace ℝ (Fin 2) → M, Continuous Φ ∧ (∀ x, Φ (x, 0) = x) ∧
      (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) ∧
      (∀ x v, windowVec yS (Φ (x, v)) = windowVec yS x + v) ∧
      (∀ x x' v, riemannianEDistOf g (Φ (x, v)) (Φ (x', v)) = riemannianEDistOf g x x') ∧
      ∀ x v, riemannianEDistOf g x (Φ (x, v)) ≤ ENNReal.ofReal ‖v‖

/-- **Child (αL): orthonormal gradients make `ȳ` `1`-Lipschitz** (generic). On a Riemannian
manifold, if `y₀, y₁` are smooth with orthonormal gradients, then
`|ȳ(x) - ȳ(x')| ≤ d_g(x, x')`.

*Route.* For a `C¹` path `γ`, `|(ȳ ∘ γ)'|² = Σ_a ⟨∇y_a, γ'⟩² ≤ |γ'|²` (Bessel), so
`|ȳ(x) - ȳ(x')| ≤ ∫ |γ'|`; take the infimum (`edistOf_iInf`). As in the proved
`Riemannian.lip_of_grad_norm_le` (`Gradient/LipschitzBound.lean`), whose completeness and
connectedness hypotheses are not needed for this direction. Size: 150–250.

*Truth check.* True on every manifold; not vacuous (`ℝ² × N`). If `x, x'` lie in different
components, `d = ⊤`. -/
def OrthonormalGradientLipschitzStatement : Prop :=
  ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 d) M) (yS : Fin 2 → M → ℝ),
    (∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (yS a)) →
    (∀ a b x, g.inner x (gradientFun g (yS a) x) (gradientFun g (yS b) x) =
      if a = b then 1 else 0) →
    ∀ x x', edist (windowVec yS x) (windowVec yS x') ≤ riemannianEDistOf g x x'

/-- **Child (α3a): the fiber `{ȳ = 0}` of the window component flows out of `Σ∞`** (Bamler III
lines 7140–7143: "the image `Σ⁰∞(t)` of `Σ⁰∞` under the flow of the time vector field
corresponds to `ℛ'⁰_t × {0}`"). With all binders of (α), the window component `S` through
`c₀(q₀, -5/8)`, a coordinate limit `y∞` on `S` along `κ ∘ κ' ∘ ψ` with orthonormal parallel
gradients and the translations `Φ` of (α2b): every `x ∈ S` with `ȳ(x) = 0` lies at time `-5/8`
on a chart over `[-5/8, -1/2]` whose point at `-1/2` is `c(q', -1/2)` with `yinf(q') = 0`.

*Route.* (i) Time constancy: on `ℛ_{(-∞,-1/2)}` the coordinate limits solve the heat equation
(`Lem_conv_P_star`) and are parallel, so `∂_t y∞ = Δ y∞ = 0` along worldlines; along the
worldlines of `Σ∞` (7a's survival `hsurv` on `(-3/4, -1/4)`), the value at `-5/8` equals the
value at `-1/2`. The values are identified through the point ties: 7a's tie `htie` at `-1/2`
(`CentredLimitSplitTie.pointTie`, `CentredLimitPointTie.toAt`) and the slice-`-5/8` tie of the
coordinate limit (`CentredLimitPointTieAt.eq_of_coordinateLimit`), all along subsequences of
`κ ∘ κ'`. So the flow-out `Σ⁰∞(-5/8)` lies in `{ȳ = 0} ∩ S` (it is connected to `x₀`, which is
on it). (ii) Conversely, `{ȳ = 0} ∩ S = ℛ'⁰_{-5/8} × {0}` is connected (`Φ`-projection of the
connected `S`) and `Σ⁰∞(-5/8)` is open in it (same dimension) and closed (complete, by 7a's
`hfib` and the isometric time flow: flatness on `[-5/8, -1/2)` with 7b-2
`regularChartRicciFlatConstant`, the slice `-1/2` reached only through 7a's survival charts).
Size: 300–400 (split (i)/(ii) if needed).

*Truth check.* Not vacuous (flat `ℝ⁴`: `ȳ = 0` is `ℝ² × {0}`, which flows out of the plane
`yinf = 0` of the chart). Quantifier order: `q'` and the chart depend on `x`. Junk: the chart's
times contain `[-5/8, -1/2]`, read only at the two ends; flatness is used only below `-1/2`.
Risk: the level set of `yinf` in 7a's chart `c` must contain `Σ⁰∞`; 7a's `hfib` (compact
intersections with all closed `c`-balls) rules out a level set that is a proper open part of
`Σ⁰∞`. -/
def CentredLimitWindowFiberOriginStatement (E : Type uE) [NormedAddCommGroup E]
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
        (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)))
      (ψ : ℕ → ℕ), StrictMono ψ →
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
      ∃ q' : c.Carrier, (∀ a, yinf a q' = 0) ∧ ∃ (c' : R.flow.RegularChart) (b : c'.Carrier)
        (h₁ : (-1 / 2 : ℝ) ∈ c'.times) (h₂ : (-5 / 8 : ℝ) ∈ c'.times),
        uIcc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times ∧
        c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩) ∧
        c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩) =
          (((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) : R.flow.SpaceTime)

/-- **Child (α3b): the fiber `{ȳ = 0}` meets closed balls of `S` in compact sets** (Bamler III
lines 7140–7143: `Σ⁰∞` is complete and `Σ⁰∞(t) ≅ ℛ'⁰_t × {0}` is isometric to it). With the
chart data of 7a (`c`, `yinf`, the complete level set `hfib`, survival `hsurv`), the flatness
binder, a window component `S` through `c₀(q₀, -5/8)`, a smooth `ȳ` on `S` with orthonormal
parallel gradients, translations `Φ` as in (α2b), the Lipschitz bound of (αL) and the
conclusion of (α3a): every set
`{ȳ = 0} ∩ closure (B(q', r))` of `S` is compact.

*Route.* The projection `P(x) = Φ(x, -ȳ x)` onto the fiber is `2`-Lipschitz (`Φ(·, v)` isometric,
`ȳ` `1`-Lipschitz, the (αL) clause assumed here), so a path of `S` between fiber points projects
to a fiber path of at most twice the length. By (α3a) fiber points flow back, along charts over
`[-5/8, -1/2]`, to points of the level set of `yinf` in `c`; the chart metrics are constant on
`(-3/4, -1/2)` (flatness and 7b-2 `regularChartRicciFlatConstant`) and agree at `-1/2` by
continuity in time, so this flow is a local isometry onto its image in `c` at `-1/2`. Hence fiber
points within `S`-distance `r` of a fiber point come from level-set points within `c`-distance `2r
+ C`, a compact set by `hfib`; the flow-out map is continuous, so its image is compact and
contains the closed set in question.
Size: 300–400.

*Truth check.* Not vacuous (flat `ℝ⁴`: closed discs). In the paper's picture the fiber is the
complete flat `ℛ'⁰_{-5/8} × {0}`, closed in `S`, so its intersections with closed balls are
compact (Hopf–Rinow); the clauses assumed are all true there. Junk: closures are taken in `S`;
the slice `-1/2` enters only through 7a's charts. Quantifiers: for every `q'`, `r`. -/
def CentredLimitWindowFiberCompactStatement (E : Type uE) [NormedAddCommGroup E]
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
        ∃ q' : c.Carrier, (∀ a, yinf a q' = 0) ∧ ∃ (c' : R.flow.RegularChart) (b : c'.Carrier)
          (h₁ : (-1 / 2 : ℝ) ∈ c'.times) (h₂ : (-5 / 8 : ℝ) ∈ c'.times),
          uIcc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times ∧
          c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩) ∧
          c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩) =
            (((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) : R.flow.SpaceTime)) →
    ∀ (q' : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) (r : ℝ),
      IsCompact ({x | windowVec yS x = 0} ∩ closure (riemannianBallOf
        (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) q' r))

/-! ## The assembly -/

/-- **`CentredLimitFlatTranslationSliceStatement` (child 7b-1(α)) over its children.** The open
set is the window component `S` through `c₀(q₀, -5/8)` (proved: open, contains the point, every
point on a chart over `(-3/4, -1/2)`). (α1) gives `y∞` on `S` once, along a subsequence of
`κ ∘ κ'`; (α2a) and (α2b) give the translations `Φ`; (αL) the Lipschitz bound; (α3a) and (α3b)
the compact fiber. `ȳ = windowVec y∞`; `ȳ(Φ(x, -ȳx)) = 0` and `Φ(Φ(x, -ȳx), ȳx) = x` are the
action identities. -/
theorem centredLimitFlatTranslationSlice_of_children
    (h1 : CentredLimitWindowCoordinateStatement.{u} E)
    (h2a : CentredLimitWindowGradientLinesStatement.{u} E)
    (h2b : ParallelGradientTranslationStatement.{u})
    (hL : OrthonormalGradientLipschitzStatement.{u})
    (h3a : CentredLimitWindowFiberOriginStatement.{u} E)
    (h3b : CentredLimitWindowFiberCompactStatement.{u} E) :
    CentredLimitFlatTranslationSliceStatement.{u} E := by
  intro _ hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv
  obtain ⟨Lc, ψ, hψ, yS, hcl, hgr, hhe⟩ := h1 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim
    (windowCentrePoint c₀ q₀ hc₀d hc₀t) (κ ∘ κ') (hκ.comp hκ')
  have hlines := h2a hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim
    (windowCentrePoint c₀ q₀ hc₀d hc₀t) Lc ((κ ∘ κ') ∘ ψ) ((hκ.comp hκ').comp hψ) yS hcl hgr hhe
  obtain ⟨Φ, hΦ, hΦ0, hadd, hshift, hiso, hmove⟩ :=
    h2b 4 _ (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) yS hcl.1 hgr hhe
      hlines
  have hlip := hL 4 _ (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) yS hcl.1 hgr
  have horig := h3a hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc ψ hψ yS hcl
    hgr hhe Φ hΦ hΦ0 hadd hshift
  have hcpt := h3b hdim R (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated hRm c₀ q₀ hc₀d hc₀t c q
    hq yinf hcd hint hfib yS hcl.1 hgr hhe Φ hΦ hΦ0 hadd hshift hiso hlip horig
  refine ⟨windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
    ⟨windowCentrePoint c₀ q₀ hc₀d hc₀t, windowCentrePoint_mem c₀ q₀ hc₀d hc₀t⟩,
    (window_subset_Ioo.trans hc₀t) ⟨by norm_num, by norm_num⟩, windowVec yS, Φ, rfl,
    fun x hx => windowSliceComponent_subset _ _ hx, hΦ, fun x => ?_, fun x => ?_, hmove, hlip,
    hcpt⟩
  · rw [hshift]
    exact add_neg_cancel _
  · rw [hadd, neg_add_cancel, hΦ0]

end RicciFlow.Bamler.Structure
