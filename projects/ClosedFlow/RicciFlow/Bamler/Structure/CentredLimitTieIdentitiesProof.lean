/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFiberSurvivalChildren

/-! # Child 7a-2, the identities of the tied limit, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7127–7131 (`Lem_conv_P_star`, `Thm_limit_from_strong_splitting`, `eq_y_infty_identities`).
Units and pointing as in `CentredLimitFiberSurvivalChildren.lean`: the centre `(pᵢ, zᵢ)` sits at
shifted time `-1/2`, and the paper's identities on `ℛ_{(-∞,-1)}` are the identities on chart
slices `s < -1/2`.

The frozen `CentredLimitTieIdentitiesStatement` (child 7a-2) is closed here by
`centredLimitTieIdentities_of_children` over two named children.

## Why the docstring route does not close 7a-2 directly

The tie `CentredLimitSplitTie C κ y∞` constrains `y∞` only on the chart slices `-1/2`: smoothness
in space on that slice and pointwise limits of the rows' coordinates at row time `zᵢ`. It says
nothing about `y∞` at chart times `s ≠ -1/2`, nor about derivatives in time. The frozen producer
`CentredLimitPastSplittingStatement` (and `centredLimitPastSplitting_of_kernelFloor`) returns,
for each chart slice `s < -1/2`, *some* smooth `y∞ˢ` with the identities, and discards the
coordinate-limit clause of `limitFromStrongSplitting`; so its `y∞ˢ` is tied neither to the rows
nor to the given `y∞`. The continuity step of the paper (`Lem_conv_P_star`: local smooth
convergence on space-time `ℛ`, so `y∞` is smooth across `-1/2`) is therefore new row-level input,
not a consequence of the frozen binders and producers. It is isolated as child (i) below.

## Children

* `CentredLimitTieSpaceTimeStatement` (lines 7127–7131): every tied `y∞`, on every admissible
  chart, extends from the slice `-1/2` to a jointly smooth function on a time window around
  `-1/2` whose earlier slices have orthonormal gradients and vanishing Hessians.
* `ChartSliceIdentitiesLimitStatement` (generic, line 7138 "the derivatives of `y` are
  continuous"): along a smooth Ricci flow on a manifold, the identities for the slices of a
  jointly smooth function at times `s < s₀` pass to `s₀`.

No child takes `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, a Nash
transfer, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity,
`prop161_frontier`, `cor162_canonical_frontier`, `CentredPastRadiusFloorStatement`,
`CentredPastWindowCurvatureBoundStatement`, `CentredPastEnlarged*` or
`CentredPastCurvatureDecayStatement`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

/-- **Child 7a-2(i): the space-time extension of the tied limit** (Bamler III lines 7127–7131,
`Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`, `Thm_limit_from_strong_splitting`).
With all binders of 7a-2: for every tied `y∞` along `κ ∘ κ'` and every regular chart `c` of
dimension `4` with `-1/2` an interior chart time, there are `ε > 0` with
`[-1/2 - ε, -1/2 + ε] ⊆ c.times` and `Ψ : Fin 2 → c.Carrier → ℝ → ℝ`, jointly smooth on
`c.Carrier × (-1/2 - ε, -1/2 + ε)`, equal to `y∞ ∘ c(·, -1/2)` at time `-1/2`, whose slices at
every `s ∈ (-1/2 - ε, -1/2)` have orthonormal gradients and vanishing Hessians for `g'_s`.

*Why true (route).* `Lem_splitting_map_HE_control_beyond` bounds the normalized splitting maps
`Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))` locally uniformly on `P*`-neighbourhoods; interior parabolic estimates
(`CentredPastRows.heat`, `smooth`, the curvature floor of the engine's slice convergences) and
the space-time convergence of the rows on the chart image (Bamler II Theorem 9.31) give, along
a further subsequence, a `C^∞_loc` limit `Ψ` on `c.Carrier × (-1/2 - ε, -1/2 + ε)`. At time
`-1/2` every chart point is a within-`C` limit of row points at row time `zᵢ` (full support of
the `𝔽`-limit), so the tie forces `Ψ(·, -1/2) = y∞ ∘ c(·, -1/2)` by uniqueness of pointwise
limits. At `s < -1/2`, `Ψ(·, s)` is a `SliceConvergence.CoordinateLimit` of the split rows
(`CentredPastRows.splitRow`, pole `(pᵢ, zᵢ)`, time `s + 1/2 < 0`; the slice convergence is
`CentredPastRows.baseSlice` of the engine's, with the kernel floor of
`CentredBaseKernelFloorStatement`), so the proved `strongSplittingSliceGram` and the Hessian
child of `limitFromStrongSplitting` give the identities. Size: beyond 400. Next split, at the
same binders: (a) the space-time `C^∞_loc` limit `Ψ` and its agreement with `y∞` at `-1/2`;
(b) the identification of `Ψ(·, s)`, `s < -1/2`, as a coordinate limit of the split rows (this
step uses the kernel floor, `CentredBaseKernelFloorStatement`, as a named input).

*Refute verdict (adversarial).* Not vacuous: on static flat `ℝ⁴` rows with linear `y`, `Ψ` is
the time-constant linear limit. Junk values: `Ψ` is read only at chart points, at times inside
`c.times`; the window is two-sided because `-1/2` is an interior chart time, and the identities
are claimed only strictly before `-1/2` (row times before `zᵢ`, inside the splitting window).
Quantifier order: universal in `κ'` and the tied `y∞`, as in 7a-2; true because the tie pins
`y∞` at every chart point of the slice `-1/2`. Risk: the agreement at `-1/2` uses that every
chart point of the slice is a within-`C` limit of row points at the fixed time `-1/2`; 7a-2's
own route relies on the same fact. -/
def CentredLimitTieSpaceTimeStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ yfun : Fin 2 → R.flow.SpaceTime → ℝ,
    CentredLimitSplitTie C (κ ∘ κ') yfun →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = 4 →
      ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
      ∃ Ψ : Fin 2 → c.Carrier → ℝ → ℝ, ∃ ε : ℝ, 0 < ε ∧
        Icc (-1 / 2 - ε) (-1 / 2 + ε) ⊆ c.times ∧
        (∀ a, ContMDiffOn ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (Ψ a))
          (univ ×ˢ Ioo (-1 / 2 - ε) (-1 / 2 + ε))) ∧
        (∀ a q', Ψ a q' (-1 / 2) = yfun a (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))) ∧
        ∀ s ∈ Ioo (-1 / 2 - ε) (-1 / 2),
          (∀ a b q', (c.metric s).inner q'
            (gradientFun (c.metric s) (fun q'' => Ψ a q'' s) q')
            (gradientFun (c.metric s) (fun q'' => Ψ b q'' s) q') = if a = b then 1 else 0) ∧
          ∀ a q', hessTensorAt (c.metric s) (fun q'' => Ψ a q'' s) q' = 0

/-- **Child 7a-2(ii): the slice identities are closed in time** (generic; Bamler III line 7138,
"the derivatives of `y` are continuous on `ℛ`"). Let `(g_t)_{t ∈ J}` be a smooth Ricci flow on
a `d`-manifold `N` and `Ψ : Fin k → N → ℝ → ℝ` jointly smooth on `N × (s₀ - ε, s₀ + ε)`, with
`[s₀ - ε, s₀ + ε] ⊆ J`. If for every `s ∈ (s₀ - ε, s₀)` the slices `Ψ(·, s)` have orthonormal
gradients and vanishing Hessians for `g_s`, then so do the slices at `s₀`.

*Why true (route).* Fix `q ∈ N`. `IsRicciFlowOn.locallySmooth` makes the chart components of
`g` (and of `g⁻¹`, and the Christoffel symbols) jointly continuous near `(q, s₀)`; joint smoothness
of `Ψ` makes `∂Ψ` and `∂²Ψ` jointly continuous. In the chart at `q`,
`⟨∇Ψ_a, ∇Ψ_b⟩_{g_s}(q) = g_s^{ij} ∂_iΨ_a ∂_jΨ_b` and
`∇²Ψ_a(v, w) = v^i w^j (∂²_{ij}Ψ_a - Γ(g_s)^l_{ij} ∂_lΨ_a)` are continuous in `s` at `s₀`
(the chart formulas of `LimitFromStrongSplittingChartFormula.lean`); they are constant on
`(s₀ - ε, s₀)`, so their left limits give the identities at `s₀`. Size: 250–400, mostly the
continuity of `gradientFun` and `hessTensorAt` under a jointly smooth change of metric and
function. Next split: (a) the gradient pairing; (b) the Hessian.

*Refute verdict (adversarial).* Not vacuous (flat `ℝᵈ`, static metric, linear `Ψ`). Junk
values: `gradientFun` and `hessTensorAt` are read only for slices of a function smooth in space
(slices of a jointly smooth function on an open set), at metrics of the flow at times inside
`J`; `s₀` is approached from the left inside the open window, where the joint smoothness holds.
No two-sided time derivative is used: only continuity in `s`. -/
def ChartSliceIdentitiesLimitStatement : Prop :=
  ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (N : Type u)
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : ℝ → SmoothRiemannianMetric (𝓡 d) N) (J : Set ℝ),
    RicciFlow.Geometry.IsRicciFlowOn g J →
    ∀ (k : ℕ) (Ψ : Fin k → N → ℝ → ℝ) (s₀ ε : ℝ), 0 < ε → Icc (s₀ - ε) (s₀ + ε) ⊆ J →
    (∀ a, ContMDiffOn ((𝓡 d).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (Ψ a))
      (univ ×ˢ Ioo (s₀ - ε) (s₀ + ε))) →
    (∀ s ∈ Ioo (s₀ - ε) s₀,
      (∀ a b q, (g s).inner q (gradientFun (g s) (fun q' => Ψ a q' s) q)
        (gradientFun (g s) (fun q' => Ψ b q' s) q) = if a = b then 1 else 0) ∧
      ∀ a q, hessTensorAt (g s) (fun q' => Ψ a q' s) q = 0) →
    (∀ a b q, (g s₀).inner q (gradientFun (g s₀) (fun q' => Ψ a q' s₀) q)
      (gradientFun (g s₀) (fun q' => Ψ b q' s₀) q) = if a = b then 1 else 0) ∧
    ∀ a q, hessTensorAt (g s₀) (fun q' => Ψ a q' s₀) q = 0

/-! ## The assembly -/

/-- **Child 7a-2 over its two children.** The space-time extension `Ψ` of the tied `y∞`
(child (i)) has the identities at every slice before `-1/2`; closedness in time (child (ii),
applied to the chart's Ricci flow at `s₀ = -1/2`) carries them to the slice `-1/2`, where `Ψ`
agrees with `y∞ ∘ c(·, -1/2)`. -/
theorem centredLimitTieIdentities_of_children
    (hS : CentredLimitTieSpaceTimeStatement.{u} E)
    (hT : ChartSliceIdentitiesLimitStatement.{u}) :
    CentredLimitTieIdentitiesStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀ hc₀t hconv
    κ' hκ' yfun htie c hc hci hcd _
  obtain ⟨Ψ, ε, hε, hsub, hsm, heq, hid⟩ := hS hdim A X e y w T₀ L z p B δ D h Y hent φ R C
    hlim κ hκ c₀ q₀ hq₀ hc₀ hc₀t hconv κ' hκ' yfun htie c hc hci hcd
  have hfun : ∀ a, (fun q'' => yfun a (c.toSpaceTime (q'', ⟨-1 / 2, hc⟩))) =
      fun q'' => Ψ a q'' (-1 / 2) := fun a => funext fun q'' => (heq a q'').symm
  obtain ⟨hG, hH⟩ := hT c.dim c.Carrier c.metric c.times c.isRicciFlowOn 2 Ψ (-1 / 2) ε hε
    hsub hsm hid
  refine ⟨fun a b q' => ?_, fun a q' => ?_⟩
  · rw [hfun a, hfun b]
    exact hG a b q'
  · rw [hfun a]
    exact hH a q'

end RicciFlow.Bamler.Structure
