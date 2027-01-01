/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitParallelLinesChildren

/-! # Children of (γ1b), the window lines stay in the window component

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7131
(the translations of `ℛ_{(-∞,-1/2)} ≅ ℛ' × ℝ²` commute with the time flow); Bamler II 9.24. The
frozen (γ1b) `WindowLineComponentStatement` (`CentredLimitParallelLinesChildren.lean`) is closed
by `windowLineComponent_of_children` over:

* (γ1b-1) `WindowSliceManifoldLineStatement`: the slice line of `WindowLineData` at `-5/8`, read
  in the slice manifold (continuous, `1`-Lipschitz for the slice-manifold distance).
* (γ1b-2) `WindowLineSurvivalStatement`: a calibrated `1`-Lipschitz curve from a window point
  consists of window points.
* (γ1b-3) `OpenSubsetLipschitzLiftStatement` (generic): a continuous curve in an open set `U`,
  `1`-Lipschitz for the ambient distance, is `1`-Lipschitz for the distance of `g|_U`.

The glue: the range of the curve is preconnected, consists of window points and contains `x`, so
it lies in the component `connectedComponentIn (windowSlicePoints) x = windowSliceComponent x₀`.

## Refutation pass

The quantifier of (γ1b-2) is over **every** calibrated `1`-Lipschitz curve, not only the data
line; this is true since such a curve is the gradient line (`CalibratedLineIntegralCurveStatement`
and the uniqueness of integral curves), and it keeps (γ1b-1) and (γ1b-2) independent. Risk
(regularity, not truth): `WindowLineData` does not state that `y∞` is smooth on chart slices; the
orthonormal gradients force differentiability (the junk gradient is `0`), and smoothness follows
from the eikonal equation and the vanishing Hessian (`C^{1,1}` regularity of `C¹` eikonal
solutions, then the gradient is parallel). The routes below use it; it is recorded on (γ1b-2).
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

/-! ## The children -/

/-- **Child (γ1b-1): the slice line in the slice manifold.** With the window line data of `y∞`,
through every point `x` of the slice manifold at `-5/8` passes a continuous calibrated curve of
the slice manifold, `1`-Lipschitz for its Riemannian distance.

*Route.* The third clause of `WindowLineData` at `t = -5/8` gives `γ : ℝ → F.Slice t` through
regular points, `1`-Lipschitz for `d_t`. The local dimension is locally constant on the regular
part, so `γ` stays in the `4`-dimensional regular points; the slice-manifold topology agrees with
the slice topology near regular points and `d_g = d_t` locally
(`exists_mem_nhds_edist_toSlice_eq`), so the lift is continuous and, subdividing `[σ, σ']` by a
Lebesgue number, `1`-Lipschitz for `d_g`. Size: 200–300.

*Refute verdict.* True. `d_g ≥ d_t` globally (paths through singular points), so the bound is
not immediate, but it is a length bound along a curve of regular points, where the two distances
agree locally. Not vacuous (flat `ℝ⁴`, coordinate lines). -/
def WindowSliceManifoldLineStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (yinf : Fin 2 → R.flow.SpaceTime → ℝ),
    WindowLineData R.flow yinf → ∀ (x : SliceManifold R.flow (-5 / 8) 4) (a : Fin 2),
      ∃ Γ : ℝ → SliceManifold R.flow (-5 / 8) 4, Γ 0 = x ∧ Continuous Γ ∧
        (∀ σ, yinf a ((Γ σ : R.flow.regularPart) : R.flow.SpaceTime) =
          yinf a ((x : R.flow.regularPart) : R.flow.SpaceTime) + σ) ∧
        ∀ σ σ', riemannianEDistOf (SliceManifold.metric R.flow (-5 / 8) 4) (Γ σ) (Γ σ') ≤
          ENNReal.ofReal |σ - σ'|

/-- **Child (γ1b-2): calibrated lines from window points survive the window.** With the window
line data of `y∞`, every continuous calibrated curve of the slice manifold at `-5/8` from a window
point, `1`-Lipschitz for the slice-manifold distance, consists of window points.

*Route.* (i) By `CalibratedLineIntegralCurveStatement` (after the regularity of the module
docstring) the curve is the integral curve of `∇y∞_a` through `x`. (ii) Let `c'` be a chart of
`x` with times `⊇ (-3/4, -1/2)`. `∇²y∞ = 0` and `∂_t y∞ = 0` give `[∂_t, ∇y∞_a] = 0` in every
chart (`∂_t g = -2 Ric`, `Ric(∇y∞) = 0`), so by uniqueness the slice lines at times `s` in the
window through the worldline points of `c'` assemble into a map `(b, s) ↦ line_s(c'(b, s), σ)`
on `c'.Carrier × (-3/4, -1/2)`, smooth and time-preserving: a regular chart (Bamler II 9.24)
containing the curve point at time `-5/8`, whose times contain the window. Size: 350–450; if over,
split (i) from (ii).

*Refute verdict.* True; the curve is arbitrary, but (i) pins it to the gradient line. Survival is
proved by the flow box, not assumed. Counterexample attempt: `ℛ_{-5/8} = ℝ⁴ ∖ P`, `P` the points
not surviving the window: by (ii) `P` is a union of `∇y∞`-lines, so lines from window points
avoid it. Not vacuous (static flat flow). -/
def WindowLineSurvivalStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (yinf : Fin 2 → R.flow.SpaceTime → ℝ),
    WindowLineData R.flow yinf → ∀ (a : Fin 2) (Γ : ℝ → SliceManifold R.flow (-5 / 8) 4),
      Continuous Γ →
      (∀ σ, yinf a ((Γ σ : R.flow.regularPart) : R.flow.SpaceTime) =
        yinf a ((Γ 0 : R.flow.regularPart) : R.flow.SpaceTime) + σ) →
      (∀ σ σ', riemannianEDistOf (SliceManifold.metric R.flow (-5 / 8) 4) (Γ σ) (Γ σ') ≤
        ENNReal.ofReal |σ - σ'|) →
      Γ 0 ∈ windowSlicePoints R.flow → ∀ σ, Γ σ ∈ windowSlicePoints R.flow

/-- **Child (γ1b-3, generic): `1`-Lipschitz curves in an open set are `1`-Lipschitz for the
restricted metric.** For `U` open in a Riemannian manifold and `γ : ℝ → U` continuous with
`d_g(γ σ, γ σ') ≤ |σ - σ'|`, also `d_{g|_U}(γ σ, γ σ') ≤ |σ - σ'|`.

*Route.* `exists_mem_nhds_riemannianEDistOf_restrictOpen_eq` gives, around each point of `U`, a
neighbourhood on which `d_{g|_U} = d_g`; by compactness of `γ([σ, σ'])` and a Lebesgue number,
subdivide `[σ, σ']` so consecutive points lie in one such neighbourhood; sum with the triangle
inequality. Size: 120–200.

*Refute verdict.* True (`d_{g|_U} ≥ d_g`, but along a curve inside `U` the lengths agree). Not
vacuous (`U = ℝ² ∖ {0}`, a segment avoiding `0`). Continuity is needed for the subdivision. -/
def OpenSubsetLipschitzLiftStatement : Prop :=
  ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (g : SmoothRiemannianMetric (𝓡 d) M) (U : Opens M)
    (γ : ℝ → U), Continuous γ →
    (∀ σ σ', riemannianEDistOf g (γ σ : M) (γ σ' : M) ≤ ENNReal.ofReal |σ - σ'|) →
    ∀ σ σ', riemannianEDistOf (g.restrictOpen U) (γ σ) (γ σ') ≤ ENNReal.ofReal |σ - σ'|

/-! ## The assembly -/

/-- **(γ1b) over (γ1b-1), (γ1b-2), (γ1b-3).** -/
theorem windowLineComponent_of_children
    (h1 : WindowSliceManifoldLineStatement.{u})
    (h2 : WindowLineSurvivalStatement.{u})
    (h3 : OpenSubsetLipschitzLiftStatement.{u}) :
    WindowLineComponentStatement.{u} := by
  intro R H _ yinf hdata x₀ x a
  obtain ⟨Γ, hΓ0, hΓc, hcal, hlip⟩ := h1 R yinf hdata x a
  have hx : (x : SliceManifold R.flow (-5 / 8) 4) ∈ windowSlicePoints R.flow :=
    windowSliceComponent_subset R.flow x₀ x.2
  have hwin : ∀ σ, Γ σ ∈ windowSlicePoints R.flow :=
    h2 R yinf hdata a Γ hΓc (by simpa [hΓ0] using hcal) hlip (hΓ0 ▸ hx)
  have hsub : range Γ ⊆ connectedComponentIn (windowSlicePoints R.flow) x₀ := by
    have h := (isPreconnected_range hΓc).subset_connectedComponentIn
      (x := (x : SliceManifold R.flow (-5 / 8) 4)) ⟨0, hΓ0⟩ (range_subset_iff.2 hwin)
    rwa [← connectedComponentIn_eq x.2] at h
  let γ : ℝ → windowSliceComponent R.flow x₀ := fun σ => ⟨Γ σ, hsub ⟨σ, rfl⟩⟩
  have hγc : Continuous γ := hΓc.subtype_mk _
  refine ⟨γ, Subtype.ext hΓ0, hγc, hcal, ?_⟩
  exact h3 4 (SliceManifold R.flow (-5 / 8) 4) (SliceManifold.metric R.flow (-5 / 8) 4)
    (windowSliceComponent R.flow x₀) γ hγc hlip

end RicciFlow.Bamler.Structure
