/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SpacetimeChartBackwardLocalDistortionProof
import RicciFlow.Bamler.Structure.SliceEDistApproxMidpointProof
import RicciFlow.Bamler.Structure.RegularParabolicBallSliceDepthProof
import RicciFlow.Bamler.Structure.RegularStarBoxSliceLiftStepPrimeSplit
import RicciFlow.Bamler.Structure.SpacetimeSliceFlowLiftLocalSplit
import RicciFlow.Bamler.Structure.RiemannianVolumeDimZeroProof
import DifferentialGeometry.Geometry.Metric.Scaling

/-! # (Hi-2a) over the pointwise worldline distortion in one target chart

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a), l.4802–4804
("bounded distortion of distances"). The node (Hi-2a)
`SpacetimeWorldlinePullbackDistortionStatement` (`SpacetimeChartBackwardLocalDistortionProof.lean`)
is reduced to one child:

* (Hi-2a-1) `SpacetimeWorldlineChartDistortionStatement` (open child): near `c₀` there are an
  open `V ⊆ W`, an atlas chart `ψ` with `t' ∈ ψ.times` and a `C¹` map `θ : V → M'_ψ` with
  `φ(c, t)(t') = ψ(θ c, t')` and the pointwise bound `θ^* g'_{ψ,t'} ≤ exp(2 n K |t' - t|) g'_{φ,t}`
  on `V`.

The glue `spacetimeWorldlinePullbackDistortion_of_chartDistortion` takes for `h` the *scaled*
metric `exp(2 n K |t' - t|) g'_{φ,t}` restricted to `V` (DG's `scaleMetric`), so the pointwise
bound of (Hi-2a) is an equality, and the distance bound is `d_{t'}(lifts) ≤ d_{g'_{ψ,t'}}(θ a, θ b)`
(`RicciFlowSpacetime.sliceEDist_le`) followed by the chain-rule comparison
`riemannianEDistOf_le_restrictOpen_of_metricLe` (J-proved, `RiemannianVolumeDimZeroProof`).

Main results:
* `spacetimeWorldlinePullbackDistortion_of_chartDistortion` : (Hi-2a) ⇐ (Hi-2a-1);
* `spacetimeSliceBackwardLocalLipschitz_of_chartDistortion` : (H-i) ⇐ (Hi-2a-1);
* `regularParabolicBallSliceDepth_of_pullbackDistortion` : (ii-b) ⇐ (Hi-2a), with (d1-mid)
  `sliceEDistApproxMidpoint` (J397), (H-ii), (H-iii), (Hi-1), (Hi-3) proved;
* `nashRowLimitCurvatureRadiusFloor'_of_rebase_exit_pullbackDistortion` :
  B1-iii ⇐ (S-1) + (S-2) + (Hi-2a);
* `nashRowLimitCurvatureRadiusFloor'_of_rebase_exit_chartDistortion` :
  B1-iii ⇐ (S-1) + (S-2) + (Hi-2a-1).

Not used: `NashRowStarCoverStatement'`, B / B1 / B1-ii, `Lem_tdrrm` (g), constants of
`Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry RicciFlow.Geometry
open scoped Topology Manifold ContDiff NNReal ENNReal

universe u uE

namespace RicciFlow.Bamler.Structure

/-- **(Hi-2a-1) The worldline distortion read in one target chart.** Same data as (Hi-2a): `𝓢` a
Ricci flow spacetime, `P ⊆ 𝓜` with `sup_P |Rm| ≤ K`, `φ` an atlas chart, `t ∈ I'_φ`, `t' ∈ ℝ`,
and `W` a neighbourhood of `c₀ ∈ M'_φ` such that for every `c ∈ W` the point `φ(c, t)` survives
until `t'` and its worldline over the times between `t` and `t'` lies in `P`. Then there are an
open `V ⊆ W` containing `c₀`, an atlas chart `ψ` with `t' ∈ ψ.times` and a map
`θ : M'_φ → M'_ψ`, `C¹` on `V`, with `φ(c, t)(t') = ψ(θ c, t')` for `c ∈ V` and
`g'_{ψ,t'}(dθ v, dθ v) ≤ exp(2 n K |t' - t|) g'_{φ,t}(v, v)` on `V` (`n = dim φ`).

*Why true.* Cover the compact segment `r ↦ φ(c₀, t)(r)`, `r ∈ uIcc t t'`, by atlas charts and
take a Lebesgue number: a subdivision `t = r_0, r_1, …, r_N = t'` (monotone from `t` to `t'`)
with charts `ψ_i` (`ψ_0 = φ`) such that `uIcc r_{i-1} r_i ⊆ ψ_i.times` and
`φ(c₀, t)(r_{i-1}) ∈ range ψ_i`. By induction on `i`, with the invariant "an open `V_i ∋ c₀`,
`V_i ⊆ W`, a map `θ_i` (a local diffeomorphism on `V_i`, from `exists_flowBoxRep_chart`) with
`φ(c, t)(r) = ψ_i(θ_i c, r)` for `r ∈ ψ_i.times`, and
`θ_i^* g'_{ψ_i, r_i} ≤ exp(2 n K |r_i - t|) g'_{φ,t}`": at `r_{i-1}` the maps `θ_{i-1}` and
`θ_i` differ by a compatibility map, which is an isometry of `g'_{ψ_{i-1}, r_{i-1}}` and
`g'_{ψ_i, r_{i-1}}` (`SpacetimeChart.Compatible`), so
`θ_i^* g'_{ψ_i, r_{i-1}} = θ_{i-1}^* g'_{ψ_{i-1}, r_{i-1}}` near `c₀`; the points
`ψ_i(θ_i c, r) = φ(c, t)(r)`, `r ∈ uIcc r_{i-1} r_i`, lie in `P`, so `|Rm_{g'_{ψ_i, r}}|(θ_i c) ≤ K`
(`RmBoundedOn`), and `IsRicciFlowOn.inner_le_exp_of_curvDerivNorm_le` (proved) gives
`g'_{ψ_i, r_i} ≤ exp(2 n K |r_i - r_{i-1}|) g'_{ψ_i, r_{i-1}}` at `θ_i c`, read through `dθ_i`
(`dim ψ_i = dim φ`, `dim_eq_of_survivalPoint_mem_range`). The exponents add since the `r_i` are
monotone: `|r_i - t| = |r_{i-1} - t| + |r_i - r_{i-1}|`. At `i = N` take `ψ = ψ_N`, `θ = θ_N`.

*Size.* 150–220 lines. Natural further split: (a) the one-step propagation of the invariant from
`r_{i-1}` to `r_i` inside one chart (compatibility at one time + the proved one-chart Grönwall
bound, 80–120) and (b) the Lebesgue-number subdivision of the worldline segment and the induction
(60–100). -/
def SpacetimeWorldlineChartDistortionStatement : Prop :=
  ∀ {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜) (P : Set 𝓜)
    (K : ℝ), 𝓢.RmBoundedOn P K → ∀ φ ∈ 𝓢.atlas, ∀ (t : ℝ) (ht : t ∈ φ.times) (t' : ℝ)
    (c₀ : φ.Carrier) (W : Set φ.Carrier), W ∈ 𝓝 c₀ →
    (∀ c ∈ W, t' ∈ 𝓢.survivalTimes (φ (c, ⟨t, ht⟩)) ∧
      ∀ r ∈ uIcc t t', 𝓢.survivalPoint (φ (c, ⟨t, ht⟩)) r ∈ P) →
    ∃ V : TopologicalSpace.Opens φ.Carrier, c₀ ∈ V ∧ (V : Set φ.Carrier) ⊆ W ∧
      ∃ ψ ∈ 𝓢.atlas, ∃ ht' : t' ∈ ψ.times, ∃ θ : φ.Carrier → ψ.Carrier,
        ContMDiffOn (𝓡 φ.dim) (𝓡 ψ.dim) 1 θ V ∧
        (∀ c ∈ (V : Set φ.Carrier),
          𝓢.survivalPoint (φ (c, ⟨t, ht⟩)) t' = ψ (θ c, ⟨t', ht'⟩)) ∧
        ∀ c ∈ (V : Set φ.Carrier), ∀ v : TangentSpace (𝓡 φ.dim) c,
          (ψ.metric t').inner (θ c) (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) θ c v)
              (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) θ c v) ≤
            Real.exp (2 * (φ.dim : ℝ) * K * |t' - t|) * (φ.metric t).inner c v v

/-- **(Hi-2a) ⇐ (Hi-2a-1).** With `e = exp(2 n K |t' - t|)`, take `h = (e g'_{φ,t})|_V`; the
pointwise bound is an equality. For `a, b ∈ V`, `d_{t'}(ψ(θ a, t'), ψ(θ b, t')) ≤
d_{g'_{ψ,t'}}(θ a, θ b)` (`sliceEDist_le`) and `d_{g'_{ψ,t'}}(θ a, θ b) ≤ d_h(a, b)` since
`θ^* g'_{ψ,t'} ≤ e g'_{φ,t}` on `V` (`riemannianEDistOf_le_restrictOpen_of_metricLe`). -/
theorem spacetimeWorldlinePullbackDistortion_of_chartDistortion
    (hC : SpacetimeWorldlineChartDistortionStatement.{u}) :
    SpacetimeWorldlinePullbackDistortionStatement.{u} := by
  intro I 𝓜 _ 𝓢 P K hRm φ hφ t ht t' c₀ W hW hwl
  obtain ⟨V, hc₀V, hVW, ψ, hψ, ht', θ, hθ, hrep, hpt⟩ :=
    hC 𝓢 P K hRm φ hφ t ht t' c₀ W hW hwl
  set e : ℝ := Real.exp (2 * (φ.dim : ℝ) * K * |t' - t|) with he
  have he0 : 0 < e := Real.exp_pos _
  let g₁ : SmoothRiemannianMetric (𝓡 φ.dim) φ.Carrier := scaleMetric e he0 (φ.metric t)
  refine ⟨V, hc₀V, hVW, g₁.restrictOpen V, fun c v => le_of_eq rfl, univ, univ_mem,
    fun a b _ _ => ?_⟩
  rw [hrep a a.2, hrep b b.2]
  refine (𝓢.sliceEDist_le hψ (θ a) (θ b) ⟨t', ht'⟩ rfl).trans ?_
  exact riemannianEDistOf_le_restrictOpen_of_metricLe (ψ.metric t') g₁ V θ hθ
    (fun q hq w => (hpt q hq w).trans_eq rfl) a b

/-- **(H-i) ⇐ (Hi-2a-1)**, through (Hi-2a) and (Hi-2) ((Hi-1), (Hi-3) proved). -/
theorem spacetimeSliceBackwardLocalLipschitz_of_chartDistortion
    (hC : SpacetimeWorldlineChartDistortionStatement.{u}) :
    SpacetimeSliceBackwardLocalLipschitzStatement.{u} :=
  spacetimeSliceBackwardLocalLipschitz_of_pullback
    (spacetimeWorldlinePullbackDistortion_of_chartDistortion hC)

/-- **(ii-b) ⇐ (Hi-2a)**: (ii-b) ⇐ (d1) ⇐ (d1-loc) (with (d1-mid) `sliceEDistApproxMidpoint`
proved) ⇐ (d1-loc-hop) ⇐ (H-i) ((H-ii), (H-iii) proved) ⇐ (Hi-2a). -/
theorem regularParabolicBallSliceDepth_of_pullbackDistortion
    (hFB : SpacetimeWorldlinePullbackDistortionStatement.{u}) :
    RegularParabolicBallSliceDepthStatement.{u} :=
  regularParabolicBallSliceDepth_of_lift <| spacetimeSliceFlowLift_of_local <|
    spacetimeSliceFlowLiftLocal_of_hop <| spacetimeSliceChartHopLift_of_backwardLocalLipschitz <|
      spacetimeSliceBackwardLocalLipschitz_of_pullback hFB

/-- **(ii-b) ⇐ (Hi-2a-1)**. -/
theorem regularParabolicBallSliceDepth_of_chartDistortion
    (hC : SpacetimeWorldlineChartDistortionStatement.{u}) :
    RegularParabolicBallSliceDepthStatement.{u} :=
  regularParabolicBallSliceDepth_of_pullbackDistortion
    (spacetimeWorldlinePullbackDistortion_of_chartDistortion hC)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (S-1), (S-2), (Hi-2a)**: `nashRowLimitCurvatureRadiusFloor'_of_sliceStepChildren`
with (ii-b) from `regularParabolicBallSliceDepth_of_pullbackDistortion`. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_rebase_exit_pullbackDistortion
    (hreb : RegularStarBoxSliceStepRebaseStatement.{u})
    (hexit : RegularStarBoxSliceStepExitStatement.{u})
    (hFB : SpacetimeWorldlinePullbackDistortionStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_sliceStepChildren hreb hexit
    (regularParabolicBallSliceDepth_of_pullbackDistortion hFB)

/-- **B1-iii over (S-1), (S-2), (Hi-2a-1)**. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_rebase_exit_chartDistortion
    (hreb : RegularStarBoxSliceStepRebaseStatement.{u})
    (hexit : RegularStarBoxSliceStepExitStatement.{u})
    (hC : SpacetimeWorldlineChartDistortionStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_rebase_exit_pullbackDistortion hreb hexit
    (spacetimeWorldlinePullbackDistortion_of_chartDistortion hC)

end RicciFlow.Bamler.Structure
