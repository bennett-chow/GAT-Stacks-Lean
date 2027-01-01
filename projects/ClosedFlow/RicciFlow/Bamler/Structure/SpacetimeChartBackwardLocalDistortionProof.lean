/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SpacetimeSliceBackwardLocalLipschitzSplit
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicBall
import DifferentialGeometry.Geometry.Metric.RestrictionDistance

/-! # (Hi-2) local backward distortion over a pulled-back worldline metric

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a), l.4802–4804
("bounded distortion of distances"). The node (Hi-2)
`SpacetimeChartBackwardLocalDistortionStatement` (`SpacetimeSliceBackwardLocalLipschitzSplit.lean`)
is reduced to one child:

* (Hi-2a) `SpacetimeWorldlinePullbackDistortionStatement` (open child): near `c₀` there are an
  open `V ⊆ W` and a single Riemannian metric `h` on `V` (the metric `g_{t'}` read back along the
  worldlines, `h = θ^* g'_{ψ,t'}` for a flow-box map `θ` into a chart `ψ` at time `t'`) with the
  pointwise distortion `h ≤ exp(2 n K |t' - t|) g'_{φ,t}` on `V`, and with `d_{t'}` of the lifts
  of points near `c₀` bounded by `d_h`.

The glue `spacetimeChartBackwardLocalDistortion_of_pullback` is the small-ball step: the proved
`exists_mem_nhds_riemannianEDistOf_le_of_inner_le` (near-shortest paths of `g'_{φ,t}|_V` between
points of a small ball stay where the pointwise comparison holds) gives
`d_h ≤ exp(n K |t' - t|) d_{g'_{φ,t}|_V}` near `c₀`, and the proved
`exists_mem_nhds_riemannianEDistOf_restrictOpen_eq` identifies `d_{g'_{φ,t}|_V}` with
`d_{g'_{φ,t}}` near `c₀`. No margin is needed: the conclusion holds for every
`κ ≥ exp(n K |t' - t|)`.

Main results:
* `spacetimeChartBackwardLocalDistortion_of_pullback` : (Hi-2) ⇐ (Hi-2a);
* `spacetimeSliceBackwardLocalLipschitz_of_pullback` : (H-i) ⇐ (Hi-2a);
* `nashRowLimitCurvatureRadiusFloor'_of_slicePullbackDistortion` :
  B1-iii ⇐ (ii-a) + (Hi-2a) + (d1-mid) + (B-iii).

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

/-- **(Hi-2a) The worldline metric at `t'` read back to the chart slice at `t`.** Let `𝓢` be a
Ricci flow spacetime, `P ⊆ 𝓜` with `sup_P |Rm| ≤ K`, `φ` an atlas chart, `t ∈ I'_φ`, `t' ∈ ℝ`,
and `W` a neighbourhood of `c₀ ∈ M'_φ` such that for every `c ∈ W` the point `φ(c, t)` survives
until `t'` and its worldline over the times between `t` and `t'` lies in `P`. Then there are an
open `V ⊆ W` containing `c₀` and a smooth Riemannian metric `h` on `V` with
`h ≤ exp(2 n K |t' - t|) g'_{φ,t}` pointwise on `V` (`n = dim φ`), and a neighbourhood `N` of `c₀`
with `d_{t'}(φ(a, t)(t'), φ(b, t)(t')) ≤ d_h(a, b)` for `a, b ∈ V ∩ N`.

*Why true.* Cover the compact worldline segment `r ↦ φ(c₀, t)(r)`, `r` between `t` and `t'`, by
finitely many atlas charts `ψ_0 = φ, ψ_1, …, ψ_N` with times `t = r_0, r_1, …, r_N = t'` such
that `[r_{i-1}, r_i]` (or `[r_i, r_{i-1}]`) lies in `ψ_i.times`. Flow-box maps
(`exists_flowBoxRep_chart`) give an open `V ∋ c₀`, `V ⊆ W`, and local diffeomorphisms
`θ_i : V → M'_{ψ_i}` with `φ(c, t)(r) = ψ_i(θ_i c, r)` for `r ∈ ψ_i.times`; at `r_{i-1}` the maps
`θ_{i-1}` and `θ_i` differ by a compatibility map, an isometry of `g'_{ψ_{i-1}, r_{i-1}}` and
`g'_{ψ_i, r_{i-1}}`. Put `h = θ_N^* g'_{ψ_N, t'}`. In the chart `ψ_i`, the points
`ψ_i(θ_i c, r) = φ(c, t)(r)` lie in `P`, so `|Rm_{g'_{ψ_i, r}}|(θ_i c) ≤ K`, and
`IsRicciFlowOn.inner_le_exp_of_curvDerivNorm_le` gives
`g'_{ψ_i, r_i} ≤ exp(2 n K |r_i - r_{i-1}|) g'_{ψ_i, r_{i-1}}` at `θ_i c`; reading these through
`dθ_i` and multiplying (the sum of the `|r_i - r_{i-1}|` is `|t' - t|`) gives the pointwise
bound. For `a, b ∈ V`, `C¹` paths in `V` are mapped by `θ_N` to paths in `M'_{ψ_N}` of the same
`g'_{ψ_N, t'}`-length, so `d_{t'}(lifts) ≤ d_{g'_{ψ_N, t'}}(θ_N a, θ_N b) ≤ d_h(a, b)`
(`chartSliceEDist_le`, `riemannianEDistOf_le_restrictOpen_of_metricLe`).

*Size.* 150–250 lines (the finite chart subdivision of the worldline segment and the flow-box
maps 80–150; the pointwise product of the distortion factors 40–60; the chart-distance step
20–40). A natural further split: the one-chart case (`t, t' ∈ ψ.times`, `h = θ^* g'_{ψ,t'}`)
and its composition along the subdivision. -/
def SpacetimeWorldlinePullbackDistortionStatement : Prop :=
  ∀ {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜) (P : Set 𝓜)
    (K : ℝ), 𝓢.RmBoundedOn P K → ∀ φ ∈ 𝓢.atlas, ∀ (t : ℝ) (ht : t ∈ φ.times) (t' : ℝ)
    (c₀ : φ.Carrier) (W : Set φ.Carrier), W ∈ 𝓝 c₀ →
    (∀ c ∈ W, t' ∈ 𝓢.survivalTimes (φ (c, ⟨t, ht⟩)) ∧
      ∀ r ∈ uIcc t t', 𝓢.survivalPoint (φ (c, ⟨t, ht⟩)) r ∈ P) →
    ∃ V : TopologicalSpace.Opens φ.Carrier, c₀ ∈ V ∧ (V : Set φ.Carrier) ⊆ W ∧
      ∃ h : SmoothRiemannianMetric (𝓡 φ.dim) V,
        (∀ c : V, ∀ v : TangentSpace (𝓡 φ.dim) c, h.inner c v v ≤
          Real.exp (2 * (φ.dim : ℝ) * K * |t' - t|) *
            ((φ.metric t).restrictOpen V).inner c v v) ∧
        ∃ N ∈ 𝓝 c₀, ∀ a b : V, (a : φ.Carrier) ∈ N → (b : φ.Carrier) ∈ N →
          𝓢.sliceEDist t' (𝓢.survivalPoint (φ ((a : φ.Carrier), ⟨t, ht⟩)) t')
              (𝓢.survivalPoint (φ ((b : φ.Carrier), ⟨t, ht⟩)) t') ≤
            riemannianEDistOf h a b

/-- **(Hi-2) ⇐ (Hi-2a).** With `e = exp(n K |t' - t|)`, (Hi-2a) gives `V`, `h` with
`h ≤ e² g'_{φ,t}|_V` and `d_{t'}(lifts) ≤ d_h` near `c₀`. The small-ball comparison
`exists_mem_nhds_riemannianEDistOf_le_of_inner_le` gives `d_h ≤ e d_{g'_{φ,t}|_V}` near `c₀`, and
`exists_mem_nhds_riemannianEDistOf_restrictOpen_eq` gives `d_{g'_{φ,t}|_V} = d_{g'_{φ,t}}` near
`c₀`; finally `e < κ`. -/
theorem spacetimeChartBackwardLocalDistortion_of_pullback
    (hFB : SpacetimeWorldlinePullbackDistortionStatement.{u}) :
    SpacetimeChartBackwardLocalDistortionStatement.{u} := by
  intro I 𝓜 _ 𝓢 P K hRm φ hφ t ht t' c₀ W hW hwl κ hκ
  obtain ⟨V, hc₀V, hVW, h, hcmp, N, hN, hlift⟩ := hFB 𝓢 P K hRm φ hφ t ht t' c₀ W hW hwl
  set e : ℝ := Real.exp ((φ.dim : ℝ) * K * |t' - t|) with he
  have hQ : Real.exp (2 * (φ.dim : ℝ) * K * |t' - t|) = e ^ 2 := by
    rw [he, sq, ← Real.exp_add]
    ring_nf
  let p : V := ⟨c₀, hc₀V⟩
  obtain ⟨N₁, hN₁, hd₁⟩ := exists_mem_nhds_riemannianEDistOf_le_of_inner_le
    ((φ.metric t).restrictOpen V) h (p := p) Filter.univ_mem (Q := e ^ 2) (by positivity)
    (fun x _ v => by rw [← hQ]; exact hcmp x v)
  have : LocallyCompactSpace φ.Carrier :=
    Manifold.locallyCompact_of_finiteDimensional (𝓡 φ.dim)
  obtain ⟨N₂, hN₂, hd₂⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_mem_nhds_riemannianEDistOf_restrictOpen_eq
      (φ.metric t) V p
  have hN₁' : ((↑) : V → φ.Carrier) '' N₁ ∈ 𝓝 c₀ :=
    V.isOpen.isOpenEmbedding_subtypeVal.image_mem_nhds.2 hN₁
  refine ⟨((↑) : V → φ.Carrier) '' N₁ ∩ N ∩ N₂, inter_mem (inter_mem hN₁' hN) hN₂, ?_, ?_⟩
  · rintro _ ⟨⟨⟨a, -, rfl⟩, -⟩, -⟩
    exact hVW a.2
  · rintro _ ⟨⟨⟨a, ha₁, rfl⟩, haN⟩, haN₂⟩ _ ⟨⟨⟨b, hb₁, rfl⟩, hbN⟩, hbN₂⟩
    have heκ : ENNReal.ofReal e ≤ ENNReal.ofReal κ := ENNReal.ofReal_le_ofReal hκ.le
    calc 𝓢.sliceEDist t' (𝓢.survivalPoint (φ ((a : φ.Carrier), ⟨t, ht⟩)) t')
          (𝓢.survivalPoint (φ ((b : φ.Carrier), ⟨t, ht⟩)) t') ≤ riemannianEDistOf h a b :=
          hlift a b haN hbN
      _ ≤ ENNReal.ofReal (Real.sqrt (e ^ 2)) *
            riemannianEDistOf ((φ.metric t).restrictOpen V) a b := hd₁ a ha₁ b hb₁
      _ = ENNReal.ofReal e * riemannianEDistOf (φ.metric t) (a : φ.Carrier) b := by
          rw [Real.sqrt_sq (Real.exp_pos _).le, hd₂ a b haN₂ hbN₂]
      _ ≤ ENNReal.ofReal κ * riemannianEDistOf (φ.metric t) (a : φ.Carrier) b := by
          gcongr

/-- **(H-i) ⇐ (Hi-2a)**, with (Hi-1) and (Hi-3) proved (J427). -/
theorem spacetimeSliceBackwardLocalLipschitz_of_pullback
    (hFB : SpacetimeWorldlinePullbackDistortionStatement.{u}) :
    SpacetimeSliceBackwardLocalLipschitzStatement.{u} :=
  spacetimeSliceBackwardLocalLipschitz_of_distortion
    (spacetimeChartBackwardLocalDistortion_of_pullback hFB)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (ii-a), (Hi-2a), (d1-mid), (B-iii)**. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_slicePullbackDistortion
    (hA : RegularStarBoxSliceLiftNearStatement.{u})
    (hFB : SpacetimeWorldlinePullbackDistortionStatement.{u})
    (hmid : SliceEDistApproxMidpointStatement.{u})
    (hBiii : RegularStarBoxChainStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_sliceLiftDistortion hA
    (spacetimeChartBackwardLocalDistortion_of_pullback hFB) hmid hBiii

end RicciFlow.Bamler.Structure
