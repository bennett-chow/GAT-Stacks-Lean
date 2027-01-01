/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RiemannianLocalLipschitzContinuationProof
import RicciFlow.Bamler.Spacetime.FlowBox

/-! # (H-i) local backward distortion over a one-worldline distortion child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a), l.4802–4804
("bounded distortion of distances"). The node (H-i) `SpacetimeSliceBackwardLocalLipschitzStatement`
(`SpacetimeSliceChartHopLiftSplit.lean`) is reduced to:

* (Hi-1) `spacetimeSliceLiftSet_isOpen` (PROVED): for an atlas chart `φ` and a chart time `t`,
  the set `S` of `c ∈ M'_φ` such that `φ(c, t)` survives until `t(z)` with
  `φ(c, t)(t(z)) ∈ B(z, s')` is open (survival is open, the survival map is continuous and
  distance balls are open in the slice);
* (Hi-2) `SpacetimeChartBackwardLocalDistortionStatement` (open child): along a chart
  neighbourhood `W ∋ c₀` whose worldlines over the times between `t` and `t'` stay in a set where
  `|Rm| ≤ K`, the backward map `c ↦ φ(c, t)(t')` is locally `κ`-Lipschitz from `(M'_φ, g'_{φ,t})`
  into `d_{t'}` for every `κ > exp(n K |t' - t|)`, `n = dim φ`;
* (Hi-3) `sliceEDist_lt_top_dim_eq` (PROVED): two atlas charts through two points at finite
  slice distance have the same dimension (consecutive chain points share a chart, and compatible
  charts meet in a local diffeomorphism).

The glue `spacetimeSliceBackwardLocalLipschitz_of_distortion` takes `n = dim (chartAt z)`,
`K = s'⁻²`, `τ = min(s'², s'² log κ / (n + 1))` and `W = S`: worldlines of points of `S` over
times between `t` and `t(z)` lie in `P(z; s')`, and `n K τ ≤ n log κ / (n + 1) < log κ`.

Main results:
* `spacetimeSliceLiftSet_isOpen` : (Hi-1);
* `sliceEDist_lt_top_dim_eq` : (Hi-3);
* `spacetimeSliceBackwardLocalLipschitz_of_distortion` : (H-i) ⇐ (Hi-2);
* `spacetimeSliceChartHopLift_of_continuation_distortion` : (d1-loc-hop) ⇐ (H-iii) + (Hi-2);
* `spacetimeSliceChartHopLift_of_backwardDistortion` : (d1-loc-hop) ⇐ (Hi-2) ((H-iii) proved, J420);
* `nashRowLimitCurvatureRadiusFloor'_of_sliceLiftDistortion` :
  B1-iii ⇐ (ii-a) + (Hi-2) + (d1-mid) + (B-iii).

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

/-- **(Hi-2) Backward distortion along one family of worldlines.** Let `𝓢` be a Ricci flow
spacetime, `P ⊆ 𝓜` with `sup_P |Rm| ≤ K`, `φ` an atlas chart, `t ∈ I'_φ`, `t' ∈ ℝ`, and `W` a
neighbourhood of `c₀ ∈ M'_φ` such that for every `c ∈ W` the point `φ(c, t)` survives until `t'`
and its worldline over the times between `t` and `t'` lies in `P`. Then for every
`κ > exp(n K |t' - t|)`, `n = dim φ`, some neighbourhood `U ⊆ W` of `c₀` satisfies
`d_{t'}(φ(c, t)(t'), φ(c', t)(t')) ≤ κ d_{g'_{φ,t}}(c, c')` for `c, c' ∈ U`.

*Why true.* Flow boxes along the worldline of `φ(c₀, t)` (`exists_flowBoxRep_chart`), glued by
the compatibility isometries, give an open `V ⊆ W` around `c₀`, a smooth Ricci flow `h_r` on `V`
for `r` between `t` and `t'` with `h_t = g'_{φ,t}`, an atlas chart `ψ` and a map `θ : V → M'_ψ`
with `φ(c, t)(t') = ψ(θ c, t')` and `θ^* g'_{ψ,t'} = h_{t'}`. Each `h_r` is a pullback of a chart
metric by a local isometry, so `|Rm_{h_r}|(c) ≤ K` (the point `φ(c, t)(r)` lies in `P`), and
`IsRicciFlowOn.inner_le_exp_of_curvDerivNorm_le` gives `h_{t'} ≤ exp(2 n K |t' - t|) h_t`. For
`U` a small `g'_{φ,t}`-ball around `c₀`, near-minimising paths between points of `U` stay in `V`;
their `θ`-images are paths of `ψ`-length `≤ exp(n K |t' - t|)` times their length, which bounds the
one-chart distance at `t'`; the margin `κ > exp(n K |t' - t|)` absorbs the near-minimality.

*Size.* 150–220 lines (flow box metric along the segment, or a finite subdivision of the segment
into one-chart pieces with multiplicative constants, 80–120; the distortion step 20–40; the
small-ball step 40–60). -/
def SpacetimeChartBackwardLocalDistortionStatement : Prop :=
  ∀ {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜) (P : Set 𝓜)
    (K : ℝ), 𝓢.RmBoundedOn P K → ∀ φ ∈ 𝓢.atlas, ∀ (t : ℝ) (ht : t ∈ φ.times) (t' : ℝ)
    (c₀ : φ.Carrier) (W : Set φ.Carrier), W ∈ 𝓝 c₀ →
    (∀ c ∈ W, t' ∈ 𝓢.survivalTimes (φ (c, ⟨t, ht⟩)) ∧
      ∀ r ∈ uIcc t t', 𝓢.survivalPoint (φ (c, ⟨t, ht⟩)) r ∈ P) →
    ∀ κ : ℝ, Real.exp ((φ.dim : ℝ) * K * |t' - t|) < κ →
      ∃ U ∈ 𝓝 c₀, U ⊆ W ∧ ∀ c ∈ U, ∀ c' ∈ U,
        𝓢.sliceEDist t' (𝓢.survivalPoint (φ (c, ⟨t, ht⟩)) t')
            (𝓢.survivalPoint (φ (c', ⟨t, ht⟩)) t') ≤
          ENNReal.ofReal κ * riemannianEDistOf (φ.metric t) c c'

section Children

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]

/-- **(Hi-1) The lifted ball is open in a chart slice.** For an atlas chart `φ` and `t ∈ I'_φ`,
the set of `c ∈ M'_φ` such that `φ(c, t)` survives until `t(z)` with
`φ(c, t)(t(z)) ∈ B(z, s')` is open: it is the preimage, under the continuous chart slice map, of
the open set of points of `𝓜_t` that survive until `t(z)` (`isOpen_setOf_mem_survivalTimes`)
intersected with the preimage of the open ball `B(z, s') ⊆ 𝓜_{t(z)}` (`isOpen_sliceBall`) under
the survival map, continuous there (`continuousOn_survivalPoint`). -/
theorem spacetimeSliceLiftSet_isOpen (𝓢 : RicciFlowSpacetime I 𝓜) (z : 𝓜) (s' : ℝ)
    (φ : SpacetimeChart I 𝓜 𝓢.time) {t : ℝ} (ht : t ∈ φ.times) :
    IsOpen {c : φ.Carrier | 𝓢.time z ∈ 𝓢.survivalTimes (φ (c, ⟨t, ht⟩)) ∧
      𝓢.survivalPoint (φ (c, ⟨t, ht⟩)) (𝓢.time z) ∈ 𝓢.sliceBall z s'} := by
  classical
  set O : Set (𝓢.slice t) := {y | 𝓢.time z ∈ 𝓢.survivalTimes y} with hO
  have hOo : IsOpen O := RicciFlowSpacetime.isOpen_setOf_mem_survivalTimes t (𝓢.time z)
  let G : 𝓢.slice t → 𝓢.slice (𝓢.time z) := fun y =>
    if h : 𝓢.time z ∈ 𝓢.survivalTimes y then
      ⟨𝓢.survivalPoint y (𝓢.time z), 𝓢.time_survivalPoint h⟩
    else ⟨z, rfl⟩
  have hGO : ∀ y ∈ O, (G y : 𝓜) = 𝓢.survivalPoint y (𝓢.time z) := fun y hy => by
    have hy' : 𝓢.time z ∈ 𝓢.survivalTimes y := hy
    simp only [G, hy', ↓reduceDIte]
  have hcont : ContinuousOn (fun y : 𝓜 => 𝓢.survivalPoint y (𝓢.time z))
      (((↑) : 𝓢.slice t → 𝓜) '' O) :=
    RicciFlowSpacetime.continuousOn_survivalPoint (by rintro _ ⟨y, -, rfl⟩; exact y.2)
      (by rintro _ ⟨y, hy, rfl⟩; exact hy)
  have hGc : ContinuousOn G O := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    refine (hcont.comp continuous_subtype_val.continuousOn
      (fun y hy => mem_image_of_mem _ hy)).congr fun y hy => ?_
    exact hGO y hy
  have hopen : IsOpen (O ∩ G ⁻¹' (((↑) : 𝓢.slice (𝓢.time z) → 𝓜) ⁻¹' 𝓢.sliceBall z s')) :=
    hGc.isOpen_inter_preimage hOo (𝓢.isOpen_sliceBall z s')
  have heq : {c : φ.Carrier | 𝓢.time z ∈ 𝓢.survivalTimes (φ (c, ⟨t, ht⟩)) ∧
      𝓢.survivalPoint (φ (c, ⟨t, ht⟩)) (𝓢.time z) ∈ 𝓢.sliceBall z s'} =
      𝓢.chartSliceMap ht ⁻¹'
        (O ∩ G ⁻¹' (((↑) : 𝓢.slice (𝓢.time z) → 𝓜) ⁻¹' 𝓢.sliceBall z s')) := by
    ext c
    simp only [mem_preimage, mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [hGO _ h1]; exact h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [hGO _ h1] at h2; exact h2⟩
  rw [heq]
  exact hopen.preimage (𝓢.isOpenEmbedding_chartSliceMap ht).continuous

/-- Two atlas charts through one point have the same dimension (compatibility). -/
theorem dim_eq_of_mem_range_of_mem_range (𝓢 : RicciFlowSpacetime I 𝓜) {x : 𝓜}
    {φ ψ : SpacetimeChart I 𝓜 𝓢.time} (hφ : φ ∈ 𝓢.atlas) (hψ : ψ ∈ 𝓢.atlas)
    (hxφ : x ∈ range φ) (hxψ : x ∈ range ψ) : φ.dim = ψ.dim := by
  obtain ⟨p, hp⟩ := hxφ
  obtain ⟨q, hq⟩ := hxψ
  obtain ⟨χ, U, -, -, hpU, -, -, -, -, hχ, -⟩ := 𝓢.compatible φ hφ ψ hψ p q (hp.trans hq.symm)
  exact dim_eq_of_isLocalDiffeomorphAt (hχ ⟨p.1, hpU⟩)

/-- A finite one-chart distance comes from a chart through both points. -/
theorem exists_chart_of_chartSliceEDist_lt_top (𝓢 : RicciFlowSpacetime I 𝓜) {t : ℝ} {x y : 𝓜}
    (h : 𝓢.chartSliceEDist t x y < ⊤) : ∃ φ ∈ 𝓢.atlas, x ∈ range φ ∧ y ∈ range φ := by
  unfold RicciFlowSpacetime.chartSliceEDist at h
  obtain ⟨φ, h⟩ := iInf_lt_iff.1 h
  obtain ⟨hφ, h⟩ := iInf_lt_iff.1 h
  obtain ⟨a, h⟩ := iInf_lt_iff.1 h
  obtain ⟨b, h⟩ := iInf_lt_iff.1 h
  obtain ⟨s, h⟩ := iInf_lt_iff.1 h
  obtain ⟨-, h⟩ := iInf_lt_iff.1 h
  obtain ⟨ha, h⟩ := iInf_lt_iff.1 h
  obtain ⟨hb, -⟩ := iInf_lt_iff.1 h
  exact ⟨φ, hφ, ⟨_, ha⟩, ⟨_, hb⟩⟩

/-- **(Hi-3) Charts at finite slice distance have one dimension.** If `d_t(x, y) < ∞`, then any
atlas charts `φ ∋ x`, `ψ ∋ y` have `dim φ = dim ψ`: consecutive points of a finite chain share a
chart, and charts through a common point have one dimension. -/
theorem sliceEDist_lt_top_dim_eq (𝓢 : RicciFlowSpacetime I 𝓜) {t : ℝ} {x y : 𝓜}
    (h : 𝓢.sliceEDist t x y < ⊤) {φ ψ : SpacetimeChart I 𝓜 𝓢.time} (hφ : φ ∈ 𝓢.atlas)
    (hψ : ψ ∈ 𝓢.atlas) (hxφ : x ∈ range φ) (hyψ : y ∈ range ψ) : φ.dim = ψ.dim := by
  obtain ⟨l, hl⟩ := iInf_lt_iff.1 h
  induction l generalizing x φ with
  | nil =>
    obtain ⟨φ', hφ', hx', hy'⟩ := exists_chart_of_chartSliceEDist_lt_top 𝓢 hl
    exact (dim_eq_of_mem_range_of_mem_range 𝓢 hφ hφ' hxφ hx').trans
      (dim_eq_of_mem_range_of_mem_range 𝓢 hφ' hψ hy' hyψ)
  | cons w l ih =>
    have hl' : 𝓢.chartSliceEDist t x w + 𝓢.chainEDist t w l y < ⊤ := hl
    obtain ⟨h1, h2⟩ := ENNReal.add_lt_top.1 hl'
    obtain ⟨φ', hφ', hx', hw'⟩ := exists_chart_of_chartSliceEDist_lt_top 𝓢 h1
    exact (dim_eq_of_mem_range_of_mem_range 𝓢 hφ hφ' hxφ hx').trans
      (ih (h2.trans_le' (iInf_le _ l)) hφ' hw' h2)

end Children

/-- **(H-i) ⇐ (Hi-2).** With `n = dim (chartAt z)`, `K = s'⁻²` and
`τ = min(s'², s'² log κ / (n + 1))`: for a chart `φ` at `t`, `|t - t(z)| ≤ τ`, and `c₀` in the set
`S` of (Hi-1), take `W = S` (open by (Hi-1)). For `c ∈ S` and `r` between `t` and `t(z)`, the
point `φ(c, t)(r)` is `y(r)` for `y = φ(c, t)(t(z)) ∈ B(z, s')` and `|r - t(z)| ≤ s'²`, so it lies
in `P(z; s')`, where `|Rm| ≤ s'⁻²`. By (Hi-3) and `dim_eq_of_survivalPoint_mem_range`,
`dim φ = n`, and `n s'⁻² |t(z) - t| ≤ n log κ / (n + 1) < log κ`. (Hi-2) gives `U ⊆ S`. -/
theorem spacetimeSliceBackwardLocalLipschitz_of_distortion
    (hD : SpacetimeChartBackwardLocalDistortionStatement.{u}) :
    SpacetimeSliceBackwardLocalLipschitzStatement.{u} := by
  intro I 𝓜 _ 𝓢 z s' hs' _hU hRm κ hκ
  set n : ℕ := (𝓢.chartAt z).dim with hn
  have hlog : 0 < Real.log κ := Real.log_pos hκ
  have hs2 : 0 < s' ^ 2 := by positivity
  refine ⟨min (s' ^ 2) (s' ^ 2 * Real.log κ / (n + 1)), lt_min hs2 (by positivity),
    fun t ht htz φ hφ hφt c₀ hc₀s hc₀B => ?_⟩
  set S : Set φ.Carrier := {c | 𝓢.time z ∈ 𝓢.survivalTimes (φ (c, ⟨t, hφt⟩)) ∧
    𝓢.survivalPoint (φ (c, ⟨t, hφt⟩)) (𝓢.time z) ∈ 𝓢.sliceBall z s'} with hS
  have hSo : IsOpen S := spacetimeSliceLiftSet_isOpen 𝓢 z s' φ hφt
  have hτ1 : |t - 𝓢.time z| ≤ s' ^ 2 := htz.trans (min_le_left _ _)
  have hτ2 : |𝓢.time z - t| ≤ s' ^ 2 * Real.log κ / (n + 1) := by
    rw [abs_sub_comm]; exact htz.trans (min_le_right _ _)
  -- worldlines of points of `S` stay in `P(z; s')`
  have hW : ∀ c ∈ S, 𝓢.time z ∈ 𝓢.survivalTimes (φ (c, ⟨t, hφt⟩)) ∧
      ∀ r ∈ uIcc t (𝓢.time z), 𝓢.survivalPoint (φ (c, ⟨t, hφt⟩)) r ∈ 𝓢.parabolicBall z s' := by
    intro c hc
    refine ⟨hc.1, fun r hr => ?_⟩
    have hx : 𝓢.time (φ (c, ⟨t, hφt⟩)) = t := 𝓢.time_chart_apply _ _
    obtain ⟨γ, hγ, hγx, hγy⟩ := RicciFlowSpacetime.survivesTo_survivalPoint hc.1
    rw [hx] at hγ hγx
    have hr' : r ∈ uIcc (𝓢.time (φ (c, ⟨t, hφt⟩))) (𝓢.time z) := by rw [hx]; exact hr
    have hxr : 𝓢.survivalPoint (φ (c, ⟨t, hφt⟩)) r = γ r := by
      have h := RicciFlowSpacetime.survivesTo_of_isWorldlineOn (𝓢 := 𝓢)
        (by rw [hx]; exact hγ) (by rw [hx]; exact hγx) hr'
      exact h.survivalPoint_eq
    rw [hxr, RicciFlowSpacetime.parabolicBall, RicciFlowSpacetime.mem_parabolicNbhd]
    have hyt : 𝓢.time (𝓢.survivalPoint (φ (c, ⟨t, hφt⟩)) (𝓢.time z)) = 𝓢.time z := hc.2.1
    refine ⟨_, hc.2, r, ?_, γ, ?_, ?_, rfl⟩
    · obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := mem_uIcc.1 hr <;>
      · constructor <;> linarith [(abs_le.1 hτ1).1, (abs_le.1 hτ1).2]
    · rw [hyt]
      exact hγ.mono (uIcc_subset_uIcc right_mem_uIcc hr)
    · rw [hyt]
      exact hγy
  -- the dimension of `φ`
  have hdim : φ.dim = n := by
    set y := 𝓢.survivalPoint (φ (c₀, ⟨t, hφt⟩)) (𝓢.time z) with hy
    have h1 : φ.dim = (𝓢.chartAt y).dim :=
      RicciFlowSpacetime.dim_eq_of_survivalPoint_mem_range hφ hφt c₀ hc₀s
        (𝓢.chartAt_mem_atlas y) (𝓢.mem_range_chartAt y)
    have h2 : (𝓢.chartAt z).dim = (𝓢.chartAt y).dim :=
      sliceEDist_lt_top_dim_eq 𝓢 (hc₀B.2.trans ENNReal.ofReal_lt_top) (𝓢.chartAt_mem_atlas z)
        (𝓢.chartAt_mem_atlas y) (𝓢.mem_range_chartAt z) (𝓢.mem_range_chartAt y)
    rw [h1, ← h2]
  have hexp : Real.exp ((φ.dim : ℝ) * (s' ^ 2)⁻¹ * |𝓢.time z - t|) < κ := by
    rw [hdim]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have h1 : (n : ℝ) * (s' ^ 2)⁻¹ * |𝓢.time z - t| ≤
        (n : ℝ) * (s' ^ 2)⁻¹ * (s' ^ 2 * Real.log κ / (n + 1)) := by gcongr
    have h2 : (n : ℝ) * (s' ^ 2)⁻¹ * (s' ^ 2 * Real.log κ / (n + 1)) =
        n * Real.log κ / (n + 1) := by field_simp
    have h3 : (n : ℝ) * Real.log κ / (n + 1) < Real.log κ := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    calc Real.exp ((n : ℝ) * (s' ^ 2)⁻¹ * |𝓢.time z - t|) < Real.exp (Real.log κ) :=
          Real.exp_lt_exp.2 (by linarith)
      _ = κ := Real.exp_log (by linarith)
  obtain ⟨U, hU, hUS, hUL⟩ := hD 𝓢 (𝓢.parabolicBall z s') (s' ^ 2)⁻¹ hRm φ hφ t hφt (𝓢.time z)
    c₀ S (hSo.mem_nhds ⟨hc₀s, hc₀B⟩) (fun c hc => hW c hc) κ hexp
  exact ⟨U, hU, hUS, hUL⟩

/-- **(d1-loc-hop) ⇐ (H-iii) + (Hi-2).** -/
theorem spacetimeSliceChartHopLift_of_continuation_distortion
    (hG : RiemannianLocalLipschitzContinuationStatement.{u})
    (hD : SpacetimeChartBackwardLocalDistortionStatement.{u}) :
    SpacetimeSliceChartHopLiftStatement.{u} :=
  spacetimeSliceChartHopLift_of_localLipschitz_continuation hG
    (spacetimeSliceBackwardLocalLipschitz_of_distortion hD)

/-- **(d1-loc-hop) ⇐ (Hi-2)**, with (H-ii), (H-iii), (Hi-1) and (Hi-3) proved. -/
theorem spacetimeSliceChartHopLift_of_backwardDistortion
    (hD : SpacetimeChartBackwardLocalDistortionStatement.{u}) :
    SpacetimeSliceChartHopLiftStatement.{u} :=
  spacetimeSliceChartHopLift_of_backwardLocalLipschitz
    (spacetimeSliceBackwardLocalLipschitz_of_distortion hD)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (ii-a), (Hi-2), (d1-mid), (B-iii)** ((H-ii), (H-iii), (Hi-1), (Hi-3) proved). -/
theorem nashRowLimitCurvatureRadiusFloor'_of_sliceLiftDistortion
    (hA : RegularStarBoxSliceLiftNearStatement.{u})
    (hD : SpacetimeChartBackwardLocalDistortionStatement.{u})
    (hmid : SliceEDistApproxMidpointStatement.{u})
    (hBiii : RegularStarBoxChainStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_sliceLiftHopGrandchildren_proved hA
    (spacetimeSliceBackwardLocalLipschitz_of_distortion hD) hmid hBiii

end RicciFlow.Bamler.Structure
