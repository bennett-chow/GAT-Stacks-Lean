/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FlowLineSliceVolumeSplit
import RicciFlow.Bamler.Structure.Thm1569FlowMapJointContinuityProof

/-! # (a) FlowBox of CT-3: chart flow boxes of `∂_𝔱 - ∇f` (Theorem 15.69), proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Claim 15.65 (TeX l.5559–5566),
transplanted to `∂_𝔱 - ∇f` at TeX l.5722–5724. This file proves the child
`Thm1569FlowBoxChartStatement'` (`Thm1569FlowLineSliceVolumeSplit.lean`) as
`thm1569FlowBoxChart'`, with no open children.

## Proof

1. *The time-`t` flow map* (`thm1569_flowsTo_isOpen_continuousOn`): the points `z` of the slice
   at `s` that flow to time `t ≤ s` form an open set `D`, and the endpoint map `G` (chosen) is
   continuous on `D`: near each `z ∈ D`, `thm1569_flowMap_continuousAt` gives a flow map `G'`
   continuous at `z`, and `G = G'` near `z` by uniqueness of flow lines (`thm1569FlowsTo_eq`).
2. *Charts*: `c` a regular chart through `y` (so `t₂` is an open chart time), `c'` one through
   `y'`, `V = c_{t₂}⁻¹(D ∩ G⁻¹(range c'))` and `Φ = pr₁ ∘ (c')⁻¹ ∘ G ∘ c_{t₂}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

section FlowMap

variable {R : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- **The time-`t` flow map of `∂_𝔱 - ∇f` from the slice at `s ≥ t`.** The points of the slice at
`s` that flow to time `t` form an open set `D`, on which a choice `G` of the endpoint is
continuous. -/
theorem thm1569_flowsTo_isOpen_continuousOn (hT : R.times = Iic 0) {n : ℕ}
    {x₀ : R.flow.SpaceTime} (hx₀ : (x₀.time : ℝ) = 0)
    (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    {t s : ℝ} (hts : t ≤ s) (hs : s ∈ R.times) :
    ∃ (D : Set (R.flow.Slice ⟨s, hs⟩)) (G : R.flow.Slice ⟨s, hs⟩ → R.flow.SpaceTime),
      IsOpen D ∧ ContinuousOn G D ∧
      (∀ z ∈ D, Thm1569FlowsTo R.flow (thm1569Potential R.flow n x₀) t s ⟨⟨s, hs⟩, z⟩ (G z)) ∧
      ∀ z z', Thm1569FlowsTo R.flow (thm1569Potential R.flow n x₀) t s ⟨⟨s, hs⟩, z⟩ z' →
        z ∈ D := by
  classical
  set f := thm1569Potential R.flow n x₀
  set D : Set (R.flow.Slice ⟨s, hs⟩) := {z | ∃ z', Thm1569FlowsTo R.flow f t s ⟨⟨s, hs⟩, z⟩ z'}
  let G : R.flow.Slice ⟨s, hs⟩ → R.flow.SpaceTime := fun z =>
    if h : ∃ z', Thm1569FlowsTo R.flow f t s ⟨⟨s, hs⟩, z⟩ z' then h.choose else ⟨⟨s, hs⟩, z⟩
  have hG : ∀ z ∈ D, Thm1569FlowsTo R.flow f t s ⟨⟨s, hs⟩, z⟩ (G z) := fun z hz => by
    have hz' : ∃ z', Thm1569FlowsTo R.flow f t s ⟨⟨s, hs⟩, z⟩ z' := hz
    simp only [G, dite_eq_left hz']
    exact hz'.choose_spec
  -- near each point of `D`: the flow map of `thm1569_flowMap_continuousAt`
  have hloc : ∀ z ∈ D, ∃ N ∈ 𝓝 z, ∃ G' : R.flow.Slice ⟨s, hs⟩ → R.flow.SpaceTime,
      ContinuousAt G' z ∧ ∀ z'' ∈ N, Thm1569FlowsTo R.flow f t s ⟨⟨s, hs⟩, z''⟩ (G' z'') := by
    rintro z ⟨z', J, β, hJo, hJc, hJ0, hβs, -, hfl⟩
    obtain ⟨N, hN, G', hG'c, -, hW⟩ := thm1569_flowMap_continuousAt hT hx₀ hcompat hs
      (y := z) (s' := t) hJo (by rw [uIcc_of_ge hts]; exact hJc) hJ0 hβs hfl
    refine ⟨N, hN, G', hG'c, fun z'' hz'' => ?_⟩
    obtain ⟨l, h, β', hsub, hneg, hβ's, hfl', hβ't⟩ := hW z'' hz''
    exact ⟨Ioo l h, β', isOpen_Ioo, by rw [← uIcc_of_ge hts]; exact hsub, hneg, hβ's, hβ't,
      hfl'⟩
  have hDo : IsOpen D := isOpen_iff_mem_nhds.2 fun z hz => by
    obtain ⟨N, hN, G', -, hW⟩ := hloc z hz
    exact Filter.mem_of_superset hN fun z'' hz'' => ⟨_, hW z'' hz''⟩
  refine ⟨D, G, hDo, fun z hz => ?_, hG, fun z z' h => ⟨z', h⟩⟩
  obtain ⟨N, hN, G', hG'c, hW⟩ := hloc z hz
  have heq : G' =ᶠ[𝓝 z] G := Filter.mem_of_superset hN fun z'' hz'' =>
    (thm1569FlowsTo_eq hT hx₀ hts (hW z'' hz'') (hG z'' ⟨_, hW z'' hz''⟩) (Or.inl rfl)).2
  exact (hG'c.congr heq).continuousWithinAt

end FlowMap

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(a) FlowBox (`Thm1569FlowBoxChartStatement'`), proved.** Regular charts `c` through `y` and
`c'` through `y'`; `V` the `c_{t₂}`-preimage of the open set of points that flow to `t` with
endpoint in the range of `c'`, and `Φ = pr₁ ∘ (c')⁻¹ ∘ G ∘ c_{t₂}` with `G` the time-`t` flow map
(`thm1569_flowsTo_isOpen_continuousOn`). -/
theorem thm1569FlowBoxChart' {n Δ : ℕ} : Thm1569FlowBoxChartStatement'.{u} E n Δ := by
  classical
  intro _ _ _ _ _ _ _ _ R _ hZ _ x₀ hx₀ _ _ _ _ _ hcompat t t₂ htt _ y y' hy hyt hflow
  have hT : R.times = Iic 0 := hZ.2.1
  obtain ⟨⟨s, hs⟩, y₀⟩ := y
  change s = t₂ at hyt
  subst t₂
  obtain ⟨D, G, hDo, hGc, hDG, hGD⟩ :=
    thm1569_flowsTo_isOpen_continuousOn (n := n) hT hx₀ hcompat htt hs
  -- the chart `c` at `y`
  obtain ⟨c, hcN, ⟨p₀, σ⟩, hp₀⟩ := hy
  have hσ : (σ : ℝ) = s := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hp₀
  have h₂ : s ∈ c.openTimes := ⟨by rw [← hσ]; exact σ.2, hcN⟩
  have hσe : σ = ⟨s, h₂.1⟩ := Subtype.ext hσ
  subst hσe
  have hy₀ : c.slice ⟨s, h₂.1⟩ p₀ = y₀ :=
    (c.eq_slice_of_toSpaceTime_eq (p := (p₀, ⟨s, h₂.1⟩)) (t := ⟨s, h₂.1⟩) (y := y₀) hp₀).2
  -- the chart `c'` at `y'`
  have hy' : y' ∈ R.flow.regularPart ∧ (y'.time : ℝ) = t := by
    obtain ⟨J, β, -, hJc, -, -, hβt, hfl⟩ := hflow
    have h := hfl t (hJc ⟨le_rfl, htt⟩)
    rw [hβt] at h
    exact ⟨h.2.1, h.1⟩
  obtain ⟨c', hc'N, ⟨q₀, σ'⟩, hq₀⟩ := hy'.1
  have h₁ : t ∈ c'.openTimes :=
    ⟨by rw [← hy'.2, ← hq₀]; exact σ'.2, by rw [← hy'.2]; exact hc'N⟩
  have : Nonempty (c'.Carrier × c'.times) := ⟨(q₀, σ')⟩
  set H := c'.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph c'.toSpaceTime with hH
  have htgt : H.target = range c'.toSpaceTime := by
    rw [hH, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
  -- the flow map at `y₀`
  have hy₀D : y₀ ∈ D := hGD y₀ y' hflow
  have hGy₀ : G y₀ = y' := (thm1569FlowsTo_eq hT hx₀ htt (hDG y₀ hy₀D) hflow (Or.inl rfl)).2
  set κ : c.Carrier → R.flow.Slice ⟨s, hs⟩ := c.slice ⟨s, h₂.1⟩ with hκ
  have hκc : Continuous κ := c.continuous_slice _
  refine ⟨c, h₂, c', h₁, κ ⁻¹' (D ∩ G ⁻¹' range c'.toSpaceTime),
    fun p => (H.symm (G (κ p))).1,
    (hGc.isOpen_inter_preimage hDo c'.isOpen_range_toSpaceTime).preimage hκc,
    ⟨p₀, ?_, hp₀⟩, ?_, fun p hp => ?_⟩
  · have k1 : κ p₀ ∈ D := by rw [hy₀]; exact hy₀D
    have k2 : G (κ p₀) ∈ range c'.toSpaceTime := by rw [hy₀, hGy₀]; exact ⟨_, hq₀⟩
    exact ⟨k1, k2⟩
  · have h1 : ContinuousOn (fun p => G (κ p)) (κ ⁻¹' (D ∩ G ⁻¹' range c'.toSpaceTime)) :=
      hGc.comp hκc.continuousOn fun p hp => hp.1
    have h2 : ContinuousOn (fun p => H.symm (G (κ p)))
        (κ ⁻¹' (D ∩ G ⁻¹' range c'.toSpaceTime)) :=
      H.continuousOn_symm.comp h1 fun p hp => by rw [htgt]; exact hp.2
    exact continuous_fst.comp_continuousOn h2
  · have hfl := hDG (κ p) hp.1
    have hwt : ((G (κ p)).time : ℝ) = t := by
      obtain ⟨J, β, -, hJc, -, -, hβt, hfl'⟩ := hfl
      rw [← hβt]
      exact (hfl' t (hJc ⟨le_rfl, htt⟩)).1
    have hr : c'.toSpaceTime (H.symm (G (κ p))) = G (κ p) :=
      c'.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph_right_inv c'.toSpaceTime hp.2
    have he : H.symm (G (κ p)) = ((H.symm (G (κ p))).1, ⟨t, h₁.1⟩) :=
      Prod.ext rfl (Subtype.ext
        ((congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hr).trans hwt))
    have hend : c'.toSpaceTime ((H.symm (G (κ p))).1, ⟨t, h₁.1⟩) = G (κ p) := by
      rw [← he]; exact hr
    rw [hend]
    exact hfl

end RicciFlow.Bamler.Structure
