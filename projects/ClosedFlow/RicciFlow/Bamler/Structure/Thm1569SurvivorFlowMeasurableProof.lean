/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SurvivorMeasureTransportSplit
import RicciFlow.Bamler.Structure.Thm1569FlowMapJointContinuityProof
import RicciFlow.Bamler.Structure.Thm1560SurvivorTransportProof
import RicciFlow.Bamler.Structure.Thm1560WorldlineProof

/-! # Theorem 15.69: the flow map of `∂_𝔱 - ∇f` on survivors is bimeasurable

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69 (TeX l.5722–5724,
"again as in the proof of Theorem 15.60"), i.e. the Fubini step of Claim 15.65
(TeX l.5530–5541) for the field `∂_𝔱 - ∇f`. This file proves the child (ii)
`Thm1569SurvivorFlowMeasurableStatement'` (`Thm1569SurvivorMeasureTransportSplit.lean`) as
`thm1569SurvivorFlowMeasurable'`, with no open children.

## Proof

1. *Continuity* (`thm1569_survivorFlow_continuous`): for `y ∈ S₁`, the continuity method
   `thm1569_flowMap_continuousAt` gives a slice neighbourhood `N` of `y` and a space-time endpoint
   map `G`, continuous at `y`, such that every `y' ∈ N` flows to `G y'` at time `s₂`; by the
   pinning property `G y' = (s₂, e y')` on `N ∩ S₁`. A regular chart `c'` through `(s₂, e y)` is
   an open embedding, so `e y' = c'_{s₂}(pr₁ (c'⁻¹ (G y')))` near `y`, continuous at `y`.
2. *Symmetry* (`thm1569_survivorFlow_symm_pinned`): `e.symm` is pinned for the reversed pair of
   times, since a flow line through `z ∈ S₂` at `s₂` passes at `s₁` through a survivor `y ∈ S₁`,
   and pinning of `e` gives `e y = z`.
3. Continuous maps of the subtypes of the Borel slices are measurable.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

section FlowMap

variable {R : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- **The pinned flow map on survivors is continuous.** Let `e : S₁ → 𝒳_{s₂}` send each survivor
`y` at `s₁` (until `s₂`) to the point at time `s₂` of every flow line of `∂_𝔱 - ∇f` through `y`
(pinning property). Then `e` is continuous for the slice topologies. -/
theorem thm1569_survivorFlow_continuous (hT : R.times = Iic 0) {n : ℕ}
    {x₀ : R.flow.SpaceTime} (hx₀ : (x₀.time : ℝ) = 0)
    (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ R.times) (hs₂ : s₂ ∈ R.times)
    (e : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁ s₂ →
      R.flow.Slice ⟨s₂, hs₂⟩)
    (he : ∀ (y : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁ s₂) (J' : Set ℝ)
      (β : ℝ → R.flow.SpaceTime), IsOpen J' → uIcc s₁ s₂ ⊆ J' → J' ⊆ Iio 0 →
      β s₁ = ⟨⟨_, hs₁⟩, y⟩ → Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J' →
      β s₂ = ⟨⟨_, hs₂⟩, e y⟩) :
    Continuous e := by
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨J', β, hJ'o, hJ', hJ'0, hβs, hfl⟩ := y.2
  obtain ⟨N, hN, G, hGc, hGy, hW⟩ :=
    thm1569_flowMap_continuousAt hT hx₀ hcompat hs₁ hJ'o hJ' hJ'0 hβs hfl
  -- the endpoint map agrees with `e` on `N ∩ S₁`
  have hGe : ∀ y' : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁ s₂,
      y'.1 ∈ N → G y'.1 = ⟨⟨s₂, hs₂⟩, e y'⟩ := by
    intro y' hy'
    obtain ⟨l, h, β', hsub, hneg, hβ's, hfl', hβ't⟩ := hW y'.1 hy'
    rw [← hβ't]
    exact he y' (Ioo l h) β' isOpen_Ioo hsub hneg hβ's hfl'
  have hGy' : G y.1 = ⟨⟨s₂, hs₂⟩, e y⟩ := hGe y (mem_of_mem_nhds hN)
  -- a regular chart `c'` through `(s₂, e y)`
  have hreg : (⟨⟨s₂, hs₂⟩, e y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart := by
    have h := (hfl s₂ (hJ' right_mem_uIcc)).2.1
    rwa [he y J' β hJ'o hJ' hJ'0 hβs hfl] at h
  obtain ⟨c', -, ⟨q₀, σ'⟩, hq₀⟩ := hreg
  have hσ' : (σ' : ℝ) = s₂ := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hq₀
  have h₁ : s₂ ∈ c'.times := by rw [← hσ']; exact σ'.2
  have : Nonempty (c'.Carrier × c'.times) := ⟨(q₀, σ')⟩
  set H := c'.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph c'.toSpaceTime with hH
  have htgt : H.target = range c'.toSpaceTime := by
    rw [hH, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
  have hGyR : G y.1 ∈ range c'.toSpaceTime := by rw [hGy']; exact ⟨_, hq₀⟩
  have hGc' : ContinuousAt (fun y' : thm1569Survivors R.flow (thm1569Potential R.flow n x₀)
      hs₁ s₂ => G y'.1) y := hGc.comp continuous_subtype_val.continuousAt
  -- `e` is the chart reading of `G` near `y`
  have hev : (fun y' => c'.slice ⟨s₂, h₁⟩ (H.symm (G y'.1)).1) =ᶠ[𝓝 y] e := by
    have hN' : {y' : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁ s₂ |
        y'.1 ∈ N} ∈ 𝓝 y := continuous_subtype_val.continuousAt.preimage_mem_nhds hN
    have hR' : {y' : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁ s₂ |
        G y'.1 ∈ range c'.toSpaceTime} ∈ 𝓝 y :=
      hGc'.preimage_mem_nhds (c'.isOpen_range_toSpaceTime.mem_nhds hGyR)
    filter_upwards [hN', hR'] with y' hy'N hy'R
    have hr : c'.toSpaceTime (H.symm (G y'.1)) = G y'.1 :=
      c'.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph_right_inv c'.toSpaceTime hy'R
    exact (c'.eq_slice_of_toSpaceTime_eq (t := ⟨s₂, h₁⟩) (hr.trans (hGe y' hy'N))).2
  refine ContinuousAt.congr ?_ hev
  have hsymm : ContinuousAt (fun y' : thm1569Survivors R.flow (thm1569Potential R.flow n x₀)
      hs₁ s₂ => H.symm (G y'.1)) y :=
    (H.continuousAt_symm (by rw [htgt]; exact hGyR)).comp hGc'
  exact (c'.continuous_slice _).continuousAt.comp (continuous_fst.continuousAt.comp hsymm)

/-- **The inverse of a pinned flow map is pinned for the reversed times.** A flow line through
`z ∈ S₂` at `s₂` passes at `s₁` through a survivor `y`, and pinning of `e` gives `e y = z`. -/
theorem thm1569_survivorFlow_symm_pinned {n : ℕ} {x₀ : R.flow.SpaceTime}
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ R.times) (hs₂ : s₂ ∈ R.times)
    (e : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁ s₂ ≃
      thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₂ s₁)
    (he : ∀ (y : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁ s₂) (J' : Set ℝ)
      (β : ℝ → R.flow.SpaceTime), IsOpen J' → uIcc s₁ s₂ ⊆ J' → J' ⊆ Iio 0 →
      β s₁ = ⟨⟨_, hs₁⟩, y⟩ → Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J' →
      β s₂ = ⟨⟨_, hs₂⟩, e y⟩) :
    ∀ (z : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₂ s₁) (J' : Set ℝ)
      (β : ℝ → R.flow.SpaceTime), IsOpen J' → uIcc s₂ s₁ ⊆ J' → J' ⊆ Iio 0 →
      β s₂ = ⟨⟨_, hs₂⟩, z⟩ → Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J' →
      β s₁ = ⟨⟨_, hs₁⟩, e.symm z⟩ := by
  intro z J' β hJ'o hJ' hJ'0 hβs hfl
  have hJ'' : uIcc s₁ s₂ ⊆ J' := by rw [uIcc_comm]; exact hJ'
  have ht : (β s₁).time = ⟨s₁, hs₁⟩ := Subtype.ext (hfl s₁ (hJ' right_mem_uIcc)).1
  set y₀ := thm1560SliceOf R.flow (β s₁) ht
  have hy₀ : (⟨⟨s₁, hs₁⟩, y₀⟩ : R.flow.SpaceTime) = β s₁ := thm1560_mk_sliceOf R.flow (β s₁) ht
  have hmem : y₀ ∈ thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁ s₂ :=
    ⟨J', β, hJ'o, hJ'', hJ'0, hy₀.symm, hfl⟩
  have h2 := he ⟨y₀, hmem⟩ J' β hJ'o hJ'' hJ'0 hy₀.symm hfl
  rw [hβs] at h2
  have hz : e ⟨y₀, hmem⟩ = z := Subtype.ext (thm1560_point_eq_of_mk_eq h2).symm
  rw [← hz, Equiv.symm_apply_apply]
  exact hy₀.symm

end FlowMap

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (ii) `Thm1569SurvivorFlowMeasurableStatement'`, proved.** The pair's times are
`(-∞, 0]` (`hZ.2.1`) and its regular charts are compatible (`thm1560_compat`); `e` is continuous
(`thm1569_survivorFlow_continuous`), and so is `e.symm`, which is pinned for the reversed times
(`thm1569_survivorFlow_symm_pinned`). Continuous maps between subtypes of Borel slices are
measurable. -/
theorem thm1569SurvivorFlowMeasurable' {n Δ : ℕ} :
    Thm1569SurvivorFlowMeasurableStatement'.{u} E n Δ := by
  intro _ _ _ _ _ _ _ _ _ _ hZ _ _ hx₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs₁ hs₂ _ _ e he
  have hT := hZ.2.1
  have hcompat := thm1560_compat hZ
  have hc : Continuous fun y => (e y).1 :=
    thm1569_survivorFlow_continuous hT hx₀ hcompat hs₁ hs₂ (fun y => (e y).1) he
  have hcs : Continuous fun z => (e.symm z).1 :=
    thm1569_survivorFlow_continuous hT hx₀ hcompat hs₂ hs₁ (fun z => (e.symm z).1)
      (thm1569_survivorFlow_symm_pinned hs₁ hs₂ e he)
  exact ⟨(hc.subtype_mk fun y => (e y).2).measurable,
    (hcs.subtype_mk fun z => (e.symm z).2).measurable⟩

end RicciFlow.Bamler.Structure
