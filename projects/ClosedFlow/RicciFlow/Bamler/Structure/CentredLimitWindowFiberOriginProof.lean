/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberOriginChildren

/-! # (α3a′): the proved child (κ2) and the assembly over (κ1), (κ3), (κ4)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7140–7143. The children are frozen in
`CentredLimitWindowFiberOriginChildren.lean`.

* `centredLimitWindowFiberOpen` proves (κ2) `CentredLimitWindowFiberOpenStatement`: the linked
  fiber points are open in the fiber. If `x = c'(b, -5/8)` with `c'(b, -1/2) = c(q', -1/2)` and
  `q'` in the component `U` of `q`, then `U' = {b₁ | c'(b₁, -1/2) ∈ c(U × times)}` is open
  (`c` is an open embedding and `U` is open), and every point of `S` in the open set
  `c'(U' × times)` is linked through `c'` to a point of `U` (condition (2) of a regular chart).
* `centredLimitWindowFiberOrigin_of_children'` closes (α3a′) over (κ1), (κ3), (κ4).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (κ2), proved: the linked fiber points are open in the fiber.** -/
theorem centredLimitWindowFiberOpen : CentredLimitWindowFiberOpenStatement.{u} E := by
  intro _ _ _ A X e y w T₀ L z p B δ D h Y hent φ R C _ _ κ _ c₀ q₀ hq₀ hc₀d hc₀t _ κ' _ c q hq
    yinf _ _ _ _ _ _ _ _ _ Lc _ ψ _ yS _ _ _ Φ _ _ _ _ x hx
  obtain ⟨-, q', hq', c', b, h₁, h₂, hI, hb1, hb2⟩ := hx
  have : LocallyConnectedSpace c.Carrier :=
    ChartedSpace.locallyConnectedSpace (H := EuclideanSpace ℝ (Fin c.dim)) (M := c.Carrier)
  have hU : IsOpen (connectedComponent q) := isOpen_connectedComponent
  have hW : IsOpen (c.toSpaceTime '' (connectedComponent q ×ˢ univ)) :=
    c.isOpenEmbedding_toSpaceTime.isOpenMap _ (hU.prod isOpen_univ)
  have hf : Continuous fun b₁ : c'.Carrier => c'.toSpaceTime (b₁, ⟨-1 / 2, h₁⟩) :=
    c'.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  have hU' : IsOpen ((fun b₁ : c'.Carrier => c'.toSpaceTime (b₁, ⟨-1 / 2, h₁⟩)) ⁻¹'
      (c.toSpaceTime '' (connectedComponent q ×ˢ univ))) := hW.preimage hf
  have hV : IsOpen (c'.toSpaceTime '' (((fun b₁ : c'.Carrier =>
      c'.toSpaceTime (b₁, ⟨-1 / 2, h₁⟩)) ⁻¹' (c.toSpaceTime '' (connectedComponent q ×ˢ univ)))
        ×ˢ univ)) :=
    c'.isOpenEmbedding_toSpaceTime.isOpenMap _ (hU'.prod isOpen_univ)
  have hg : Continuous fun x₁ : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) =>
      ((((x₁ : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart)) : R.flow.SpaceTime) :=
    continuous_subtype_val.comp (SliceManifold.continuous_val.comp continuous_subtype_val)
  have hxV : ((((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart)) :
      R.flow.SpaceTime) ∈ c'.toSpaceTime '' (((fun b₁ : c'.Carrier =>
      c'.toSpaceTime (b₁, ⟨-1 / 2, h₁⟩)) ⁻¹' (c.toSpaceTime '' (connectedComponent q ×ˢ univ)))
        ×ˢ univ) :=
    ⟨(b, ⟨-5 / 8, h₂⟩), ⟨⟨(q', ⟨-1 / 2, hq⟩), ⟨hq', mem_univ _⟩, hb1.symm⟩, mem_univ _⟩, hb2⟩
  filter_upwards [hg.continuousAt.preimage_mem_nhds (hV.mem_nhds hxV)] with x₁ hx₁ hv₁
  obtain ⟨⟨b₁, s⟩, ⟨⟨⟨q₁, t⟩, ⟨hq₁, -⟩, ht⟩, -⟩, hs⟩ := hx₁
  have hs58 : (s : ℝ) = -5 / 8 :=
    (congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hs).trans (SliceManifold.time_val _)
  have ht12 : (t : ℝ) = -1 / 2 :=
    congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) ht
  obtain rfl : s = ⟨-5 / 8, h₂⟩ := Subtype.ext hs58
  obtain rfl : t = ⟨-1 / 2, hq⟩ := Subtype.ext ht12
  exact ⟨hv₁, q₁, hq₁, c', b₁, h₁, h₂, hI, ht.symm, hs⟩

/-- **(α3a′) over (κ1), (κ3), (κ4)**, with (κ2) proved (`centredLimitWindowFiberOpen`). -/
theorem centredLimitWindowFiberOrigin_of_children'
    (h1 : CentredLimitWindowFiberConstancyStatement.{u} E)
    (h3 : CentredLimitWindowFiberClosedStatement.{u} E)
    (h4 : CentredLimitWindowLevelSurvivalStatement.{u} E) :
    CentredLimitWindowFiberOriginStatement'.{u} E :=
  centredLimitWindowFiberOrigin_of_children h1 centredLimitWindowFiberOpen h3 h4

end RicciFlow.Bamler.Structure
