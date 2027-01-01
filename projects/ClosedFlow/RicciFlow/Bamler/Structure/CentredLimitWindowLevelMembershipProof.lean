/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLevelSurvivalChildren
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicBall
import RicciFlow.Bamler.MetricFlow.ChartRealizationProofPaper

/-! # (κ4b), proved: the worldline point of a window chart through a limit level point is in `S`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7140–7143. The child (κ4b)
`CentredLimitWindowLevelMembershipStatement` (`CentredLimitWindowLevelSurvivalChildren.lean`).

Let `c''` be a regular chart over `(-3/4, -1/2]` with `c''(b'', -1/2) = c(q', -1/2)`, and `B` the
connected component of `b''`. The set `O` of `q''` with `c(q'', -1/2) ∈ c''(B × times)` is an
open neighbourhood of `q'`, so by the closure clause it contains a `q''` linked through a chart
`c_l` to some `x ∈ S`; `c(q'', -1/2) = c''(b₁, -1/2)` with `b₁ ∈ B`. Both endpoints of
`[-5/8, -1/2]` are regular points (`x` is a point of the slice manifold, `c(q'', -1/2)` an
interior chart time), so `[-5/8, -1/2]` lies in the relative interiors of both chart intervals
(`RegularChart.mem_openTimes_of_isRegularPoint`), and the uniqueness of worldlines
(`toSpaceTime_eq_of_transitionsTimeIndependent`, from `H`-concentration) gives
`x = c''(b₁, -5/8)`. The image `c''(B, -5/8)` is a preconnected set of window points meeting `S`,
hence inside the component `S`; it contains `c''(b'', -5/8)`, which `c''` links to `q'`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A closed interval of chart times whose endpoints are relatively open chart times lies in the
relative interior of the chart interval. -/
private theorem wlm_Icc_subset_openTimes {I : Set ℝ} {F : MetricFlow.{u} I} (χ : F.RegularChart)
    {a b : ℝ} (hsub : Icc a b ⊆ χ.times) (ha : a ∈ χ.openTimes) (hb : b ∈ χ.openTimes) :
    Icc a b ⊆ χ.openTimes := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h1 | h1
  · exact h1 ▸ ha
  rcases eq_or_lt_of_le ht.2 with h2 | h2
  · exact h2 ▸ hb
  exact ⟨hsub ht, mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (Icc_mem_nhds h1 h2) hsub)⟩

/-- **Child (κ4b), proved.** -/
theorem centredLimitWindowLevelMembership : CentredLimitWindowLevelMembershipStatement.{u} E := by
  intro _ _ _ A X e y w T₀ L z p B δ D h Y hent φ R C hlim _ κ _ c₀ q₀ hq₀ hc₀d hc₀t _ κ' _ c q hq
    yinf hcd hint _ _ _ _ _ _ _ Lc _ ψ _ yS _ _ _ Φ _ _ _ _ q' _ _ hcl' c'' b'' h₁ hI hb''
  have hTI : R.flow.TransitionsTimeIndependent :=
    (hlim.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent
  have hIoo : Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c''.times := fun t ht => hI ⟨ht.1, ht.2.le⟩
  have hIcc : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c''.times := fun t ht =>
    hI ⟨by linarith [ht.1], ht.2⟩
  have hd'' : c''.dim = 4 :=
    (RegularChart.dim_eq_of_toSpaceTime_eq_of_mem c'' c h₁ hq hb'').trans hcd
  have h58 : (-5 / 8 : ℝ) ∈ c''.openTimes := mem_openTimes_of_window c'' hIoo
  -- regularity at `-1/2` of the points of `c`
  have hreg : ∀ q₁ : c.Carrier, R.flow.IsRegularPoint (c.toSpaceTime (q₁, ⟨-1 / 2, hq⟩)) :=
    fun q₁ => c.isRegularPoint (q₁, ⟨-1 / 2, hq⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint))
  have h12 : (-1 / 2 : ℝ) ∈ c''.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c'' (b'', ⟨-1 / 2, h₁⟩) (hb'' ▸ hreg q')
  have hO'' : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c''.openTimes := wlm_Icc_subset_openTimes c'' hIcc h58 h12
  -- the open neighbourhood `O` of `q'`
  have : LocallyConnectedSpace c''.Carrier :=
    ChartedSpace.locallyConnectedSpace (H := EuclideanSpace ℝ (Fin c''.dim)) (M := c''.Carrier)
  have hBo : IsOpen (connectedComponent b'') := isOpen_connectedComponent
  have hW : IsOpen (c''.toSpaceTime '' (connectedComponent b'' ×ˢ univ)) :=
    c''.isOpenEmbedding_toSpaceTime.isOpenMap _ (hBo.prod isOpen_univ)
  have hf : Continuous fun q₁ : c.Carrier => c.toSpaceTime (q₁, ⟨-1 / 2, hq⟩) :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  have hq'O : q' ∈ (fun q₁ : c.Carrier => c.toSpaceTime (q₁, ⟨-1 / 2, hq⟩)) ⁻¹'
      (c''.toSpaceTime '' (connectedComponent b'' ×ˢ univ)) :=
    ⟨(b'', ⟨-1 / 2, h₁⟩), ⟨mem_connectedComponent, mem_univ _⟩, hb''⟩
  obtain ⟨q'', ⟨⟨b₁, s⟩, ⟨hb₁, -⟩, hs⟩, x, -, c_l, b_l, hl₁, hl₂, hlI, hl12, hl58⟩ :=
    mem_closure_iff.1 hcl' _ (hW.preimage hf) hq'O
  have hs12 : (s : ℝ) = -1 / 2 := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hs
  obtain rfl : s = ⟨-1 / 2, h₁⟩ := Subtype.ext hs12
  -- uniqueness of worldlines: `x = c''(b₁, -5/8)`
  have hlIcc : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c_l.times := by
    rw [← uIcc_of_le (by norm_num)]
    exact hlI
  have hl12' : (-1 / 2 : ℝ) ∈ c_l.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c_l (b_l, ⟨-1 / 2, hl₁⟩) (hl12 ▸ hreg q'')
  have hl58' : (-5 / 8 : ℝ) ∈ c_l.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c_l (b_l, ⟨-5 / 8, hl₂⟩)
      (hl58 ▸ ((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart).2)
  have hOl : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c_l.openTimes :=
    wlm_Icc_subset_openTimes c_l hlIcc hl58' hl12'
  have hmem12 : (-1 / 2 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨by norm_num, le_rfl⟩
  have hmem58 : (-5 / 8 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨le_rfl, by norm_num⟩
  have hx58 : c_l.toSpaceTime (b_l, ⟨-5 / 8, hl₂⟩) = c''.toSpaceTime (b₁, ⟨-5 / 8, h58.1⟩) :=
    RegularChart.toSpaceTime_eq_of_transitionsTimeIndependent hTI c_l c'' hOl hO'' hmem12 hmem58
      (hl12.trans hs.symm)
  -- the preconnected slice image of the component of `b''`
  set K : Set (SliceManifold R.flow (-5 / 8) 4) :=
    c''.toSliceManifold h58 hd'' '' connectedComponent b'' with hK
  have hKc : IsPreconnected K :=
    isPreconnected_connectedComponent.image _
      (c''.continuous_toSliceManifold h58 hd'').continuousOn
  have hKW : K ⊆ windowSlicePoints R.flow := by
    rintro _ ⟨b₂, -, rfl⟩
    exact ⟨c'', b₂, h58.1, hIoo, rfl⟩
  have hxK : (x : SliceManifold R.flow (-5 / 8) 4) ∈ K :=
    ⟨b₁, hb₁, SliceManifold.ext (Subtype.ext (hl58.symm.trans hx58).symm)⟩
  have hx'K : c''.toSliceManifold h58 hd'' b'' ∈ K := ⟨b'', mem_connectedComponent, rfl⟩
  have hxS : (x : SliceManifold R.flow (-5 / 8) 4) ∈
      connectedComponentIn (windowSlicePoints R.flow) (windowCentrePoint c₀ q₀ hc₀d hc₀t) :=
    x.2
  have hx'S : c''.toSliceManifold h58 hd'' b'' ∈
      connectedComponentIn (windowSlicePoints R.flow) (windowCentrePoint c₀ q₀ hc₀d hc₀t) := by
    rw [connectedComponentIn_eq hxS]
    exact hKc.subset_connectedComponentIn hxK hKW hx'K
  refine ⟨⟨c''.toSliceManifold h58 hd'' b'', hx'S⟩, c'', b'', h₁, h58.1, ?_, hb'', rfl⟩
  rw [uIcc_of_le (by norm_num)]
  exact hIcc

end RicciFlow.Bamler.Structure
