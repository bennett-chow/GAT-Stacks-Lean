/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberCompactGenPort
import RicciFlow.Bamler.Structure.WindowFiberLinkMapProof
import RicciFlow.Bamler.Structure.ShiftActionFiberChainGenPort

/-! # Child (β2a-Gen): the link map of the fiber in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7140–7143; Bamler II, Theorem 9.12 (Claim 9.12.1) and 9.24. Proof of the frozen
`WindowFiberLinkMapStatementGen n` (`CentredLimitWindowFiberCompactGenPort.lean`), a port of the
proved `n = 4` `windowFiberLinkMap` (`WindowFiberLinkMapProof.lean`).

The dimension-free helpers `mem_interior_of_toSpaceTime_eq`, `toSpaceTime_eq_of_eq` and
`edist_ne_top_of_mem_connectedComponent` of `WindowFiberLinkMapProof` are reused; the two
helpers stated over `windowSlicePoints` are restated over `windowSlicePointsGen F n`
(`Icc_subset_interior_of_linkGen`, `link_uniqueGen`). The proof is otherwise verbatim
(`4 ↦ n`, `windowVec ↦ windowVecGen`, `WindowFiberLink ↦ WindowFiberLinkGen`).

With (β1b-Gen) and (β2b-Gen) proved (`ShiftActionFiberChainGenPort.lean`),
`centredLimitWindowFiberCompactGen'` gives (α3b′-Gen) unconditionally.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry TopologicalSpace Topology
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
namespace WindowFiberLinkMapGenPort

open WindowFiberLinkMapProof

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- A link chart of a window point has `[-5/8, -1/2]` in the interior of its times (dimension
`n`; port of `WindowFiberLinkMapProof.Icc_subset_interior_of_link`). -/
theorem Icc_subset_interior_of_linkGen {n : ℕ} {c : F.RegularChart}
    {hq : (-1 / 2 : ℝ) ∈ c.times} (hint : (-1 / 2 : ℝ) ∈ interior c.times) {q' : c.Carrier}
    {x : SliceManifold F (-5 / 8) n} (hx : x ∈ windowSlicePointsGen F n) (c' : F.RegularChart)
    (b : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times) (h₂ : (-5 / 8 : ℝ) ∈ c'.times)
    (e₁ : c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩))
    (e₂ : c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩) = ((x : F.regularPart) : F.SpaceTime)) :
    Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ interior c'.times := by
  obtain ⟨c₃, b₃, h₃, hJ, e₃⟩ := hx
  have i₁ := mem_interior_of_toSpaceTime_eq c' c b q' h₁ hq e₁ hint
  have i₂ := mem_interior_of_toSpaceTime_eq c' c₃ b b₃ h₂ h₃ (e₂.trans e₃.symm)
    (isOpen_Ioo.subset_interior_iff.2 hJ ⟨by norm_num, by norm_num⟩)
  exact c'.ordConnected_times.interior.out i₂ i₁

/-- **Links are unique** in dimension `n`: a window point is linked to at most one point of `c`
at `-1/2` (port of `WindowFiberLinkMapProof.link_unique`). -/
theorem link_uniqueGen (hT : F.TransitionsTimeIndependent) {n : ℕ} {c : F.RegularChart}
    {hq : (-1 / 2 : ℝ) ∈ c.times} (hint : (-1 / 2 : ℝ) ∈ interior c.times)
    {x : SliceManifold F (-5 / 8) n} (hx : x ∈ windowSlicePointsGen F n) {q₁ q₂ : c.Carrier}
    (hl₁ : WindowFiberLinkGen c hq q₁ x) (hl₂ : WindowFiberLinkGen c hq q₂ x) : q₁ = q₂ := by
  obtain ⟨c₁, b₁, k₁, l₁, -, e₁, f₁⟩ := hl₁
  obtain ⟨c₂, b₂, k₂, l₂, -, e₂, f₂⟩ := hl₂
  have i₁ := Icc_subset_interior_of_linkGen hint hx c₁ b₁ k₁ l₁ e₁ f₁
  have i₂ := Icc_subset_interior_of_linkGen hint hx c₂ b₂ k₂ l₂ e₂ f₂
  have hl : (-5 / 8 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨le_rfl, by norm_num⟩
  have hr : (-1 / 2 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨by norm_num, le_rfl⟩
  have h := toSpaceTime_eq_of_eq hT c₁ c₂ b₁ b₂ i₁ i₂ hl (f₁.trans f₂.symm) hr
  have h' := e₁.symm.trans (h.trans e₂)
  exact congrArg Prod.fst (c.injective_toSpaceTime h')

end WindowFiberLinkMapGenPort

open WindowFiberLinkMapProof WindowFiberLinkMapGenPort

/-- **(β2a-Gen) The link map of the fiber** in dimension `n` (Bamler III lines 7140–7143;
Bamler II 9.12, 9.24; port of `windowFiberLinkMap`). -/
theorem windowFiberLinkMapGen (n : ℕ) : WindowFiberLinkMapStatementGen.{u} n := by
  intro _ R H hH c₀ q₀ hc₀d hc₀t c q hq yinf _ hint yS _ hfwd hback
  classical
  have hT := hH.transitionsTimeIndependent
  have hwin : ∀ x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
      (x : SliceManifold R.flow (-5 / 8) n) ∈ windowSlicePointsGen R.flow n :=
    fun x => windowSliceComponentGen_subset _ _ x.2
  let L : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) → c.Carrier :=
    fun x => if hx : windowVecGen yS x = 0 then (hfwd x hx).choose else q
  have hspec : ∀ x, windowVecGen yS x = 0 → L x ∈ connectedComponent q ∧
      (∀ a, yinf a (L x) = 0) ∧
      WindowFiberLinkGen c hq (L x) (x : SliceManifold R.flow (-5 / 8) n) := by
    intro x hx
    have hL : L x = (hfwd x hx).choose := dite_eq_left hx
    rw [hL]
    exact (hfwd x hx).choose_spec
  refine ⟨L, fun x hx => ⟨(hspec x hx).1, (hspec x hx).2.1, (hspec x hx).2.2,
    edist_ne_top_of_mem_connectedComponent c _ (hspec x hx).1⟩, ?_, ?_⟩
  · intro xs x hxs hx hlim
    obtain ⟨c'', b, h₁, h₂, -, e₁, e₂⟩ := (hspec x hx).2.2
    have i'' := Icc_subset_interior_of_linkGen hint (hwin x) c'' b h₁ h₂ e₁ e₂
    have : Nonempty (c''.Carrier × c''.times) := ⟨(b, ⟨-1 / 2, h₁⟩)⟩
    let G : c.Carrier → R.flow.SpaceTime := fun y => c.toSpaceTime (y, ⟨-1 / 2, hq⟩)
    have hG : Continuous G :=
      c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
    have hGlim : Tendsto (fun m => G (L (xs m))) atTop (𝓝 (G (L x))) :=
      (hG.tendsto _).comp hlim
    have hz : G (L x) ∈ range c''.toSpaceTime := ⟨_, e₁⟩
    let e := c''.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph c''.toSpaceTime
    let P : ℕ → c''.Carrier × c''.times := fun m => e.symm (G (L (xs m)))
    have h0 : e.symm (G (L x)) = (b, ⟨-1 / 2, h₁⟩) := by
      change e.symm (c.toSpaceTime (L x, ⟨-1 / 2, hq⟩)) = _
      rw [← e₁]
      exact IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _
    have hP : Tendsto P atTop (𝓝 (b, ⟨-1 / 2, h₁⟩)) := by
      rw [← h0]
      exact (e.continuousAt_symm
        (by rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hz)).tendsto.comp hGlim
    have hev : ∀ᶠ m in atTop, G (L (xs m)) ∈ range c''.toSpaceTime :=
      hGlim.eventually (c''.isOpen_range_toSpaceTime.mem_nhds hz)
    have hl : (-5 / 8 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨le_rfl, by norm_num⟩
    have hr : (-1 / 2 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨by norm_num, le_rfl⟩
    have hkey : ∀ᶠ m in atTop,
        c''.toSpaceTime ((P m).1, ⟨-5 / 8, h₂⟩) =
          (((xs m : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) :
            R.flow.SpaceTime) := by
      filter_upwards [hev] with m hm
      have hrinv : c''.toSpaceTime (P m) = G (L (xs m)) :=
        IsOpenEmbedding.toOpenPartialHomeomorph_right_inv _ _ hm
      have ht : (P m).2 = ⟨-1 / 2, h₁⟩ := by
        apply Subtype.ext
        have h := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hrinv
        simpa [G] using h
      have hPm : P m = ((P m).1, ⟨-1 / 2, h₁⟩) := Prod.ext rfl ht
      obtain ⟨cm, bm, k₁, k₂, -, f₁, f₂⟩ := (hspec (xs m) (hxs m)).2.2
      have iₘ := Icc_subset_interior_of_linkGen hint (hwin (xs m)) cm bm k₁ k₂ f₁ f₂
      have heq : cm.toSpaceTime (bm, ⟨-1 / 2, k₁⟩) =
          c''.toSpaceTime ((P m).1, ⟨-1 / 2, h₁⟩) :=
        f₁.trans (hrinv.symm.trans (congrArg c''.toSpaceTime hPm))
      have h := toSpaceTime_eq_of_eq hT cm c'' bm (P m).1 iₘ i'' hr heq hl
      exact h.symm.trans f₂
    have hlim2 : Tendsto (fun m => c''.toSpaceTime ((P m).1, ⟨-5 / 8, h₂⟩)) atTop
        (𝓝 (c''.toSpaceTime (b, ⟨-5 / 8, h₂⟩))) :=
      (c''.isOpenEmbedding_toSpaceTime.continuous.tendsto _).comp
        (((continuous_fst.tendsto _).comp hP).prodMk_nhds tendsto_const_nhds)
    rw [e₂] at hlim2
    have hind : IsInducing (fun y : windowSliceComponentGen R.flow
        (windowCentrePointGen c₀ q₀ hc₀d hc₀t) =>
          (((y : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) : R.flow.SpaceTime)) :=
      IsInducing.subtypeVal.comp
        (SliceManifold.isEmbedding_val.isInducing.comp IsInducing.subtypeVal)
    rw [hind.tendsto_nhds_iff]
    exact Tendsto.congr' hkey hlim2
  · intro q' hq' hy hcl
    have hsub : L '' {x | windowVecGen yS x = 0} ⊆ {q'' : c.Carrier | ∃ x :
        windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
          windowVecGen yS x = 0 ∧
            WindowFiberLinkGen c hq q'' (x : SliceManifold R.flow (-5 / 8) n)} := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hspec x hx).2.2⟩
    obtain ⟨x, hx, hlink⟩ := hback q' hq' hy (closure_mono hsub hcl)
    exact ⟨x, hx, link_uniqueGen hT hint (hwin x) (hspec x hx).2.2 hlink⟩

/-- **(α3b′-Gen) The compact fiber of the window component in dimension `n`**, unconditional:
`centredLimitWindowFiberCompactGen'_of_linkMap` with (β2a-Gen) `windowFiberLinkMapGen`. -/
theorem centredLimitWindowFiberCompactGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) :
    CentredLimitWindowFiberCompactStatementGen'.{u} E n :=
  centredLimitWindowFiberCompactGen'_of_linkMap (windowFiberLinkMapGen n)

end RicciFlow.Bamler.Structure
