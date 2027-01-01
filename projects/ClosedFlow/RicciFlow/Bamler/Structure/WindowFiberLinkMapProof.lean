/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberCompactChildren
import RicciFlow.Bamler.Spacetime.RegularPartUnconditional
import DifferentialGeometry.Geometry.Metric.ConnectedComponentDistance
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness

/-! # Child (β2a): the link map of the fiber

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7140–7143 (the flow-out of the level set); Bamler II, `synthflow31-arxiv-2.tex`, Theorem 9.12
(Claim 9.12.1) and 9.24 (worldlines of the regular part). Proof of the frozen
`WindowFiberLinkMapStatement` (`CentredLimitWindowFiberCompactChildren.lean`).

## Proof

* **Interior times.** If `c₁(b₁, t) = c₂(b₂, t)` and `t` is an interior time of `c₂`, it is an
  interior time of `c₁`: the worldline `s ↦ c₂(b₂, s)` stays in the open image of `c₁` for `s`
  near `t`. Hence a link chart of a window point has `[-5/8, -1/2]` in the interior of its times
  (window charts at `-5/8`, the chart `c` at `-1/2`).
* **Uniqueness of worldlines.** On `[α, β]` interior to both chart intervals, the set of times
  where `c₁(b₁, ·)` and `c₂(b₂, ·)` agree is closed (the regular part is Hausdorff) and open
  (slice transitions are time independent, `IsHConcentrated.transitionsTimeIndependent`), so it
  is everything once nonempty.
* `F` is a choice from the forward clause. Links are unique, so the closure clause gives the
  last item; reflection reads `F xₙ → F x` in the open image of the link chart of `x` and
  carries it back to `-5/8` along worldlines. A connected component of a manifold has finite
  Riemannian distances.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry TopologicalSpace Topology
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.Bamler.Structure
namespace WindowFiberLinkMapProof

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- A time shared by two charts at a common point, interior for one chart, is interior for the
other. -/
theorem mem_interior_of_toSpaceTime_eq (c₁ c₂ : F.RegularChart) (b₁ : c₁.Carrier)
    (b₂ : c₂.Carrier) {t : ℝ} (h₁ : t ∈ c₁.times) (h₂ : t ∈ c₂.times)
    (heq : c₁.toSpaceTime (b₁, ⟨t, h₁⟩) = c₂.toSpaceTime (b₂, ⟨t, h₂⟩))
    (ht : t ∈ interior c₂.times) : t ∈ interior c₁.times := by
  have hcont : Continuous fun s : c₂.times => c₂.toSpaceTime (b₂, s) :=
    c₂.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_const.prodMk continuous_id)
  have hmem : (⟨t, h₂⟩ : c₂.times) ∈
      (fun s : c₂.times => c₂.toSpaceTime (b₂, s)) ⁻¹' range c₁.toSpaceTime :=
    ⟨(b₁, ⟨t, h₁⟩), heq⟩
  obtain ⟨u, hu, hsub⟩ := (mem_nhds_subtype _ _ _).1
    ((c₁.isOpen_range_toSpaceTime.preimage hcont).mem_nhds hmem)
  rw [mem_interior_iff_mem_nhds] at ht ⊢
  filter_upwards [hu, ht] with s hsu hs
  obtain ⟨p, hp⟩ := hsub (show (⟨s, hs⟩ : c₂.times) ∈ Subtype.val ⁻¹' u from hsu)
  have htime := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hp
  simp only [RegularChart.toSpaceTime_time] at htime
  rw [← htime]
  exact p.2.2

/-- **Uniqueness of worldlines** on a time interval interior to two charts. -/
theorem toSpaceTime_eq_of_eq (hT : F.TransitionsTimeIndependent) (c₁ c₂ : F.RegularChart)
    (b₁ : c₁.Carrier) (b₂ : c₂.Carrier) {α β : ℝ}
    (h₁ : Icc α β ⊆ interior c₁.times) (h₂ : Icc α β ⊆ interior c₂.times) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc α β)
    (heq : c₁.toSpaceTime (b₁, ⟨t₀, interior_subset (h₁ ht₀)⟩) =
      c₂.toSpaceTime (b₂, ⟨t₀, interior_subset (h₂ ht₀)⟩))
    {s : ℝ} (hs : s ∈ Icc α β) :
    c₁.toSpaceTime (b₁, ⟨s, interior_subset (h₁ hs)⟩) =
      c₂.toSpaceTime (b₂, ⟨s, interior_subset (h₂ hs)⟩) := by
  have hop : ∀ (c : F.RegularChart) {σ : ℝ}, σ ∈ interior c.times → c.times ∈ 𝓝[I] σ :=
    fun c σ h => mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h)
  have : ConnectedSpace (Icc α β) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc (ht₀.1.trans ht₀.2))
  let f₁ : Icc α β → F.regularPart := fun σ =>
    ⟨c₁.toSpaceTime (b₁, ⟨σ, interior_subset (h₁ σ.2)⟩),
      c₁.isRegularPoint _ (hop c₁ (h₁ σ.2))⟩
  let f₂ : Icc α β → F.regularPart := fun σ =>
    ⟨c₂.toSpaceTime (b₂, ⟨σ, interior_subset (h₂ σ.2)⟩),
      c₂.isRegularPoint _ (hop c₂ (h₂ σ.2))⟩
  have hf₁ : Continuous f₁ := (c₁.isOpenEmbedding_toSpaceTime.continuous.comp
    (continuous_const.prodMk (continuous_subtype_val.subtype_mk
      fun σ : Icc α β => interior_subset (h₁ σ.2)))).subtype_mk
      fun σ => c₁.isRegularPoint _ (hop c₁ (h₁ σ.2))
  have hf₂ : Continuous f₂ := (c₂.isOpenEmbedding_toSpaceTime.continuous.comp
    (continuous_const.prodMk (continuous_subtype_val.subtype_mk
      fun σ : Icc α β => interior_subset (h₂ σ.2)))).subtype_mk
      fun σ => c₂.isRegularPoint _ (hop c₂ (h₂ σ.2))
  let A : Set (Icc α β) := {σ | f₁ σ = f₂ σ}
  have hA : IsClopen A := by
    refine ⟨isClosed_eq hf₁ hf₂, isOpen_iff_mem_nhds.2 fun σ hσ => ?_⟩
    have hσ' : c₁.toSpaceTime (b₁, ⟨σ, interior_subset (h₁ σ.2)⟩) =
        c₂.toSpaceTime (b₂, ⟨σ, interior_subset (h₂ σ.2)⟩) := congrArg Subtype.val hσ
    obtain ⟨χ, U, hU, J, hJ, hχ⟩ :=
      hT c₁ c₂ b₁ b₂ σ ⟨interior_subset (h₁ σ.2), hop c₁ (h₁ σ.2)⟩
        ⟨interior_subset (h₂ σ.2), hop c₂ (h₂ σ.2)⟩ hσ'
    have hb := hχ b₁ (mem_of_mem_nhds hU)
    have hσJ : (σ : ℝ) ∈ J :=
      mem_of_mem_nhdsWithin (c₁.times_subset (interior_subset (h₁ σ.2))) hJ
    have hχb : χ b₁ = b₂ := by
      have h := (hb σ (interior_subset (h₁ σ.2)) (interior_subset (h₂ σ.2)) hσJ).symm.trans hσ'
      exact congrArg Prod.fst (c₂.injective_toSpaceTime h)
    have hJ' : J ∈ 𝓝[Icc α β] (σ : ℝ) :=
      nhdsWithin_mono _ (fun τ hτ => c₁.times_subset (interior_subset (h₁ hτ))) hJ
    filter_upwards [preimage_coe_mem_nhds_subtype.2 hJ'] with τ hτ
    apply Subtype.ext
    have h := hb τ (interior_subset (h₁ τ.2)) (interior_subset (h₂ τ.2)) hτ
    rw [hχb] at h
    exact h
  have huniv : A = univ := hA.eq_univ ⟨⟨t₀, ht₀⟩, Subtype.ext heq⟩
  have hmem : (⟨s, hs⟩ : Icc α β) ∈ A := by
    rw [huniv]
    exact mem_univ _
  exact congrArg Subtype.val hmem

/-- A link chart of a window point has `[-5/8, -1/2]` in the interior of its times. -/
theorem Icc_subset_interior_of_link {c : F.RegularChart} {hq : (-1 / 2 : ℝ) ∈ c.times}
    (hint : (-1 / 2 : ℝ) ∈ interior c.times) {q' : c.Carrier}
    {x : SliceManifold F (-5 / 8) 4} (hx : x ∈ windowSlicePoints F) (c' : F.RegularChart)
    (b : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times) (h₂ : (-5 / 8 : ℝ) ∈ c'.times)
    (e₁ : c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩))
    (e₂ : c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩) = ((x : F.regularPart) : F.SpaceTime)) :
    Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ interior c'.times := by
  obtain ⟨c₃, b₃, h₃, hJ, e₃⟩ := hx
  have i₁ := mem_interior_of_toSpaceTime_eq c' c b q' h₁ hq e₁ hint
  have i₂ := mem_interior_of_toSpaceTime_eq c' c₃ b b₃ h₂ h₃ (e₂.trans e₃.symm)
    (isOpen_Ioo.subset_interior_iff.2 hJ ⟨by norm_num, by norm_num⟩)
  exact c'.ordConnected_times.interior.out i₂ i₁

/-- **Links are unique**: a window point is linked to at most one point of `c` at `-1/2`. -/
theorem link_unique (hT : F.TransitionsTimeIndependent) {c : F.RegularChart}
    {hq : (-1 / 2 : ℝ) ∈ c.times} (hint : (-1 / 2 : ℝ) ∈ interior c.times)
    {x : SliceManifold F (-5 / 8) 4} (hx : x ∈ windowSlicePoints F) {q₁ q₂ : c.Carrier}
    (hl₁ : WindowFiberLink c hq q₁ x) (hl₂ : WindowFiberLink c hq q₂ x) : q₁ = q₂ := by
  obtain ⟨c₁, b₁, k₁, l₁, -, e₁, f₁⟩ := hl₁
  obtain ⟨c₂, b₂, k₂, l₂, -, e₂, f₂⟩ := hl₂
  have i₁ := Icc_subset_interior_of_link hint hx c₁ b₁ k₁ l₁ e₁ f₁
  have i₂ := Icc_subset_interior_of_link hint hx c₂ b₂ k₂ l₂ e₂ f₂
  have hl : (-5 / 8 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨le_rfl, by norm_num⟩
  have hr : (-1 / 2 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨by norm_num, le_rfl⟩
  have h := toSpaceTime_eq_of_eq hT c₁ c₂ b₁ b₂ i₁ i₂ hl (f₁.trans f₂.symm) hr
  have h' := e₁.symm.trans (h.trans e₂)
  exact congrArg Prod.fst (c.injective_toSpaceTime h')

/-- Points of the connected component of `q` are at finite Riemannian distance from `q`. -/
theorem edist_ne_top_of_mem_connectedComponent (c : F.RegularChart) (s : ℝ) {q y : c.Carrier}
    (hy : y ∈ connectedComponent q) : riemannianEDistOf (c.metric s) q y ≠ ⊤ := by
  have := connectedComponentOpen_connectedSpace (I := 𝓡 c.dim) q
  have h := riemannianEDistOf_ne_top
    ((c.metric s).restrictOpen (connectedComponentOpen (I := 𝓡 c.dim) q))
    ⟨q, mem_connectedComponent⟩ ⟨y, hy⟩
  rwa [Geometry.Metric.edistOf_restrictOpen_connCompOpen] at h

end WindowFiberLinkMapProof

open WindowFiberLinkMapProof

/-- **(β2a) The link map of the fiber** (Bamler III lines 7140–7143; Bamler II 9.12, 9.24). -/
theorem windowFiberLinkMap : WindowFiberLinkMapStatement.{u} := by
  intro R H hH c₀ q₀ hc₀d hc₀t c q hq yinf _ hint yS _ hfwd hback
  classical
  have hT := hH.transitionsTimeIndependent
  have hwin : ∀ x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
      (x : SliceManifold R.flow (-5 / 8) 4) ∈ windowSlicePoints R.flow :=
    fun x => windowSliceComponent_subset _ _ x.2
  let L : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) → c.Carrier :=
    fun x => if hx : windowVec yS x = 0 then (hfwd x hx).choose else q
  have hspec : ∀ x, windowVec yS x = 0 → L x ∈ connectedComponent q ∧
      (∀ a, yinf a (L x) = 0) ∧
      WindowFiberLink c hq (L x) (x : SliceManifold R.flow (-5 / 8) 4) := by
    intro x hx
    have hL : L x = (hfwd x hx).choose := dite_eq_left hx
    rw [hL]
    exact (hfwd x hx).choose_spec
  refine ⟨L, fun x hx => ⟨(hspec x hx).1, (hspec x hx).2.1, (hspec x hx).2.2,
    edist_ne_top_of_mem_connectedComponent c _ (hspec x hx).1⟩, ?_, ?_⟩
  · intro xs x hxs hx hlim
    obtain ⟨c'', b, h₁, h₂, -, e₁, e₂⟩ := (hspec x hx).2.2
    have i'' := Icc_subset_interior_of_link hint (hwin x) c'' b h₁ h₂ e₁ e₂
    have : Nonempty (c''.Carrier × c''.times) := ⟨(b, ⟨-1 / 2, h₁⟩)⟩
    let G : c.Carrier → R.flow.SpaceTime := fun y => c.toSpaceTime (y, ⟨-1 / 2, hq⟩)
    have hG : Continuous G :=
      c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
    have hGlim : Tendsto (fun n => G (L (xs n))) atTop (𝓝 (G (L x))) :=
      (hG.tendsto _).comp hlim
    have hz : G (L x) ∈ range c''.toSpaceTime := ⟨_, e₁⟩
    let e := c''.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph c''.toSpaceTime
    let P : ℕ → c''.Carrier × c''.times := fun n => e.symm (G (L (xs n)))
    have h0 : e.symm (G (L x)) = (b, ⟨-1 / 2, h₁⟩) := by
      change e.symm (c.toSpaceTime (L x, ⟨-1 / 2, hq⟩)) = _
      rw [← e₁]
      exact IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _
    have hP : Tendsto P atTop (𝓝 (b, ⟨-1 / 2, h₁⟩)) := by
      rw [← h0]
      exact (e.continuousAt_symm
        (by rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hz)).tendsto.comp hGlim
    have hev : ∀ᶠ n in atTop, G (L (xs n)) ∈ range c''.toSpaceTime :=
      hGlim.eventually (c''.isOpen_range_toSpaceTime.mem_nhds hz)
    have hl : (-5 / 8 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨le_rfl, by norm_num⟩
    have hr : (-1 / 2 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨by norm_num, le_rfl⟩
    have hkey : ∀ᶠ n in atTop,
        c''.toSpaceTime ((P n).1, ⟨-5 / 8, h₂⟩) =
          (((xs n : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) :
            R.flow.SpaceTime) := by
      filter_upwards [hev] with n hn
      have hrinv : c''.toSpaceTime (P n) = G (L (xs n)) :=
        IsOpenEmbedding.toOpenPartialHomeomorph_right_inv _ _ hn
      have ht : (P n).2 = ⟨-1 / 2, h₁⟩ := by
        apply Subtype.ext
        have h := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hrinv
        simpa [G] using h
      have hPn : P n = ((P n).1, ⟨-1 / 2, h₁⟩) := Prod.ext rfl ht
      obtain ⟨cn, bn, k₁, k₂, -, f₁, f₂⟩ := (hspec (xs n) (hxs n)).2.2
      have iₙ := Icc_subset_interior_of_link hint (hwin (xs n)) cn bn k₁ k₂ f₁ f₂
      have heq : cn.toSpaceTime (bn, ⟨-1 / 2, k₁⟩) =
          c''.toSpaceTime ((P n).1, ⟨-1 / 2, h₁⟩) :=
        f₁.trans (hrinv.symm.trans (congrArg c''.toSpaceTime hPn))
      have h := toSpaceTime_eq_of_eq hT cn c'' bn (P n).1 iₙ i'' hr heq hl
      exact h.symm.trans f₂
    have hlim2 : Tendsto (fun n => c''.toSpaceTime ((P n).1, ⟨-5 / 8, h₂⟩)) atTop
        (𝓝 (c''.toSpaceTime (b, ⟨-5 / 8, h₂⟩))) :=
      (c''.isOpenEmbedding_toSpaceTime.continuous.tendsto _).comp
        (((continuous_fst.tendsto _).comp hP).prodMk_nhds tendsto_const_nhds)
    rw [e₂] at hlim2
    have hind : IsInducing (fun y : windowSliceComponent R.flow
        (windowCentrePoint c₀ q₀ hc₀d hc₀t) =>
          (((y : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) : R.flow.SpaceTime)) :=
      IsInducing.subtypeVal.comp
        (SliceManifold.isEmbedding_val.isInducing.comp IsInducing.subtypeVal)
    rw [hind.tendsto_nhds_iff]
    exact Tendsto.congr' hkey hlim2
  · intro q' hq' hy hcl
    have hsub : L '' {x | windowVec yS x = 0} ⊆ {q'' : c.Carrier | ∃ x : windowSliceComponent
        R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t), windowVec yS x = 0 ∧
          WindowFiberLink c hq q'' (x : SliceManifold R.flow (-5 / 8) 4)} := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hspec x hx).2.2⟩
    obtain ⟨x, hx, hlink⟩ := hback q' hq' hy (closure_mono hsub hcl)
    exact ⟨x, hx, link_unique hT hint (hwin x) (hspec x hx).2.2 hlink⟩

end RicciFlow.Bamler.Structure
