/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueNearPreimageLocalInverse
import RicciFlow.Bamler.Structure.LimitRowGlueNearPreimageLocalGood
import RicciFlow.Bamler.Structure.LimitRowGlueNearPreimage
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionC0
import RicciFlow.Bamler.MetricFlow.RegularSliceDistance

/-! # Near same-time preimages: the local child, proved

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21(a) and Claim 9.21.1), gluing of the chartwise maps.

`limitRowGlueNearPreimageLocal` proves `LimitRowGlueNearPreimageLocalStatement E`. For large
`k`, every point of `K₁` is good (`LimitRowGlueLocalAtlas.NPGood`, by
`LimitRowGlueLocalAtlas.exists_nhds_eventually_npGood` and compactness) and `ψ^α_k` is injective
on same-time pairs of `K₂` (`eventually_injOn`). At a time `t` take `S = ψ^α_k((K₁)_t)`: compact,
since `ψ^α_k` is continuous along the slice at good points
(`LimitRowGlueLocalAtlas.continuousWithinAt_of_npGood`). About `w = ψ^α_k(x)` the generic
`exists_nhds_lipschitz_localInverse` gives an open `N` and a right inverse `G` of the chart slice
`f = ψ^α_k ∘ c(·, s)` with `d_{g'_s}(G w₁, G w₂) ≤ 2 d_{g_k}(w₁, w₂)`; a preimage `z₁` in `K₂` of
`w₁` is `c_s(G w₁)` by injectivity, `z₂ = c_s(G w₂)` is a preimage of `w₂` in `K₂`, and
`d_t(z₁, z₂) ≤ d_{g'_s}(G w₁, G w₂)` (`RegularChart.edist_slice_le_riemannianEDistOf`).

Closed corollaries: `limitRowGlueNearPreimage` (via `limitRowGlueNearPreimage_of_local`) and
`limitRowGlueTransitionC0` (via `limitRowGlueTransitionC0_of_children` and
`limitRowStarSliceBall`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Function
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Manifold.ParamLocalInverse
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Atlas

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
  {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
  {κ : ℕ → ℕ}

/-- **Continuity along the slice at good points.** At a good point `x = c(p, s)`, the local map
is continuous at `x` within the slice of `x`: there it reads `c(y, s) ↦ f(y)` with `f`
continuous near `p`, and `c` is an open embedding. -/
theorem LimitRowGlueLocalAtlas.continuousWithinAt_of_npGood
    (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ) (α : A.ι)
    {K₂ : Set R.flow.SpaceTime} {k : ℕ} {x : R.flow.SpaceTime} (hx : A.NPGood α K₂ k x) :
    ContinuousWithinAt (A.map α k) {x' : R.flow.SpaceTime | (x'.time : ℝ) = x.time} x := by
  obtain ⟨c, s, p, V, rfl, hVo, hpV, -, -, hsm, -⟩ := hx
  have hrange : range c.toSpaceTime ∈
      𝓝[{x' : R.flow.SpaceTime | (x'.time : ℝ) = (c.toSpaceTime (p, s)).time}]
        (c.toSpaceTime (p, s)) :=
    mem_nhdsWithin_of_mem_nhds (c.isOpen_range_toSpaceTime.mem_nhds ⟨(p, s), rfl⟩)
  unfold ContinuousWithinAt
  rw [← nhdsWithin_inter_of_mem' hrange, ← image_preimage_eq_inter_range,
    ← c.isOpenEmbedding_toSpaceTime.isEmbedding.map_nhdsWithin_eq, tendsto_map'_iff]
  have hfc : ContinuousAt (fun y => A.map α k (c.toSpaceTime (y, s))) p :=
    hsm.continuousOn.continuousAt (hVo.mem_nhds hpV)
  refine (hfc.tendsto.comp
    (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  obtain ⟨y, s'⟩ := q
  have hs' : s' = s := Subtype.ext hq
  subst hs'
  rfl

/-- **Local `2`-Lipschitz preimages at good points.** At a good point `x = c(p, s)`, with the
local map injective on same-time pairs of `K₂`, the generic local inverse
`exists_nhds_lipschitz_localInverse` of the chart slice gives the neighbourhood `N` of
`LimitRowGlueNearPreimageLocalStatement`. -/
theorem LimitRowGlueLocalAtlas.exists_nhds_of_npGood
    (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ) (α : A.ι)
    {K₂ : Set R.flow.SpaceTime} {k : ℕ} {x : R.flow.SpaceTime} (hx : A.NPGood α K₂ k x)
    (hinj : ∀ x ∈ K₂, ∀ y ∈ K₂, (x.time : ℝ) = y.time → A.map α k x = A.map α k y → x = y) :
    ∃ N : Set (Z (φ (κ k))).M, IsOpen N ∧ A.map α k x ∈ N ∧
      ∀ w₁ ∈ N, ∀ w₂ ∈ N, ∀ z₁ : R.flow.Slice x.time,
        (⟨x.time, z₁⟩ : R.flow.SpaceTime) ∈ K₂ → A.map α k ⟨x.time, z₁⟩ = w₁ →
        ∃ z₂ : R.flow.Slice x.time, (⟨x.time, z₂⟩ : R.flow.SpaceTime) ∈ K₂ ∧
          A.map α k ⟨x.time, z₂⟩ = w₂ ∧
          edist z₁ z₂ ≤ 2 * riemannianEDistOf (I := 𝓘(ℝ, E))
            ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + x.time)) w₁ w₂ := by
  obtain ⟨c, s, p, V, rfl, hVo, hpV, hcd, hVK, hsm, hb⟩ := hx
  obtain ⟨N, hNo, hpN, G, hG, hGL⟩ := exists_nhds_lipschitz_localInverse (c.metric s)
    ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s)) hcd hVo hsm hb hpV
  refine ⟨N, hNo, hpN, fun w₁ h₁ w₂ h₂ z₁ hz₁ hzw => ?_⟩
  obtain ⟨hG₁V, hG₁⟩ := hG w₁ h₁
  obtain ⟨hG₂V, hG₂⟩ := hG w₂ h₂
  have heq : (⟨(c.toSpaceTime (p, s)).time, z₁⟩ : R.flow.SpaceTime) =
      c.toSpaceTime (G w₁, s) :=
    hinj _ hz₁ _ (hVK _ hG₁V) rfl (hzw.trans hG₁.symm)
  have hz : c.slice s (G w₁) = z₁ := (c.eq_slice_of_toSpaceTime_eq (t := s) heq.symm).2
  refine ⟨c.slice s (G w₂), hVK _ hG₂V, hG₂, ?_⟩
  rw [← hz]
  exact (c.edist_slice_le_riemannianEDistOf s (G w₁) (G w₂)).trans (hGL w₁ h₁ w₂ h₂)

end Atlas

/-- **Near same-time preimages: the local child** (`LimitRowGlueNearPreimageLocalStatement E`).
See the module docstring. -/
theorem limitRowGlueNearPreimageLocal : LimitRowGlueNearPreimageLocalStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A α K₁ K₂ hK₁ hK₂ hK₁K₂ hK₂W
  have hR : R.times = Iic 0 := hZ.2.1
  have hSR := limitRowStar_subset_regularPart hR hS hI hIn hcompat
  have hdim : ∀ (c : R.flow.RegularChart) (p : c.Carrier × c.times),
      c.toSpaceTime p ∈ limitRowStar Z φ R C M a hI hIn hcompat →
        c.dim = Module.finrank ℝ E := fun c p hp =>
    limitRowStarDim (E := E) Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat c p hp
  filter_upwards [eventually_forall_mem_of_forall_nhds hK₁
      (A.exists_nhds_eventually_npGood α hK₂ hK₁K₂ hK₂W hSR hdim
        regularChartMetricCoordContinuous),
    A.eventually_injOn α K₂ hK₂ hK₂W] with k hgood hinj t
  set T : Set R.flow.SpaceTime := K₁ ∩ {x | (x.time : ℝ) = t} with hT
  have hTc : IsCompact T :=
    hK₁.inter_right (isClosed_eq R.flow.continuous_time continuous_const)
  refine ⟨A.map α k '' T, hTc.image_of_continuousOn fun x hx => ?_,
    fun z hz => ⟨_, ⟨hz, rfl⟩, rfl⟩, ?_⟩
  · have h := A.continuousWithinAt_of_npGood α (hgood x hx.1)
    exact h.mono fun x' hx' => hx'.2.trans hx.2.symm
  · rintro _ ⟨x, ⟨hx, hxt⟩, rfl⟩
    obtain rfl : x.time = t := Subtype.ext hxt
    exact A.exists_nhds_of_npGood α (hgood x hx) hinj

/-- **Near same-time preimages** (`LimitRowGlueNearPreimageStatement E`), closed:
`limitRowGlueNearPreimage_of_local` over `limitRowGlueNearPreimageLocal`. -/
theorem limitRowGlueNearPreimage : LimitRowGlueNearPreimageStatement.{u} E :=
  limitRowGlueNearPreimage_of_local limitRowGlueNearPreimageLocal

/-- **The `C⁰` transitions of a local atlas** (`LimitRowGlueTransitionC0Statement E`), closed:
`limitRowGlueTransitionC0_of_children` over `limitRowStarSliceBall` and
`limitRowGlueNearPreimage`. -/
theorem limitRowGlueTransitionC0 : LimitRowGlueTransitionC0Statement.{u} E :=
  limitRowGlueTransitionC0_of_children limitRowStarSliceBall limitRowGlueNearPreimage

end RicciFlow.Bamler.Structure
