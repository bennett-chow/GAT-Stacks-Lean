/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartCompactMass
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Disjoint compact chart images stay disjoint at a retained slice time -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.SmoothConvergence
universe u v
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A}

/-- If two compact chart images in the limit are disjoint, so are their actual
images in the physical stages of every subsequence retaining this time. -/
theorem eventually_disjoint_chart_images {K K' : ConvergenceChart P C J}
    (hK : TimewiseTendsto K) (hK' : TimewiseTendsto K') {ρ : ℕ → ℕ} (hρ : StrictMono ρ)
    {t : ℝ} (ht : t ∈ K.lim.times) (ht' : t ∈ K'.lim.times)
    (hacc : IsLeftAccumulationTime (P none).times t)
    (hc : MetricFlowPair.ConvergesWithinOnCompacts (fun o => P (o.map ρ))
      (C.reindex (Option.map ρ)) (J ∪ {t})) (hm : ∀ tm, IsGreatest (I none) tm → t < tm)
    {L : Set K.lim.Carrier} (hL : IsCompact L) {D : Set K'.lim.Carrier} (hD : IsCompact D)
    (hd : Disjoint (K.lim.slice ⟨t, ht⟩ '' L) (K'.lim.slice ⟨t, ht'⟩ '' D)) :
    ∀ᶠ n in atTop, ∃ (hn : t ∈ (K.chart (ρ n)).times) (hn' : t ∈ (K'.chart (ρ n)).times),
      Disjoint ((K.chart (ρ n)).slice ⟨t,hn⟩ '' (K.toCarrier (ρ n) '' L))
        ((K'.chart (ρ n)).slice ⟨t,hn'⟩ '' (K'.toCarrier (ρ n) '' D)) := by
  have h₁ := hL.image (K.lim.isOpenEmbedding_slice_of_leftAccumulation ⟨t, ht⟩ hacc).continuous
  have h₂ := hD.image (K'.lim.isOpenEmbedding_slice_of_leftAccumulation ⟨t, ht'⟩ hacc).continuous
  obtain ⟨r,hr,hsep⟩ := Metric.exists_pos_forall_lt_edist h₁ h₂.isClosed hd
  have hpos : 0 < (r : ℝ) / 2 := by positivity
  filter_upwards [hρ.tendsto_atTop.eventually K.eventually_embedding,
    hρ.tendsto_atTop.eventually K'.eventually_embedding,
    hK ρ hρ t ht hc hm L hL _ hpos,hK' ρ hρ t ht' hc hm D hD _ hpos] with n he he' ha hb
  refine ⟨he.1 ht,he'.1 ht',disjoint_left.mpr ?_⟩
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ ⟨_,⟨y,hy,rfl⟩,hxy⟩
  obtain ⟨hn,hcn,hx'⟩ := ha x hx
  obtain ⟨hn',hcn',hy'⟩ := hb y hy
  have hsep' := hsep _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
  have hd' := (C.isometry_embedding none ⟨t,hcn.2⟩).edist_eq
    (K.lim.slice ⟨t, ht⟩ x) (K'.lim.slice ⟨t, ht'⟩ y)
  rw [← hd'] at hsep'
  rw [hxy] at hy'
  rw [edist_comm] at hx'
  have hlt := (edist_triangle _ _ _).trans_lt (ENNReal.add_lt_add hx' hy')
  have heq : ENNReal.ofReal ((r : ℝ) / 2) + ENNReal.ofReal ((r : ℝ) / 2) = r := by
    rw [← ENNReal.ofReal_add hpos.le hpos.le,add_halves,ENNReal.ofReal_coe_nnreal]
  exact (not_lt_of_gt hsep') (hlt.trans_eq heq)

end Bamler.MetricFlow.SmoothConvergence
