/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCore
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionC0Piece
import RicciFlow.Bamler.Structure.LimitRowStarSliceBallPiece

/-! # Slice balls about compacta of `ℛ*`

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31).

`limitRowStarSliceBall` proves `LimitRowStarSliceBallStatement E`. A compact `K` inside an open
`U ⊆ ℛ*` is covered by finitely many compact chart boxes inside `U` (as in
`limitRowStarTopology`), whose union is `K'`; the uniform same-time radius comes from
`Bamler.MetricFlow.exists_sliceBall_subset_of_isCompact` applied to `K ⊆ interior K'`, since
on the time domain `Iic 0` every parabolic ball is admissible.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Slice balls about compacta of `ℛ*`** (`LimitRowStarSliceBallStatement E`). Every point of
an open `U ⊆ ℛ*` has a compact neighbourhood inside `U`, the image of a compact regular-chart
box; finitely many cover `K`, and their union `K'` is a compact neighbourhood of `K` inside `U`.
Since all parabolic balls on `Iic 0` are admissible, the open `interior K' ⊇ K` contains the
same-time `d_t`-balls of a uniform radius about the points of `K`. -/
theorem limitRowStarSliceBall : LimitRowStarSliceBallStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat K U hK hU hKU hUS
  have hR : R.times = Iic 0 := hZ.2.1
  have hSR : limitRowStar Z φ R C M a hI hIn hcompat ⊆ R.flow.regularPart :=
    limitRowStar_subset_regularPart hR hS hI hIn hcompat
  have h0 : ∀ s ∈ R.times, s ≤ 0 := by rw [hR]; exact fun s hs => hs
  have h1 : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := by rw [hR]; exact fun s hs => hs
  have hadm : ∀ (x : R.flow.SpaceTime) (r : ℝ≥0), (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times :=
    fun x r => h1 _ ((sub_le_self _ (NNReal.coe_nonneg _)).trans (h0 _ x.time.2))
  have hloc : ∀ y ∈ U, ∃ Q : Set R.flow.SpaceTime, IsCompact Q ∧ Q ⊆ U ∧ Q ∈ 𝓝 y := by
    intro y hy
    obtain ⟨c, hct, ⟨p, t⟩, hq⟩ := hSR (hUS hy)
    have htime : (t : ℝ) = (y.time : ℝ) := by rw [← hq]; rfl
    have ht0 : (t : ℝ) < 0 := htime ▸ (hUS hy).1.2
    have hctn : c.times ∈ 𝓝 (t : ℝ) := by
      have hI0 : R.times ∈ 𝓝 (t : ℝ) :=
        mem_of_superset (Iic_mem_nhds ht0) fun z hz => by rw [hR]; exact hz
      rw [htime] at hI0 ⊢
      rwa [nhdsWithin_eq_nhds.2 hI0] at hct
    have hpre : c.toSpaceTime ⁻¹' U ∈ 𝓝 (p, t) :=
      c.isOpenEmbedding_toSpaceTime.continuous.continuousAt.preimage_mem_nhds
        (by rw [hq]; exact hU.mem_nhds hy)
    obtain ⟨u', hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hpre
    obtain ⟨u'', hu', hu'v⟩ := (mem_nhds_subtype _ _ _).1 hv
    obtain ⟨δ, hδ, hδu⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hu' hctn)
    have : LocallyCompactSpace c.Carrier :=
      Manifold.locallyCompact_of_finiteDimensional (𝓡 c.dim)
    obtain ⟨Kc, hKn, hKu, hKc⟩ := local_compact_nhds hu
    set Tc : Set c.times := Subtype.val ⁻¹' Metric.closedBall (t : ℝ) δ with hTcdef
    have hTc : IsCompact Tc := by
      rw [Subtype.isCompact_iff, hTcdef, Subtype.image_preimage_coe,
        inter_eq_right.2 fun z hz => (hδu hz).2]
      exact isCompact_closedBall _ _
    have hTn : Tc ∈ 𝓝 t := continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Metric.closedBall_mem_nhds _ hδ)
    refine ⟨c.toSpaceTime '' (Kc ×ˢ Tc),
      (hKc.prod hTc).image c.isOpenEmbedding_toSpaceTime.continuous, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact huv ⟨hKu hz.1, hu'v (hδu hz.2).1⟩
    · rw [← hq]
      exact c.isOpenEmbedding_toSpaceTime.isOpenMap.image_mem_nhds (prod_mem_nhds hKn hTn)
  choose! Q hQc hQU hQn using hloc
  obtain ⟨s, hsK, hKs⟩ := hK.elim_nhds_subcover (fun y => interior (Q y))
    fun y hy => interior_mem_nhds.2 (hQn y (hKU hy))
  have hK'c : IsCompact (⋃ y ∈ s, Q y) :=
    s.isCompact_biUnion fun y hy => hQc y (hKU (hsK y hy))
  have hKint : K ⊆ interior (⋃ y ∈ s, Q y) :=
    hKs.trans (iUnion₂_subset fun y hy =>
      interior_mono fun z hz => mem_iUnion₂.2 ⟨y, hy, hz⟩)
  have hK'U : (⋃ y ∈ s, Q y) ⊆ U := iUnion₂_subset fun y hy => hQU y (hKU (hsK y hy))
  obtain ⟨ε, hε, hball⟩ :=
    R.flow.exists_sliceBall_subset_of_isCompact hadm hK isOpen_interior hKint
  exact ⟨_, hK'c, hKint, hK'U, ε, hε, fun x hx w hw => interior_subset (hball x hx w hw)⟩

end RicciFlow.Bamler.Structure
