/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueMaps
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDomainBounded
import RicciFlow.Bamler.MetricFlow.RestrictionTopology

/-! # `ℛ*` is open, and the locally uniform density convergence

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, first
assertion: `ℛ*` is open) and the density line of Theorem 9.31.

* `isOpen_limitRowStar`: `ℛ*` (`limitRowStar`) is open in the space-time of `R`. The window
  `ℛ*` is open (`a1_open_of_export` with Air's `lemma923_chart_uniform_bounded`), and the window
  space-time is the open time slab `(a, 0)` of `R` with its subspace topology
  (`restrictSpaceTimeHomeomorph`).
* `limitRowGlueDensityTendsto`: the child `LimitRowGlueDensityTendstoStatement E`. Every point
  of a compact `K ⊆ ℛ*` has a regular chart with its time interior to the chart times; a closed
  coordinate ball inside `lrstChartRegion₀ c c' ℛ*` is compact, and `density_joint` at order `0`
  is uniform convergence there; finitely many chart neighbourhoods cover `K`.
* `limitRowSpacetimeGlueMaps_of_core`: `LimitRowSpacetimeGlueMapsStatement E` over the three
  remaining children (gluing core, radius floor, kernel floor).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`ℛ*` is open** in the space-time of `R` (Theorem 9.31, first assertion). -/
theorem isOpen_limitRowStar [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hR : R.times = Iic 0) {a : ℝ} {M : ℕ}
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) :
    IsOpen (limitRowStar Z φ R C M a hI hIn hcompat) := by
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hexp := lemma923_chart_uniform_bounded hS hI hIn hcompat
  have hSo := (a1_open_of_export hS hI hIn hcompat hexp (fun x _ => by
    obtain ⟨⟨h0, ha, hb⟩, -⟩ := x.time.2
    exact ⟨(x.time : ℝ) / 2, ⟨show (x.time : ℝ) / 2 ≤ 0 by linarith, by linarith, by linarith⟩,
      by linarith⟩)).1
  set J : Set ℝ := (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times with hJdef
  have hJ : ∀ t : J, IsLeftAccumulationTime J t := by
    intro t
    have hJc : J.OrdConnected :=
      (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJc t ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  set e := R.flow.restrictSpaceTimeHomeomorph (inter_subset_right : J ⊆ R.times) hJ
  have hO : IsOpen {x : R.flow.SpaceTime | (x.time : ℝ) ∈ J} := by
    have he : {x : R.flow.SpaceTime | (x.time : ℝ) ∈ J} =
        (fun x : R.flow.SpaceTime => (x.time : ℝ)) ⁻¹' Ioo a 0 := by
      ext x
      exact ⟨fun h => h.1.2, fun h => ⟨⟨(show (x.time : ℝ) < 0 from h.2).le, h⟩, x.time.2⟩⟩
    rw [he]
    exact isOpen_Ioo.preimage R.flow.continuous_time
  have hset : limitRowStar Z φ R C M a hI hIn hcompat =
      Subtype.val '' (e.symm ⁻¹' smoothSet (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) hI hIn hcompat) := by
    ext x
    constructor
    · rintro ⟨hsw, hx⟩
      exact ⟨⟨x, ⟨⟨hsw.2.le, hsw⟩, x.time.2⟩⟩, hx, rfl⟩
    · rintro ⟨⟨y, hy⟩, hys, rfl⟩
      exact ⟨hy.1.2, hys⟩
  rw [hset]
  exact hO.isOpenEmbedding_subtypeVal.isOpenMap _ (hSo.preimage e.symm.continuous)

/-- **The locally uniform density convergence from the joint one** (the child
`LimitRowGlueDensityTendstoStatement E`). -/
theorem limitRowGlueDensityTendsto : LimitRowGlueDensityTendstoStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ G K hK hKs ε hε
  have hR : R.times = Iic 0 := hZ.2.1
  set S := limitRowStar Z φ R C M a hI hIn hcompat with hSdef
  have hSo : IsOpen S := isOpen_limitRowStar hR hS hI hIn hcompat
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hloc : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∃ k0 : ℕ, ∀ k, k0 ≤ k → ∀ y ∈ U,
      |(Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T (G.map k y)
          ((Z (φ (κ k))).T + (y.time : ℝ)) - limitRowStarDensity R hR y| < ε := by
    intro x hx
    have hxS : x ∈ S := hKs hx
    obtain ⟨hsw, -⟩ := id hxS
    obtain ⟨c, hcn, ⟨y0, s0⟩, hys⟩ := limitRowStar_subset_regularPart hR hS hI hIn hcompat hxS
    have hts : (x.time : ℝ) = s0 := by rw [← hys]; rfl
    have hRn : R.times ∈ 𝓝 (x.time : ℝ) := mem_of_superset (Iic_mem_nhds hsw.2) hmem
    rw [nhdsWithin_eq_nhds.mpr hRn] at hcn
    have hs0 : (s0 : ℝ) ∈ interior c.times :=
      mem_interior_iff_mem_nhds.mpr (by rw [← hts]; exact hcn)
    set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) y0 with hc'def
    have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ y0
    have hy0 : y0 ∈ c'.source := mem_chart_source _ y0
    set q0 : ℝ × EuclideanSpace ℝ (Fin c.dim) := ((s0 : ℝ), c' y0) with hq0def
    set O : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := interior c.times ×ˢ c'.target
    have hOo : IsOpen O := isOpen_interior.prod c'.open_target
    let Φ : O → R.flow.SpaceTime := fun q =>
      c.toSpaceTime (c'.symm q.1.2, ⟨q.1.1, interior_subset q.2.1⟩)
    have hΦ : Continuous Φ := by
      refine c.isOpenEmbedding_toSpaceTime.continuous.comp ?_
      refine Continuous.prodMk ?_ ?_
      · exact c'.continuousOn_symm.comp_continuous (continuous_snd.comp continuous_subtype_val)
          (fun q => q.2.2)
      · exact (continuous_fst.comp continuous_subtype_val).subtype_mk _
    set W : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := Subtype.val '' (Φ ⁻¹' S)
    have hWo : IsOpen W := hOo.isOpenEmbedding_subtypeVal.isOpenMap _ (hSo.preimage hΦ)
    have hq0 : q0 ∈ W := by
      refine ⟨⟨q0, hs0, c'.map_source hy0⟩, ?_, rfl⟩
      have h1 : c.toSpaceTime (y0, s0) ∈ S := hys ▸ hxS
      change c.toSpaceTime (c'.symm (c' y0), s0) ∈ S
      rw [c'.left_inv hy0]
      exact h1
    have hWR : W ⊆ lrstChartRegion₀ c c' S := by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨q.2.1, q.2.2, fun _ => hq⟩
    obtain ⟨δ, hδ, hδW⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hWo.mem_nhds hq0)
    obtain ⟨k0, hk0⟩ := G.density_joint c c' hc' (Metric.closedBall q0 δ)
      (isCompact_closedBall q0 δ) (hδW.trans hWR) 0 (ε / 2) (half_pos hε)
    set V : Set (c.Carrier × c.times) := (Prod.fst ⁻¹' c'.source) ∩
      (fun p : c.Carrier × c.times => ((p.2 : ℝ), c' p.1)) ⁻¹' Metric.ball q0 δ
    have hVo : IsOpen V := by
      refine ContinuousOn.isOpen_inter_preimage ?_ (c'.open_source.preimage continuous_fst)
        Metric.isOpen_ball
      refine ((continuous_subtype_val.comp continuous_snd).continuousOn).prodMk ?_
      exact c'.continuousOn.comp continuous_fst.continuousOn (fun p hp => hp)
    refine ⟨c.toSpaceTime '' V, ?_, k0, ?_⟩
    · exact (c.isOpenEmbedding_toSpaceTime.isOpenMap V hVo).mem_nhds
        ⟨(y0, s0), ⟨hy0, Metric.mem_ball_self hδ⟩, hys⟩
    · rintro k hk _ ⟨⟨p1, p2⟩, ⟨hp1, hpb⟩, rfl⟩
      have h := hk0 k hk 0 le_rfl ((p2 : ℝ), c' p1) (Metric.ball_subset_closedBall hpb)
      simp only [mapDerivNorm, norm_iteratedFDeriv_zero, dite_eq_left p2.2, lrstSliceRead,
        lrstChartFun, c'.left_inv hp1, Real.norm_eq_abs] at h
      exact h.trans_lt (half_lt_self hε)
  choose U hU k0 hk0 using hloc
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' U hU
  refine eventually_atTop.2 ⟨t.sup fun x => k0 x.1 x.2, fun k hk y hy => ?_⟩
  obtain ⟨x, hxt, hyU⟩ := mem_iUnion₂.mp (ht hy)
  exact hk0 x.1 x.2 k ((Finset.le_sup hxt).trans hk) y hyU

/-- **The gluing-proper child over its three remaining children** (gluing core, radius floor,
kernel floor); the locally uniform density convergence is `limitRowGlueDensityTendsto`. -/
theorem limitRowSpacetimeGlueMaps_of_core (hcore : LimitRowGlueMapsCoreStatement.{u} E)
    (hrad : LimitRowGlueRadiusFloorStatement.{u} E)
    (hfloor : LimitRowGlueDensityFloorStatement.{u} E) :
    LimitRowSpacetimeGlueMapsStatement.{u} E :=
  limitRowSpacetimeGlueMaps_of_children hcore hrad limitRowGlueDensityTendsto hfloor

end RicciFlow.Bamler.Structure
