/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedTransportMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.BoundedChartDistance

/-! # Curvature-controlled distortion for moving points on arbitrary surviving worldlines -/
noncomputable section
open Set Filter MeasureTheory Topology TopologicalSpace Manifold Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair RicciFlow.Geometry DifferentialGeometry
open scoped Topology
universe u
namespace BryantBlueprint
open SphericalEnd DifferentialGeometry.CheegerGromovCompactness
variable {V : MetricFlowPair.{u} (Iic (0 : ℝ))}

variable (hI : V.times.OrdConnected) (hN : V.times.Nontrivial)
    (hc : ∀ φ ψ : V.flow.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
local notation "𝒮" => V.flow.regularPartSpacetime hI hN hc

/-- On the open survival domain near a given point the true-fiber time transport
has a Lipschitz bound depending only on the dimension, the elapsed time and curvature. -/
theorem exists_curvature_survival_distortion_nhds (hdom : Iio (0 : ℝ) ⊆ V.times)
    {t : ℝ} (s : V.times) {n : ℕ} (p : SliceManifold V.flow t n) (ht : t < 0)
    (hs : (s : ℝ) < 0) {C : ℝ}
    (hRm : ∀ φ : V.flow.RegularChart, ∀ σ ∈ uIcc t (s : ℝ), σ ∈ interior φ.times →
      ∀ y, curvDerivNorm 0 (φ.metric σ) y ≤ C)
    (hp : (s : ℝ) ∈ (𝒮).survivalTimes (p : V.flow.regularPart)) :
    ∃ N ∈ 𝓝 p, ∃ hu : ∀ x ∈ N, (s : ℝ) ∈ (𝒮).survivalTimes (x : V.flow.regularPart),
    ∀ x (hx : x ∈ N) y (hy : y ∈ N),
      dist (regularMove hI hN hc x s (hu x hx)) (regularMove hI hN hc y s (hu y hy)) ≤
      curvatureMoveFactor n C t s *
        dist (SliceManifold.toSlice (hdom ht) x) (SliceManifold.toSlice (hdom ht) y) := by
  obtain ⟨U, hpU, a, b, ha, hb, hb₀, hvec⟩ := exists_open_survival_window hI hN hc hdom p ht hs hp
  let hJI : Ioo a b ⊆ V.times := fun _ h => hdom (h.2.trans hb₀)
  let hJmem (r : ℝ) (hr : r ∈ Ioo a b) : Ioo a b ∈ 𝓝[V.times] r :=
    nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hr)
  let surv := fun y hy => Ioo_subset_Icc_self.trans (hvec y hy)
  let φ := RegularChart.flowBox hI hN hc U ordConnected_Ioo hJI hJmem surv
  obtain ⟨a', ha₁, ha₂⟩ := exists_between ha
  obtain ⟨b', hb₁, hb₂⟩ := exists_between hb
  have ht' : t ∈ Ioo a' b' := ⟨ha₂.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hb₁⟩
  have hs' : (s : ℝ) ∈ Ioo a' b' :=
    ⟨ha₂.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hb₁⟩
  have hspan : Icc a' b' ⊆ φ.times := fun _ h => ⟨ha₁.trans_le h.1, h.2.trans_lt hb₂⟩
  let u : U := ⟨p, hpU⟩
  have hbuf (v : ℝ) (hv : v ∈ uIcc t (s:ℝ)) : v ∈ interior φ.times := by
    change v ∈ interior (Ioo a b)
    rw [isOpen_Ioo.interior_eq]
    exact ⟨ha.trans_le hv.1,hv.2.trans_lt hb⟩
  obtain ⟨W,hW,hd⟩ := exists_chart_distance_nhds_of_curvature φ
    ⟨s,hspan (Ioo_subset_Icc_self hs')⟩ ⟨t,hspan (Ioo_subset_Icc_self ht')⟩ u C
    (fun σ hσ => hRm φ σ hσ (hbuf σ hσ))
  have hsU : ∀ x ∈ U, (s : ℝ) ∈ (𝒮).survivalTimes (x : V.flow.regularPart) :=
    fun x hx => surv x hx (hspan (Ioo_subset_Icc_self hs'))
  refine ⟨Subtype.val '' W, ?_, fun x hx => hsU x (by obtain ⟨y, _, rfl⟩ := hx; exact y.2), ?_⟩
  · change Subtype.val '' W ∈ 𝓝 (u : SliceManifold V.flow t n)
    rw [← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq u]
    exact image_mem_map hW
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hfs (y : U) :
        φ.slice ⟨s, hspan (Ioo_subset_Icc_self hs')⟩ y =
        regularMove hI hN hc (y.val : V.flow.regularPart) s (hsU _ y.2) := by
      apply eq_of_heq
      apply (MetricFlow.SpaceTime.mk.inj _).2
      exact (SliceManifold.mk_flowBoxSlice hI hN hc U s s.2 (fun x hx => hsU x hx) y).trans
        (mk_regularMove hI hN hc _ s _).symm
    have hft (y : U) : φ.slice ⟨t, hspan (Ioo_subset_Icc_self ht')⟩ y =
        SliceManifold.toSlice (hdom ht) y.val := by
      apply eq_of_heq
      apply (MetricFlow.SpaceTime.mk.inj _).2
      exact (RegularChart.toSpaceTime_flowBox_self hI hN hc U ordConnected_Ioo hJI hJmem
        surv (hspan (Ioo_subset_Icc_self ht')) y).trans
          (SliceManifold.mk_toSlice (hdom ht) y.val).symm
    have hd' := hd x hx y hy
    change dist (φ.slice _ x) (φ.slice _ y) ≤ curvatureMoveFactor n C t s *
      dist (φ.slice _ x) (φ.slice _ y) at hd'
    simpa only [hfs, hft] using hd'

end BryantBlueprint
