/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedAffineDistances
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedTemporalTransfer
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedSurvivalWindow

/-! # Sharp local distortion for actual surviving round-seed worldlines -/
noncomputable section
open Set Filter MeasureTheory Topology TopologicalSpace Manifold Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair RicciFlow.Geometry DifferentialGeometry
open scoped Topology
universe u
namespace BryantBlueprint
open SphericalEnd
variable {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))}

private theorem exists_distortion_on_chart (hround : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry V) (φ : V.flow.RegularChart) {a b t s : ℝ} (ht : t ∈ Ioo a b)
    (hs : s ∈ Ioo a b) (hb : b ≤ 0) (hI : Icc a b ⊆ φ.times) (p : φ.Carrier) :
    let ft := φ.slice ⟨t, hI (Ioo_subset_Icc_self ht)⟩
    let fs := φ.slice ⟨s, hI (Ioo_subset_Icc_self hs)⟩
    ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U,
      dist (fs x) (fs y) ≤ Real.sqrt (max 1 (s / t)) * dist (ft x) (ft y) := by
  intro ft fs
  obtain ⟨χ, _, _, _, hpair⟩ := regularChart_exists_affine_distances hround e φ (ht.1.trans ht.2)
    hb hI
  obtain ⟨U, hU, hu⟩ := hpair t ht p
  obtain ⟨N, hN, hn⟩ := hpair s hs p
  refine ⟨U ∩ N, inter_mem hU hN, ?_⟩
  intro x hx y hy
  have hr : 0 ≤ max 1 (s / t) := zero_le_one.trans (le_max_left _ _)
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp
  rw [mul_pow, Real.sq_sqrt hr, hu x hx.1 y hy.1, hn x hx.2 y hy.2]
  let d := (sphereAngle (χ x).1 (χ y).1)^2
  let z := ((χ x).2 - (χ y).2)^2
  have H := affine_pair_le_max_time_ratio (s := s) (ht.2.trans_le hb)
    (show -4*d ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    (show 0 ≤ z from sq_nonneg _)
  simpa only [roundAffineSquare, d, z, mul_right_comm (-4 : ℝ)] using H

variable (hI : V.times.OrdConnected) (hN : V.times.Nontrivial)
    (hc : ∀ φ ψ : V.flow.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
local notation "𝒮" => V.flow.regularPartSpacetime hI hN hc

/-- The endpoint of a surviving worldline, read in the native metric slice. -/
def regularMove (x : V.flow.regularPart) (s : V.times) (hs : (s : ℝ) ∈ (𝒮).survivalTimes x) :
    V.flow.Slice s :=
  let z := ((𝒮).survivalPoint x s : V.flow.SpaceTime)
  let he : z.time = s := Subtype.ext ((𝒮).time_survivalPoint hs)
  he ▸ z.point

theorem mk_regularMove (x : V.flow.regularPart) (s : V.times)
    (hs : (s : ℝ) ∈ (𝒮).survivalTimes x) :
    (⟨s, regularMove hI hN hc x s hs⟩ : V.flow.SpaceTime) =
      ((𝒮).survivalPoint x s : V.flow.SpaceTime) := by
  have hm (z : V.flow.SpaceTime) (he : z.time = s) :
      (⟨s, he ▸ z.point⟩ : V.flow.SpaceTime) = z := by
    cases z
    cases he
    rfl
  exact hm _ _

/-- On the open survival domain, near *any* point that survives to s, the
actual worldline map has the uniform cylinder distortion. The neighborhood
can depend on the point, but the Lipschitz constant depends only on t and s. -/
theorem exists_survival_distortion_nhds (hround : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry V) (hdom : Iio (0 : ℝ) ⊆ V.times) {t : ℝ} (s : V.times)
    {n : ℕ} (p : SliceManifold V.flow t n) (ht : t < 0) (hs : (s : ℝ) < 0)
    (hp : (s : ℝ) ∈ (𝒮).survivalTimes (p : V.flow.regularPart)) :
    ∃ N ∈ 𝓝 p, ∃ hu : ∀ x ∈ N, (s : ℝ) ∈ (𝒮).survivalTimes (x : V.flow.regularPart),
    ∀ x (hx : x ∈ N) y (hy : y ∈ N),
      dist (regularMove hI hN hc x s (hu x hx)) (regularMove hI hN hc y s (hu y hy)) ≤
      Real.sqrt (max 1 ((s : ℝ) / t)) *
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
  obtain ⟨W, hW, hd⟩ := exists_distortion_on_chart hround e φ ht' hs' (hb₂.trans hb₀).le hspan u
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
    simpa only [hfs, hft] using hd x hx y hy

end BryantBlueprint
