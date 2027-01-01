/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.ModelSlice

/-! Exact annular coordinates in the model of (5.14)–(5.16).
The transverse parameter is squared vertex distance, including its axial contribution. -/

noncomputable section

open Set WithLp
open scoped NNReal

namespace Metric.SplitCone

variable {k : ℕ} {Z : Type*} [MetricSpace Z]

local notation "Axes" => EuclideanSpace ℝ (Fin k)

/-- The joint projection and squared distance to the cone vertex. -/
def levelParameters (x : SplitCone k Z) : Axes × ℝ := (x.fst, dist x vertex ^ 2)

/-- Annular coordinates, continuously extended by the axis below the paraboloid. -/
def annularCoordinates (p : (Axes × ℝ) × Z) : SplitCone k Z :=
  toLp 2 (p.1.1, EuclideanCone.ofPolar (Real.sqrt (p.1.2 - ‖p.1.1‖ ^ 2)) p.2)

theorem continuous_levelParameters : Continuous (levelParameters (k := k) (Z := Z)) :=
  (WithLp.continuous_fst ..).prodMk ((continuous_id.dist continuous_const).pow 2)

theorem continuous_annularCoordinates : Continuous (annularCoordinates (k := k) (Z := Z)) := by
  let ρ : (Axes × ℝ) × Z → ℝ≥0 := fun p => ⟨Real.sqrt (p.1.2 - ‖p.1.1‖ ^ 2),
    Real.sqrt_nonneg _⟩
  have hρ : Continuous ρ := by
    have ha : Continuous (fun p : (Axes × ℝ) × Z => p.1.2) := continuous_snd.comp continuous_fst
    have hs : Continuous (fun p : (Axes × ℝ) × Z => p.1.1) := continuous_fst.fst'
    exact (Real.continuous_sqrt.comp (ha.sub (hs.norm.pow 2))).subtype_mk _
  exact (prod_continuous_toLp ..).comp
    (continuous_fst.fst'.prodMk (EuclideanCone.continuous_polar.comp (hρ.prodMk continuous_snd)))

theorem levelParameters_annularCoordinates (s : Axes × ℝ) (z : Z) (hs : ‖s.1‖ ^ 2 ≤ s.2) :
    levelParameters (annularCoordinates (s,z)) = s := by
  refine Prod.ext ?_ ?_
  · rfl
  change dist (annularCoordinates (s,z)) vertex ^ 2 = s.2
  rw [dist_vertex_sq]
  change ‖s.1‖ ^ 2 + (EuclideanCone.ofPolar _ z).radius ^ 2 = s.2
  rw [EuclideanCone.radius_ofPolar, max_eq_left (Real.sqrt_nonneg _),
    Real.sq_sqrt (sub_nonneg.mpr hs)]
  ring

/-- The coordinates give the entire model over every parameter region above the axis,
with a unique link coordinate. -/
theorem bijOn_annularCoordinates (U : Set (Axes × ℝ)) (hU : ∀ s ∈ U, ‖s.1‖ ^ 2 < s.2) :
    BijOn (annularCoordinates (Z := Z)) (U ×ˢ univ) (levelParameters ⁻¹' U) := by
  have hf (a : (Axes × ℝ) × Z) (ha : a ∈ U ×ˢ univ) :
      levelParameters (annularCoordinates a) = a.1 :=
    levelParameters_annularCoordinates a.1 a.2 (hU _ ha.1).le
  refine ⟨fun a ha => (show levelParameters (annularCoordinates a) ∈ U by rw [hf a ha]; exact ha.1),
    ?_, ?_⟩
  · rintro ⟨s,z⟩ hs ⟨t,w⟩ ht he
    have hst := congrArg levelParameters he
    rw [hf _ hs, hf _ ht] at hst
    change s = t at hst
    subst t
    have hr := Real.sqrt_pos.mpr (sub_pos.mpr (hU _ hs.1))
    have hc := congrArg WithLp.snd he
    change EuclideanCone.ofPolar _ z = EuclideanCone.ofPolar _ w at hc
    rw [EuclideanCone.ofPolar_pos hr, EuclideanCone.ofPolar_pos hr] at hc
    exact Prod.ext rfl (EuclideanCone.ray.inj hc).2
  · intro x hx
    let s := levelParameters x
    have hs := hU s hx
    have he : s.2 - ‖s.1‖ ^ 2 = x.snd.radius ^ 2 := by
      dsimp [s, levelParameters]
      rw [dist_vertex_sq]
      ring
    have hr : 0 < x.snd.radius := by
      have h := sub_pos.mpr hs
      rw [he] at h
      nlinarith [x.snd.radius_nonneg]
    have hroot : Real.sqrt (s.2 - ‖s.1‖ ^ 2) = x.snd.radius := by
      rw [he, Real.sqrt_sq x.snd.radius_nonneg]
    obtain ⟨z, hz⟩ : ∃ z : Z, EuclideanCone.ofPolar x.snd.radius z = x.snd := by
      cases h : x.snd with
      | vertex => simp [h, EuclideanCone.radius] at hr
      | ray r z => exact ⟨z, EuclideanCone.ofPolar_pos r.property z⟩
    refine ⟨(s,z), ⟨hx, trivial⟩, ?_⟩
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · rfl
    change EuclideanCone.ofPolar (Real.sqrt (s.2 - ‖s.1‖ ^ 2)) z = x.snd
    rw [hroot, hz]

/-- Every compact annular parameter region with compact link parametrizes precisely
its entire compact preimage, homeomorphically. -/
def annularRegionHomeomorph [CompactSpace Z] (U : Set (Axes × ℝ)) (hc : IsCompact U)
    (hU : ∀ s ∈ U, ‖s.1‖ ^ 2 < s.2) :
    (U ×ˢ (univ : Set Z)) ≃ₜ (levelParameters (k := k) ⁻¹' U : Set (SplitCone k Z)) := by
  let : CompactSpace (U ×ˢ (univ : Set Z)) := isCompact_iff_compactSpace.mp (hc.prod isCompact_univ)
  let h := bijOn_annularCoordinates (Z := Z) U hU
  let f := h.mapsTo.restrict (annularCoordinates (Z := Z)) _ _
  apply Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f h.bijective)
  exact (continuous_annularCoordinates.comp continuous_subtype_val).subtype_mk _

end Metric.SplitCone
