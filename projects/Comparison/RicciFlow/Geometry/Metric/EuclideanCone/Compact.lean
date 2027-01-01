/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Compact links produce proper metric cones, with the original link on each positive sphere. -/

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace Metric.EuclideanCone

variable {Y : Type*} [MetricSpace Y]

/-- Globally continuous polar parametrization, including at the collapsed zero radius. -/
theorem continuous_polar : Continuous (fun p : ℝ≥0 × Y => ofPolar (p.1 : ℝ) p.2) := by
  rw [continuous_iff_continuous_dist]
  let G := fun p : ℝ≥0 × Y => ((p.1 : ℝ), p.2)
  have hG : Continuous G := (NNReal.continuous_coe.comp continuous_fst).prodMk continuous_snd
  have h := continuous_coneDistance.comp (hG.fst'.prodMk hG.snd')
  apply h.congr
  intro p
  exact (dist_ofPolar_of_nonneg p.1.1.property p.2.1.property p.1.2 p.2.2).symm

/-- The vertex ball is the image of a compact radial cylinder together with the vertex. -/
theorem isCompact_closedBall_vertex [CompactSpace Y] {R : ℝ} (hR : 0 ≤ R) :
    IsCompact (closedBall (vertex : EuclideanCone Y) R) := by
  let f := fun p : ℝ≥0 × Y => ofPolar (p.1 : ℝ) p.2
  let A : Set (ℝ≥0 × Y) := Icc 0 ⟨R, hR⟩ ×ˢ univ
  have hc : IsCompact (insert vertex (f '' A)) :=
    ((isCompact_Icc.prod isCompact_univ).image continuous_polar).insert _
  convert hc using 1
  ext z
  constructor
  · intro hz
    cases z with
    | vertex => exact mem_insert _ _
    | ray r y =>
      right
      have hr : (r : ℝ) ≤ R := by simpa [mem_closedBall, radius] using hz
      exact ⟨(⟨r, r.property.le⟩, y), ⟨⟨zero_le, hr⟩, mem_univ _⟩, ofPolar_pos r.property y⟩
  · rintro (rfl | ⟨p, hp, rfl⟩)
    · simpa [mem_closedBall, radius] using hR
    · change dist (ofPolar (p.1 : ℝ) p.2) vertex ≤ R
      rw [dist_vertex_right, radius_ofPolar]
      exact max_le hp.1.2 hR

instance [CompactSpace Y] : ProperSpace (EuclideanCone Y) :=
  ProperSpace.of_seq_closedBall (x := vertex) tendsto_natCast_atTop_atTop
    (Eventually.of_forall fun n => isCompact_closedBall_vertex (Nat.cast_nonneg n))

/-- The metric sphere about the vertex at any positive radius is homeomorphic
to the original compact link. -/
def sphereHomeomorph [CompactSpace Y] (r : Ioi (0 : ℝ)) :
    Y ≃ₜ sphere (vertex : EuclideanCone Y) r.val := by
  let f : Y → sphere (vertex : EuclideanCone Y) r.val :=
    fun y => ⟨ray r y, by simp [mem_sphere, radius]⟩
  have hi : Function.Injective f := by
    intro x y he
    have h : ray r x = ray r y := congrArg Subtype.val he
    exact (ray.inj h).2
  have hs : Function.Surjective f := by
    rintro ⟨z, hz⟩
    cases z with
    | vertex =>
      have hh : (0 : ℝ) = r.val := by simpa [mem_sphere, radius] using hz
      exact (r.property.ne hh).elim
    | ray s y =>
      have hh : s = r := Subtype.ext (by simpa [mem_sphere, radius] using hz)
      subst s
      exact ⟨y, rfl⟩
  let e := Equiv.ofBijective f ⟨hi, hs⟩
  apply Continuous.homeoOfEquivCompactToT2 (f := e)
  have hc := continuous_polar.comp
    ((continuous_const (y := (⟨r.val, r.property.le⟩ : ℝ≥0))).prodMk (continuous_id (X := Y)))
  exact (hc.congr (fun y => ofPolar_pos r.property y)).subtype_mk _

end Metric.EuclideanCone
