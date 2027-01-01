/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.EMetricSpace.Basic

/-!
# Exact preservation of a region under an image map

Being the identity near a stopped region does not by itself prevent points from
entering that region. A displacement bound and a larger identity neighborhood
supply the necessary exclusion. The result applies to arbitrary sets and maps.
-/
open Set Metric

namespace Set
variable {X : Type*} [PseudoMetricSpace X]

/-- Only source points in the larger ball can contribute to the image in the
smaller ball when the displacement is controlled. -/
theorem image_inter_ball_eq_image_inter_ball_of_dist_le
    {f : X → X} {s : Set X} {a : X} {r R δ : ℝ}
    (hmove : ∀ x ∈ s, dist (f x) x ≤ δ) (hmargin : r + δ ≤ R) :
    f '' s ∩ ball a r = f '' (s ∩ ball a R) ∩ ball a r := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    have hxR : x ∈ ball a R := by
      have ht := dist_triangle x (f x) a
      have hm := hmove x hx
      rw [dist_comm (f x) x] at hm
      simp only [mem_ball] at hy ⊢
      linarith
    exact ⟨⟨x, ⟨hx, hxR⟩, rfl⟩, hy⟩
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨⟨x, hx.1, rfl⟩, hy⟩

/-- An image map preserves the part of a set inside a ball exactly if it is the
identity on a larger ball and its displacement is at most the intervening margin. -/
theorem image_inter_ball_eq_of_eqOn_id_of_dist_le
    {f : X → X} {s : Set X} {a : X} {r R δ : ℝ}
    (hid : EqOn f id (ball a R))
    (hmove : ∀ x ∈ s, dist (f x) x ≤ δ) (hmargin : r + δ ≤ R)
    (hδ : 0 ≤ δ) : f '' s ∩ ball a r = s ∩ ball a r := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    have hxR : x ∈ ball a R := by
      have := dist_triangle x (f x) a
      have hm := hmove x hx
      rw [dist_comm (f x) x] at hm
      simp only [mem_ball] at hy ⊢
      linarith
    have hfix : f x = x := hid hxR
    exact ⟨by rwa [hfix], hy⟩
  · rintro ⟨hy, hyr⟩
    have hyR : y ∈ ball a R := by
      simp only [mem_ball] at hyr ⊢
      linarith
    exact ⟨⟨y, hy, hid hyR⟩, hyr⟩

end Set

open scoped ENNReal

namespace Set

private theorem image_inter_sublevel_eq_of_le_add
    {X : Type*} {f : X → X} {s : Set X} (D : X → ℝ≥0∞)
    {r R δ : ℝ≥0∞} (hδ : δ ≠ ⊤)
    (hcontrol : ∀ x ∈ s, D x ≤ D (f x) + δ) (hmargin : r + δ ≤ R) :
    f '' s ∩ {y | D y < r} =
      f '' (s ∩ {x | D x < R}) ∩ {y | D y < r} := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    have hxR : D x < R := (hcontrol x hx).trans_lt
      (((ENNReal.add_lt_add_iff_right hδ).mpr hy).trans_le hmargin)
    exact ⟨⟨x, ⟨hx, hxR⟩, rfl⟩, hy⟩
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨⟨x, hx.1, rfl⟩, hy⟩

/-- A finite displacement bound on the entire supplied old set captures every
point contributing to the full image inside the smaller extended-distance ball.
The ball radii may be infinite; only the displacement budget must be finite. -/
theorem image_inter_eball_eq_image_inter_eball_of_edist_le
    {X : Type*} [PseudoEMetricSpace X]
    {f : X → X} {s : Set X} {a : X} {r R δ : ℝ≥0∞}
    (hδ : δ ≠ ⊤) (hmove : ∀ x ∈ s, edist x (f x) ≤ δ)
    (hmargin : r + δ ≤ R) :
    f '' s ∩ Metric.eball a r =
      f '' (s ∩ Metric.eball a R) ∩ Metric.eball a r := by
  apply image_inter_sublevel_eq_of_le_add (fun x => edist x a) hδ ?_ hmargin
  intro x hx
  calc
    edist x a ≤ edist x (f x) + edist (f x) a := edist_triangle x (f x) a
    _ ≤ δ + edist (f x) a := add_le_add (hmove x hx) le_rfl
    _ = edist (f x) a + δ := add_comm _ _

end Set
