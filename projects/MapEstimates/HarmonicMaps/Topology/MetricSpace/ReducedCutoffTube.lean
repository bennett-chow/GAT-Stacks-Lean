/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Topology.MetricSpace.StoppingRadius

/-!
# Reduced Lipschitz stopping tubes and half-radius covers

A half-radius cover of the centers covers the closed tube
after reducing a 2-Lipschitz cutoff by any factor at least four. The selection
of the center cover and all packing estimates are separate obligations.
-/
open Set Metric
open scoped NNReal

namespace Metric
variable {X : Type*} [PseudoMetricSpace X]

/-- A half-radius center margin absorbs a sufficiently reduced Lipschitz cutoff.
Neither positivity of the cutoff nor positivity of the selected radius is needed
as an extra hypothesis; the open half-ball supplies the latter when inhabited. -/
theorem closedBall_cutoff_div_subset_ball_of_mem_half_ball
    {c : X → ℝ} (hc : LipschitzWith 2 c) {κ : ℝ} (hκ : 4 ≤ κ)
    {x y : X} {s : ℝ} (hcx : c x ≤ s) (hy : y ∈ ball x (s / 2)) :
    closedBall y (c y / κ) ⊆ ball x s := by
  have hκ0 : 0 < κ := by linarith only [hκ]
  have hxy : dist y x < s / 2 := hy
  have hs : 0 < s := by
    linarith only [hxy, (dist_nonneg : 0 ≤ dist y x)]
  have hdiff : |c y - c x| ≤ 2 * dist y x := by
    simpa only [Real.dist_eq, NNReal.coe_ofNat] using hc.dist_le_mul y x
  have hcy : c y ≤ 2 * s := by
    have hh := le_abs_self (c y - c x)
    linarith only [hh, hdiff, hcx, hxy]
  have hrad : c y / κ ≤ s / 2 := by
    apply (div_le_iff₀ hκ0).mpr
    have hmul := mul_le_mul_of_nonneg_left hκ hs.le
    nlinarith only [hcy, hmul]
  intro z hz
  have hzy : dist z y ≤ c y / κ := hz
  have htri := dist_triangle z y x
  change dist z x < s
  linarith only [htri, hzy, hrad, hxy]

/-- The same full selected balls cover the entire reduced closed stopping tube.
The half-ball cover is a cover of the centers only, not an assumed tube cover. -/
theorem biUnion_closedBall_cutoff_div_subset_iUnion_ball
    {ι : Sort*} {c : X → ℝ} (hc : LipschitzWith 2 c)
    {κ : ℝ} (hκ : 4 ≤ κ) {T : Set X} {x : ι → X} {s : ι → ℝ}
    (hcs : ∀ i, c (x i) ≤ s i)
    (hcover : T ⊆ ⋃ i, ball (x i) (s i / 2)) :
    (⋃ y ∈ T, closedBall y (c y / κ)) ⊆ ⋃ i, ball (x i) (s i) := by
  intro z hz
  obtain ⟨y, hz⟩ := mem_iUnion.mp hz
  obtain ⟨hy, hzy⟩ := mem_iUnion.mp hz
  obtain ⟨i, hiy⟩ := mem_iUnion.mp (hcover hy)
  exact mem_iUnion.mpr ⟨i,
    closedBall_cutoff_div_subset_ball_of_mem_half_ball hc hκ (hcs i) hiy hzy⟩

/-- A bounded-radius tube only uses nearby centers when restricted to an inner
ball. Equality of the inner and outer margin is allowed because the inner ball
is open. Closedness of the full tube is a separate question. -/
private theorem mem_biUnion_closedBall_iff_mem_biUnion_inter_ball
    {K : Set X} {ρ : X → ℝ} {a z : X} {r R b : ℝ}
    (hρ : ∀ y ∈ K, ρ y ≤ b) (hmargin : r + b ≤ R) (hz : z ∈ ball a r) :
    (z ∈ ⋃ y ∈ K, closedBall y (ρ y)) ↔
      z ∈ ⋃ y ∈ K ∩ ball a R, closedBall y (ρ y) := by
  constructor
  · intro h
    obtain ⟨y, h⟩ := mem_iUnion.mp h
    obtain ⟨hy, hzy⟩ := mem_iUnion.mp h
    have hyR : y ∈ ball a R := by
      have hd : dist z y ≤ ρ y := hzy
      have hza : dist z a < r := hz
      have htri := dist_triangle y z a
      rw [dist_comm y z] at htri
      change dist y a < R
      linarith only [htri, hd, hza, hρ y hy, hmargin]
    exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨⟨hy, hyR⟩, hzy⟩⟩
  · intro h
    obtain ⟨y, h⟩ := mem_iUnion.mp h
    obtain ⟨hy, hzy⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy.1, hzy⟩⟩

/-- Restricting a bounded-radius tube to an inner ball commutes with discarding
all centers outside the matching outer ball. -/
theorem biUnion_closedBall_inter_ball_eq
    {K : Set X} {ρ : X → ℝ} {a : X} {r R b : ℝ}
    (hρ : ∀ y ∈ K, ρ y ≤ b) (hmargin : r + b ≤ R) :
    (⋃ y ∈ K, closedBall y (ρ y)) ∩ ball a r =
      (⋃ y ∈ K ∩ ball a R, closedBall y (ρ y)) ∩ ball a r := by
  ext z
  constructor
  · rintro ⟨hz, hzr⟩
    exact ⟨(mem_biUnion_closedBall_iff_mem_biUnion_inter_ball hρ hmargin hzr).mp hz,
      hzr⟩
  · rintro ⟨hz, hzr⟩
    exact ⟨(mem_biUnion_closedBall_iff_mem_biUnion_inter_ball hρ hmargin hzr).mpr hz,
      hzr⟩

/-- On an inner ball with the stated radius margin, the literal outer
complement and the ambient-carrier complement have exactly the same points.
This identity needs no closedness, continuity or nonnegativity assumption. -/
theorem ball_sdiff_biUnion_closedBall_inter_ball_inter_eq
    {K : Set X} {ρ : X → ℝ} {o : X} {r R b : ℝ}
    (hbound : ∀ y ∈ K, ρ y ≤ b) (hmargin : r + b ≤ R) :
    (ball o R \ ⋃ y ∈ K ∩ ball o R, closedBall y (ρ y)) ∩ ball o r =
      (ball o R \ ⋃ y ∈ K, closedBall y (ρ y)) ∩ ball o r := by
  have htube := biUnion_closedBall_inter_ball_eq (a := o) hbound hmargin
  ext z
  constructor
  · rintro ⟨⟨hzR, hznot⟩, hzr⟩
    refine ⟨⟨hzR, ?_⟩, hzr⟩
    intro hz
    exact hznot (htube.subset ⟨hz, hzr⟩).1
  · rintro ⟨⟨hzR, hznot⟩, hzr⟩
    refine ⟨⟨hzR, ?_⟩, hzr⟩
    intro hz
    exact hznot (htube.symm.subset ⟨hz, hzr⟩).1

end Metric
