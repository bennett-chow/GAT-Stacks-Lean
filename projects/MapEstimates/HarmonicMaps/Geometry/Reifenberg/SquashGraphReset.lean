/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.SquashGraphBounds

/-!
# Resetting an actual graph on the next scale

A small old graph near a child-admissible center lies in the full-coverage
halo of the parent transition. The actual image graph has fresh bounds at the
child scale and covers a centered disk. This local step does not assume or
establish that such old charts exist for all finite images.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- Full coverage at a child-admissible center resets the height and two jets
in terms of local coherence and covers the centered two-thirds child disk.
The origin may be any point of the parent plane within eleven tenths of that scale. -/
theorem exists_squash_image_graph_on_child_disk_with_coherence_bounds (n : ℕ) {x : E}
    (hx : x ∈ ball (0 : E) 1) (hcx : c x ≤ 2 * (1 / 1000 : ℝ) ^ (n + 1)) :
    let t := 2 * (1 / 1000 : ℝ) ^ n
    let s := 2 * (1 / 1000 : ℝ) ^ (n + 1)
    let P := extendedPlane c L (partitionScale d.cutoff n) x t
    letI : NormedSpace ℝ P.direction := P.direction.normedSpace
    letI : NormedSpace ℝ P.directionᗮ := P.directionᗮ.normedSpace
    let η := (coherenceError (ball 0 1) c L x (2 * t) 10000).toReal
    let B : ℝ := 256 * (1 + 3 * (2000 * (M₁ : ℝ) + 4000000 * M₂))
    (256000 + 4 * B) * (δ : ℝ) ≤ 1 / 100000 →
    ∀ (a : P) (u : P.direction → P.directionᗮ),
      dist x (a : E) ≤ (11 / 10 : ℝ) * s →
      ContDiffOn ℝ 2 u (ball 0 (t / 2)) →
      (∀ y ∈ ball (0 : P.direction) (t / 2), ‖u y‖ ≤ s / 100) →
      (∀ y ∈ ball (0 : P.direction) (t / 2), ‖fderiv ℝ u y‖ ≤ 1) →
      (∀ y ∈ ball (0 : P.direction) (t / 2),
        ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ 1 / t) →
      let U := ball (0 : P.direction) (3 * s / 4)
      let R : P.direction → E := fun y => (a : E) + (y : E) + (u y : E)
      let H : P.direction → P.direction := fun y =>
        P.direction.orthogonalProjectionOnto (d.squash hF n (R y) - a)
      ∃ g : P.direction → P.directionᗮ, ContDiffOn ℝ 2 g (H '' U) ∧
        (d.squash hF n ∘ R) '' U =
          (fun y : P.direction => (a : E) + (y : E) + (g y : E)) '' (H '' U) ∧
        (∀ y ∈ H '' U, ‖g y‖ ≤ 64 * η * t) ∧
        (∀ y ∈ H '' U, ‖fderiv ℝ g y‖ ≤ (B / 2) * η) ∧
        (∀ y ∈ H '' U, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ B * η / t) ∧
        closedBall (0 : P.direction) (2 * s / 3) ⊆ H '' U := by
  let t := 2 * (1 / 1000 : ℝ) ^ n
  let s := 2 * (1 / 1000 : ℝ) ^ (n + 1)
  let P := extendedPlane c L (partitionScale d.cutoff n) x t
  let : NormedSpace ℝ P.direction := P.direction.normedSpace
  let : NormedSpace ℝ P.directionᗮ := P.directionᗮ.normedSpace
  let B : ℝ := 256 * (1 + 3 * (2000 * (M₁ : ℝ) + 4000000 * M₂))
  dsimp only
  intro hsmall a u ha hu hu0 hu1 hu2
  have hs : 0 < s := by dsimp [s]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hts : t = 1000 * s := by dsimp [t, s]; rw [pow_succ]; ring
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hδ : (δ : ℝ) ≤ 1 / 16 := by
    change (256000 + 4 * B) * (δ : ℝ) ≤ 1 / 100000 at hsmall
    nlinarith [mul_nonneg hB δ.coe_nonneg]
  have hBd : B * (δ : ℝ) ≤ 1 / 64 := by
    nlinarith [δ.coe_nonneg]
  have hEd : 256000 * (δ : ℝ) ≤ 1 / 100000 := by
    nlinarith [mul_nonneg hB δ.coe_nonneg]
  let U := ball (0 : P.direction) (3 * s / 4)
  let R : P.direction → E := fun y => (a : E) + (y : E) + (u y : E)
  let H : P.direction → P.direction := fun y =>
    P.direction.orthogonalProjectionOnto (d.squash hF n (R y) - a)
  have hU : U ⊆ ball (0 : P.direction) (t / 2) := ball_subset_ball (by linarith)
  have hR (y : P.direction) (hy : y ∈ U) : R y ∈ ball x (2 * s) := by
    have hy0 : ‖y‖ < 3 * s / 4 := by simpa only [U, mem_ball, dist_zero_right] using hy
    have hb := hu0 y (hU hy)
    have hnorm : ‖R y - (a : E)‖ ≤ ‖y‖ + ‖u y‖ := by
      have he : R y - (a : E) = (y : E) + (u y : E) := by dsimp [R]; abel
      rw [he]
      exact norm_add_le _ _
    have htri := dist_triangle (R y) (a : E) x
    rw [dist_eq_norm (R y) (a : E), dist_comm (a : E) x] at htri
    change dist (R y) x < 2 * s
    linarith
  have hxK : x ∈ tsupport (d.cutoff (n + 1)) := by
    apply subset_tsupport
    change d.cutoff (n + 1) x ≠ 0
    rw [(d.cutoff_core (n + 1) x hx hcx).eq_of_nhds]
    norm_num
  have hcore (y : P.direction) (hy : y ∈ U) :
      d.cutoff n =ᶠ[nhds (R y)] (fun _ => 1) := by
    filter_upwards [isOpen_ball.mem_nhds (hR y hy)] with z hz
    apply d.cutoff_eq_one_on_ball_of_mem_next_tsupport n hxK
    change dist z x < 2 * (t / 1000)
    change dist z x < 2 * s at hz
    rwa [hts, mul_div_cancel_left₀ s (by norm_num : (1000 : ℝ) ≠ 0)]
  let η := (coherenceError (ball 0 1) c L x (2 * t) 10000).toReal
  have hη0 : 0 ≤ η := ENNReal.toReal_nonneg
  let ε : ℝ≥0 := ⟨32 * η, by positivity⟩
  let M : ℝ≥0 := 2000 * M₁ + 4000000 * M₂
  let κ : ℝ≥0 := (1 + 3 * M) * (2 * ε)
  have hη : η ≤ 4 * (δ : ℝ) := by
    have he := hF.coherenceError_le (by linarith) hx (by positivity : 0 < 2 * t)
      (by change c x ≤ s at hcx; linarith) (by norm_num : (10 : ℝ) ≤ 10000)
      (by norm_num : (10000 : ℝ) ≤ 10 ^ 13)
    have he' := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * (δ : ℝ))] at he'
  have hκB : (κ : ℝ) ≤ B * δ := by
    have hm := mul_le_mul_of_nonneg_left hη
      (by positivity : 0 ≤ 64 * (1 + 3 * (M : ℝ)))
    change (1 + 3 * (M : ℝ)) * (2 * (32 * η)) ≤ B * δ
    dsimp [B, M] at *
    norm_num only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat] at *
    nlinarith
  have hκ : (κ : ℝ) ≤ 1 / 64 := hκB.trans hBd
  have hκlt : κ < 1 := by exact_mod_cast (show (κ : ℝ) < 1 by linarith)
  have hcxn : c x ≤ t := by change c x ≤ s at hcx; linarith
  obtain ⟨g, hg, himage, _hparam, hg1, hg2, hg0, hH, _hlip, _hmove, _hinj,
      _hopen, hcover, _hrough0, _hrough⟩ :=
    d.exists_squash_image_graph hF hδ n hx hcxn hκlt a u U U
      isOpen_ball (convex_ball _ _) (Subset.refl U) (hu.mono hU)
      (fun y hy => hu1 y (hU hy)) (fun y hy => hu2 y (hU hy))
      (fun y hy => ball_subset_ball (by linarith : 2 * s ≤ t) (hR y hy)) hcore
  have hheight : 2 * (ε : ℝ) * t ≤ 256000 * (δ : ℝ) * s := by
    change 2 * (32 * η) * t ≤ _
    nlinarith [mul_le_mul_of_nonneg_right hη ht.le]
  have hpos : 0 < 1 - (κ : ℝ) := by linarith
  have hκeq : (κ : ℝ) = (B / 4) * η := by
    change (1 + 3 * (M : ℝ)) * (2 * (32 * η)) = (B / 4) * η
    dsimp [B, M]
    ring
  have hslope : (κ : ℝ) / (1 - (κ : ℝ)) ≤ (B / 2) * η := by
    apply (div_le_iff₀ hpos).mpr
    rw [hκeq]
    nlinarith [mul_nonneg (mul_nonneg hB hη0)
      (show 0 ≤ 1 / 2 - (κ : ℝ) by linarith)]
  have hpow : (1 / 2 : ℝ) ≤ (1 - (κ : ℝ)) ^ 3 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 8)
      (show (7 / 8 : ℝ) ≤ 1 - (κ : ℝ) by linarith) 3
    norm_num at hp
    linarith
  have hcurv : 2 * (κ : ℝ) / (t * (1 - (κ : ℝ)) ^ 3) ≤ B * η / t := by
    apply (div_le_div_iff₀ (mul_pos ht (pow_pos hpos 3)) ht).mpr
    have hb : 2 * (κ : ℝ) ≤ B * η * (1 - (κ : ℝ)) ^ 3 := by
      calc
        _ = B * η * (1 / 2) := by rw [hκeq]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg hB hη0)
    nlinarith [mul_le_mul_of_nonneg_right hb ht.le]
  refine ⟨g, hg, himage, ?_, ?_, ?_, ?_⟩
  · rintro y ⟨z, hz, rfl⟩
    calc
      _ ≤ 2 * (ε : ℝ) * t := hg0 z hz
      _ = _ := by change 2 * (32 * η) * t = 64 * η * t; ring
  · rintro y ⟨z, hz, rfl⟩
    exact (hg1 z hz).trans hslope
  · rintro y ⟨z, hz, rfl⟩
    exact (hg2 z hz).trans hcurv
  · have hzero : (0 : P.direction) ∈ U := mem_ball_self (by positivity)
    have hH0 : ‖H 0‖ ≤ 256000 * (δ : ℝ) * s := by
      simpa only [sub_zero] using (hH 0 hzero).trans hheight
    have hclosed : closedBall (0 : P.direction) (5 * s / 7) ⊆ U :=
      closedBall_subset_ball (by linarith)
    have hc := hcover 0 (5 * s / 7) (by positivity) hclosed
    intro y hy
    apply hc
    have hy0 : dist y 0 ≤ 2 * s / 3 := hy
    have hh0 : dist (0 : P.direction) (H 0) ≤ 256000 * (δ : ℝ) * s := by
      simpa only [dist_zero_left] using hH0
    have htri := dist_triangle y 0 (H 0)
    have hsmallheight := mul_le_mul_of_nonneg_right hEd hs.le
    have hsmallκ := mul_le_mul_of_nonneg_right hκ hs.le
    change dist y (H 0) ≤ (1 - (κ : ℝ)) * (5 * s / 7)
    nlinarith

/-- Full coverage at a child-admissible center resets the height and two jets
of an actual old graph and covers the centered two-thirds child disk. The
origin may be any point of the parent plane within eleven tenths of that scale. -/
theorem exists_squash_image_graph_on_child_disk (n : ℕ) {x : E}
    (hx : x ∈ ball (0 : E) 1) (hcx : c x ≤ 2 * (1 / 1000 : ℝ) ^ (n + 1)) :
    let t := 2 * (1 / 1000 : ℝ) ^ n
    let s := 2 * (1 / 1000 : ℝ) ^ (n + 1)
    let P := extendedPlane c L (partitionScale d.cutoff n) x t
    letI : NormedSpace ℝ P.direction := P.direction.normedSpace
    letI : NormedSpace ℝ P.directionᗮ := P.directionᗮ.normedSpace
    let B : ℝ := 256 * (1 + 3 * (2000 * (M₁ : ℝ) + 4000000 * M₂))
    (256000 + 4 * B) * (δ : ℝ) ≤ 1 / 100000 →
    ∀ (a : P) (u : P.direction → P.directionᗮ),
      dist x (a : E) ≤ (11 / 10 : ℝ) * s →
      ContDiffOn ℝ 2 u (ball 0 (t / 2)) →
      (∀ y ∈ ball (0 : P.direction) (t / 2), ‖u y‖ ≤ s / 100) →
      (∀ y ∈ ball (0 : P.direction) (t / 2), ‖fderiv ℝ u y‖ ≤ 1) →
      (∀ y ∈ ball (0 : P.direction) (t / 2),
        ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ 1 / t) →
      let U := ball (0 : P.direction) (3 * s / 4)
      let R : P.direction → E := fun y => (a : E) + (y : E) + (u y : E)
      let H : P.direction → P.direction := fun y =>
        P.direction.orthogonalProjectionOnto (d.squash hF n (R y) - a)
      ∃ g : P.direction → P.directionᗮ, ContDiffOn ℝ 2 g (H '' U) ∧
        (d.squash hF n ∘ R) '' U =
          (fun y : P.direction => (a : E) + (y : E) + (g y : E)) '' (H '' U) ∧
        (∀ y ∈ H '' U, ‖g y‖ ≤ 256000 * (δ : ℝ) * s) ∧
        (∀ y ∈ H '' U, ‖fderiv ℝ g y‖ ≤ 2 * B * δ) ∧
        (∀ y ∈ H '' U, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ 4 * B * δ / t) ∧
        closedBall (0 : P.direction) (2 * s / 3) ⊆ H '' U := by
  let t := 2 * (1 / 1000 : ℝ) ^ n
  let s := 2 * (1 / 1000 : ℝ) ^ (n + 1)
  let B : ℝ := 256 * (1 + 3 * (2000 * (M₁ : ℝ) + 4000000 * M₂))
  dsimp only
  intro hsmall a u ha hu hu0 hu1 hu2
  obtain ⟨g, hg, himage, hg0, hg1, hg2, hcover⟩ :=
    d.exists_squash_image_graph_on_child_disk_with_coherence_bounds hF n hx hcx
      hsmall a u ha hu hu0 hu1 hu2
  have hs : 0 < s := by dsimp [s]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hts : t = 1000 * s := by dsimp [t, s]; rw [pow_succ]; ring
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hδ : (δ : ℝ) ≤ 1 / 4 := by
    change (256000 + 4 * B) * (δ : ℝ) ≤ 1 / 100000 at hsmall
    nlinarith [mul_nonneg hB δ.coe_nonneg]
  let η := (coherenceError (ball 0 1) c L x (2 * t) 10000).toReal
  have hη : η ≤ 4 * (δ : ℝ) := by
    have he := hF.coherenceError_le hδ hx (by positivity : 0 < 2 * t)
      (by change c x ≤ s at hcx; linarith) (by norm_num : (10 : ℝ) ≤ 10000)
      (by norm_num : (10000 : ℝ) ≤ 10 ^ 13)
    have he' := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * (δ : ℝ))] at he'
  refine ⟨g, hg, himage, ?_, ?_, ?_, hcover⟩
  · intro y hy
    apply (hg0 y hy).trans
    change 64 * η * t ≤ 256000 * (δ : ℝ) * s
    nlinarith [mul_le_mul_of_nonneg_right hη ht.le]
  · intro y hy
    apply (hg1 y hy).trans
    change (B / 2) * η ≤ 2 * B * δ
    nlinarith [mul_le_mul_of_nonneg_left hη hB]
  · intro y hy
    apply (hg2 y hy).trans
    change B * η / t ≤ 4 * B * δ / t
    apply div_le_div_of_nonneg_right _ ht.le
    nlinarith [mul_le_mul_of_nonneg_left hη hB]

end Reifenberg.CutoffData
