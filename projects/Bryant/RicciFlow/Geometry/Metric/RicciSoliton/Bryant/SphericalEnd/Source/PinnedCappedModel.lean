/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedNormingModel

/-! # One fixed smooth family for globally capped distances on a round slab -/
noncomputable section
open Set DifferentialGeometry Real
open scoped RealInnerProductSpace
namespace BryantBlueprint.SphericalEnd

private theorem monotone_saturated_gap (k : ℝ → ℝ) (hm : Monotone k)
    {a : ℝ} (ha : 0 ≤ a) (hfix : EqOn k id (Icc (-a) a)) {x y : ℝ}
    (hx : x ≤ -a) (hy : a ≤ y) : 2*a ≤ k y - k x := by
  have h₁ := hm hx
  have h₂ := hm hy
  have haa := neg_le_self ha
  rw [hfix ⟨le_rfl,haa⟩] at h₁
  rw [hfix ⟨haa,le_rfl⟩] at h₂
  dsimp only [id_eq] at h₁ h₂
  linarith

/-- A member of a fixed bounded smooth family dominates the truncated distance
between *any* pair. The family is globally 1-Lipschitz for all parameters
used, and the translated height coordinate is centered at the axial midpoint. -/
theorem RoundNormingProfiles.norms_capped {B : ℝ} (P : RoundNormingProfiles B) (hB : 0 < B)
    (t : Iio (0 : ℝ)) (hR : B ≤ sliceRadius t * (π / 4)) (p q : RoundCylinder) :
    ∃ (ξ : RoundLink) (c₁ c₂ : ℝ), c₁^2+c₂^2 ≤ 1 ∧
      let U := roundPlacementTest P.angular P.height (sliceRadius t) c₁ c₂ ((p.2+q.2)/2) ξ
      (∀ x y, |U x - U y| ≤ roundCylinderLength t x y) ∧
        min (roundCylinderLength t p q) B ≤ U q - U p := by
  by_cases hα : sphereAngle p.1 q.1 ≤ π/4
  · by_cases hz : |p.2-q.2| ≤ 2*B
    · obtain ⟨ξ,c₁,c₂,hc,hl,he⟩ := P.norms_short t p q hα hz
      exact ⟨ξ,c₁,c₂,hc,hl,he ▸ min_le_left _ _⟩
    have hl (c : ℝ) (hc : c^2 ≤ 1) := roundPlacementTest_dist_le _ _ _ P.angular_eq
      P.lip_latitude P.lip_height t (c₁ := 0) (c₂ := c) (by simpa using hc) ((p.2+q.2)/2) p.1
    rcases le_total p.2 q.2 with hpq | hpq
    · rw [abs_of_nonpos (sub_nonpos.mpr hpq)] at hz
      have hg := monotone_saturated_gap P.height P.monotone_height hB.le P.height_fix
        (x := p.2-(p.2+q.2)/2) (y := q.2-(p.2+q.2)/2) (by linarith) (by linarith)
      refine ⟨p.1,0,1,by norm_num,hl 1 (by norm_num),(min_le_right _ _).trans ?_⟩
      simpa [roundPlacementTest] using (show B ≤ _ by linarith only [hg,hB])
    · rw [abs_of_nonneg (sub_nonneg.mpr hpq)] at hz
      have hg := monotone_saturated_gap P.height P.monotone_height hB.le P.height_fix
        (x := q.2-(p.2+q.2)/2) (y := p.2-(p.2+q.2)/2) (by linarith) (by linarith)
      refine ⟨p.1,0,-1,by norm_num,hl (-1) (by norm_num),(min_le_right _ _).trans ?_⟩
      simp only [roundPlacementTest,zero_mul,neg_one_mul,zero_add]
      linarith only [hg,hB]
  have he : p.1 ≠ q.1 := by
    intro h
    apply hα
    rw [h]
    simp only [sphereAngle,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,arccos_one]
    positivity
  obtain ⟨ξ,hp,hq⟩ := exists_roundLink_opposite_latitudes p.1 q.1 he
  have hg := monotone_saturated_gap P.latitude P.monotone_latitude
    (by positivity : 0 ≤ π/8) P.latitude_fix (x := -(sphereAngle p.1 q.1/2))
    (y := sphereAngle p.1 q.1/2) (by linarith) (by linarith)
  refine ⟨ξ,1,0,by norm_num,roundPlacementTest_dist_le _ _ _ P.angular_eq P.lip_latitude
    P.lip_height t (by norm_num : (1:ℝ)^2+0^2 ≤ 1) _ ξ,(min_le_right _ _).trans ?_⟩
  simp only [roundPlacementTest,one_mul,zero_mul,add_zero,P.angular_eq,hp,hq]
  have hh := mul_le_mul_of_nonneg_left hg (sliceRadius_pos t).le
  rw [show 2*(π/8) = π/4 by ring] at hh
  linarith only [hh,hR]

/-- An unbounded axial location of a smooth model marking can be replaced by
a bounded real parameter on any bounded window of carrier axial coordinates. -/
theorem RoundNormingProfiles.clip_offset {B : ℝ} (P : RoundNormingProfiles B) (hB : 0 ≤ B)
    {Z : ℝ} (hZ : 0 ≤ Z) (h : ℝ) :
    ∃ c : ℝ, |c| ≤ 2*B+Z ∧ ∀ z, |z| ≤ Z → P.height (z+h) = P.height (z+c) := by
  let L := 2*B+Z
  have hL : 0 ≤ L := by dsimp [L]; linarith
  rcases le_total h (-L) with h₁ | h₁
  · refine ⟨-L,(abs_neg L).trans_le (by rw [abs_of_nonneg hL]),fun z hz => ?_⟩
    have hu := (abs_le.mp hz).2
    have ha : z+h ∈ Iic (-(2*B)) := by dsimp [L] at h₁; rw [mem_Iic]; linarith only [hu,h₁]
    have hb : z+(-L) ∈ Iic (-(2*B)) := by dsimp [L]; rw [mem_Iic]; linarith only [hu]
    exact (P.height_left ha).trans (P.height_left hb).symm
  rcases le_total L h with h₂ | h₂
  · refine ⟨L,(abs_of_nonneg hL).le,fun z hz => ?_⟩
    have hl := (abs_le.mp hz).1
    have ha : z+h ∈ Ici (2*B) := by dsimp [L] at h₂; rw [mem_Ici]; linarith only [hl,h₂]
    have hb : z+L ∈ Ici (2*B) := by dsimp [L]; rw [mem_Ici]; linarith only [hl]
    exact (P.height_right ha).trans (P.height_right hb).symm
  exact ⟨h,abs_le.mpr ⟨h₁,h₂⟩,fun _ _ => rfl⟩

end BryantBlueprint.SphericalEnd
