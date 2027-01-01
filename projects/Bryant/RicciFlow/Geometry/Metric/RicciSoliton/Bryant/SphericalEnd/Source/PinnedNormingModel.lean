/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedLatitude
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedSaturation

/-! # Bounded smooth families that norm short round cylinder segments exactly -/
noncomputable section
open Set DifferentialGeometry Real
open scoped RealInnerProductSpace ContDiff
namespace BryantBlueprint.SphericalEnd

/-- A linear combination of a saturated latitude and centered saturated
axial height. All spatial variables use the single marked model slice. -/
def roundPlacementTest (g k : ℝ → ℝ) (R c₁ c₂ m : ℝ) (ξ : RoundLink) (p : RoundCylinder) : ℝ :=
  c₁ * R * g ⟪(ξ : Euc 4), (p.1 : Euc 4)⟫ + c₂ * k (p.2 - m)

private theorem latitude_norms_pair (g k : ℝ → ℝ) (he : ∀ x, g x = k (arcsin x))
    (hfix : EqOn k id (Icc (-(π / 8)) (π / 8)))
    (x y : RoundLink) (hxy : sphereAngle x y ≤ π / 4) :
    ∃ ξ : RoundLink, g ⟪(ξ : Euc 4), (y : Euc 4)⟫ - g ⟪(ξ : Euc 4), (x : Euc 4)⟫ =
      sphereAngle x y := by
  by_cases h : x = y
  · subst y
    exact ⟨x,by simp [sphereAngle,norm_eq_of_mem_sphere]⟩
  obtain ⟨ξ,hx,hy⟩ := exists_roundLink_opposite_latitudes x y h
  have h₀ : 0 ≤ sphereAngle x y := arccos_nonneg _
  have hm : -(sphereAngle x y / 2) ∈ Icc (-(π / 8)) (π / 8) := ⟨by linarith,by linarith⟩
  have hp : sphereAngle x y / 2 ∈ Icc (-(π / 8)) (π / 8) := ⟨by linarith,by linarith⟩
  exact ⟨ξ,by rw [he,he,hy,hx,hfix hm,hfix hp]; dsimp; ring⟩

/-- Every member of this family with coefficient vector in the unit ball
is a global metric contraction on the indicated cylinder. -/
theorem roundPlacementTest_dist_le (g k l : ℝ → ℝ) (he : ∀ x, g x = l (arcsin x))
    (hl : LipschitzWith 1 l) (hk : LipschitzWith 1 k) (t : Iio (0 : ℝ))
    {c₁ c₂ : ℝ} (hc : c₁ ^ 2 + c₂ ^ 2 ≤ 1) (m : ℝ) (ξ : RoundLink) (p q : RoundCylinder) :
    |roundPlacementTest g k (sliceRadius t) c₁ c₂ m ξ p -
      roundPlacementTest g k (sliceRadius t) c₁ c₂ m ξ q| ≤ roundCylinderLength t p q := by
  let a := g ⟪(ξ : Euc 4), (p.1 : Euc 4)⟫ - g ⟪(ξ : Euc 4), (q.1 : Euc 4)⟫
  let b := k (p.2 - m) - k (q.2 - m)
  let R := sliceRadius t
  have ha : |a| ≤ sphereAngle p.1 q.1 := by
    dsimp only [a]
    rw [he,he]
    exact (show |l _ - l _| ≤ |arcsin _ - arcsin _| by
      simpa only [Real.dist_eq, NNReal.coe_one,one_mul] using hl.dist_le_mul _ _).trans
      (abs_latitude_sub_le_angle ξ p.1 q.1)
  have hb : |b| ≤ |p.2 - q.2| := by
    simpa only [b,Real.dist_eq,NNReal.coe_one,one_mul,sub_sub_sub_cancel_right]
      using hk.dist_le_mul (p.2-m) (q.2-m)
  have h₁ := pow_le_pow_left₀ (abs_nonneg a) ha 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg b) hb 2
  rw [sq_abs] at h₁
  rw [sq_abs,sq_abs] at h₂
  have hd : (R*a)^2+b^2 ≤ roundCylinderLength t p q ^ 2 := by
    rw [roundCylinderLength_sq]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg R),h₂]
  have hd' := mul_le_mul_of_nonneg_right hc (add_nonneg (sq_nonneg (R*a)) (sq_nonneg b))
  have hsq : (c₁*(R*a)+c₂*b)^2 ≤ roundCylinderLength t p q ^ 2 := by
    nlinarith only [sq_nonneg (c₁*b - c₂*(R*a)), hd, hd']
  rw [← sq_abs (c₁*(R*a)+c₂*b)] at hsq
  have heq : roundPlacementTest g k R c₁ c₂ m ξ p - roundPlacementTest g k R c₁ c₂ m ξ q =
      c₁*(R*a)+c₂*b := by dsimp [roundPlacementTest,a,b]; ring
  rw [heq]
  exact (sq_le_sq₀ (abs_nonneg _) ENNReal.toReal_nonneg).mp hsq

/-- The two scalar profiles are independent of the marked slice or the endpoints. -/
structure RoundNormingProfiles (B : ℝ) where
  angular : ℝ → ℝ
  latitude : ℝ → ℝ
  height : ℝ → ℝ
  smooth_angular : ContDiff ℝ ∞ angular
  smooth_height : ContDiff ℝ ∞ height
  lip_latitude : LipschitzWith 1 latitude
  monotone_latitude : Monotone latitude
  lip_height : LipschitzWith 1 height
  monotone_height : Monotone height
  angular_eq : ∀ x, angular x = latitude (arcsin x)
  latitude_fix : EqOn latitude id (Icc (-(π / 8)) (π / 8))
  height_fix : EqOn height id (Icc (-B) B)
  height_right : EqOn height (fun _ => height (2*B)) (Ici (2*B))
  height_left : EqOn height (fun _ => height (-(2*B))) (Iic (-(2*B)))
  bound_angular : ∀ x, |angular x| ≤ π / 4
  bound_height : ∀ x, |height x| ≤ 2 * B

theorem nonempty_roundNormingProfiles {B : ℝ} (hB : 0 < B) : Nonempty (RoundNormingProfiles B) := by
  obtain ⟨g,l,hg,hl,hlm,he,hfix,hgb⟩ := exists_smooth_latitude_function
  obtain ⟨k,hk,hkL,hkm,hkfix,hr,hl',hkb⟩ := exists_smooth_saturating_contraction hB
    (show B < 2*B by linarith)
  exact ⟨⟨g,l,k,hg,hk,hl,hlm,hkL,hkm,he,hfix,hkfix,hr,hl',hgb,hkb⟩⟩

/-- Exact norming by smooth contractions in the range where both saturations fix
the endpoint coordinates. -/
theorem RoundNormingProfiles.norms_short {B : ℝ} (P : RoundNormingProfiles B)
    (t : Iio (0 : ℝ)) (p q : RoundCylinder) (hα : sphereAngle p.1 q.1 ≤ π / 4)
    (hz : |p.2 - q.2| ≤ 2 * B) :
    ∃ (ξ : RoundLink) (c₁ c₂ : ℝ), c₁ ^ 2 + c₂ ^ 2 ≤ 1 ∧
      let U := roundPlacementTest P.angular P.height (sliceRadius t) c₁ c₂ ((p.2+q.2)/2) ξ
      (∀ x y, |U x - U y| ≤ roundCylinderLength t x y) ∧ U q - U p = roundCylinderLength t p q := by
  obtain ⟨ξ,hξ⟩ := latitude_norms_pair _ _ P.angular_eq P.latitude_fix p.1 q.1 hα
  let d := roundCylinderLength t p q
  let a := sliceRadius t * sphereAngle p.1 q.1
  let b := q.2-p.2
  have hsq : a^2+b^2 = d^2 := by
    rw [show d = _ from rfl,roundCylinderLength_sq]
    dsimp only [a,b]
    ring
  by_cases hd : d = 0
  · refine ⟨ξ,0,0,by norm_num,fun x y => ?_,?_⟩
    · simpa [roundPlacementTest] using
        (show 0 ≤ roundCylinderLength t x y from ENNReal.toReal_nonneg)
    · simpa [roundPlacementTest] using hd.symm
  have hunit : (a / d)^2 + (b / d)^2 = 1 := by
    field_simp [hd]
    exact hsq
  refine ⟨ξ,a/d,b/d,hunit.le,roundPlacementTest_dist_le _ _ _ P.angular_eq P.lip_latitude
    P.lip_height t hunit.le _ ξ,?_⟩
  have hb := abs_le.mp hz
  have hp : p.2-(p.2+q.2)/2 ∈ Icc (-B) B := ⟨by linarith only [hb.1],by linarith only [hb.2]⟩
  have hq : q.2-(p.2+q.2)/2 ∈ Icc (-B) B := ⟨by linarith only [hb.2],by linarith only [hb.1]⟩
  change roundPlacementTest _ _ _ _ _ _ _ _ - roundPlacementTest _ _ _ _ _ _ _ _ = d
  dsimp only [roundPlacementTest]
  rw [P.height_fix hp,P.height_fix hq]
  dsimp only [id_eq]
  have h := congrArg (fun z : ℝ => (a/d)*sliceRadius t*z) hξ
  field_simp [hd] at h ⊢
  dsimp only [a,b] at *
  nlinarith only [h,hsq]

end BryantBlueprint.SphericalEnd
