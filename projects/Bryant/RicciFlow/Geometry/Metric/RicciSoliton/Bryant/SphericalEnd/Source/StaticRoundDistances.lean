/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticProductDistance
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeMeasuredTriangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Intrinsic and Euclidean chord distances on a shrinking round cylinder -/
open Set Metric MeasureTheory Real Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped NNReal ENNReal Topology Manifold ContDiff RealInnerProductSpace
namespace BryantBlueprint.SphericalEnd
noncomputable section
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private local instance : ConnectedSpace RoundLink := Subtype.connectedSpace
  (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
    (by simp : 1 < Module.finrank ℝ (Euc 4)))
    0 (by norm_num : 0 ≤ (1 : ℝ)))

def sphereAngle (x y : RoundLink) : ℝ := arccos ⟪(x : Euc 4), (y : Euc 4)⟫
def sliceRadius (t : Iio (0 : ℝ)) : ℝ := √(-4 * (t : ℝ))
def roundCylinderLength (t : Iio (0 : ℝ)) (x y : RoundCylinder) : ℝ :=
  (cylinderSliceEDist t x y).toReal

theorem sliceRadius_pos (t : Iio (0 : ℝ)) : 0 < sliceRadius t :=
  Real.sqrt_pos.mpr (by linarith [show (t : ℝ) < 0 from t.2])

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Exact squared distance on the metric used by the native round tangent. -/
theorem roundCylinderLength_sq (t : Iio (0 : ℝ)) (x y : RoundCylinder) :
    roundCylinderLength t x y ^ 2 =
      (sliceRadius t * sphereAngle x.1 y.1) ^ 2 + (x.2 - y.2) ^ 2 := by
  let G := scaleMetric (-4 * (t : ℝ)) (by linarith [show (t : ℝ) < 0 from t.2])
    (roundMetric (E := Euc 4) (n := 3))
  have hs : (riemannianEDistOf G x.1 y.1).toReal = sliceRadius t * sphereAngle x.1 y.1 := by
    dsimp only [G, sliceRadius, sphereAngle]
    rw [edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      round_length_distance_eq_arccos]
  have hz : riemannianEDistOf (euclideanMetric (E := ℝ)) x.2 y.2 = edist x.2 y.2 :=
    (IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ)) x.2 y.2).symm
  change (riemannianEDistOf (Metric.cylinderMetric G) x y).toReal ^ 2 = _
  apply le_antisymm
  · simpa only [hs] using cylinderLength_sq_le G x y
  · have h := factor_lengths_sq_le_product G (euclideanMetric (E := ℝ)) x y
    rw [hs, hz, ← dist_edist, Real.dist_eq, sq_abs] at h
    exact h

private theorem angle_cos (p q : RoundLink) :
    cos (sphereAngle p q) = ⟪(p : Euc 4), (q : Euc 4)⟫ := by
  have h := abs_real_inner_le_norm (p : Euc 4) (q : Euc 4)
  rw [norm_eq_of_mem_sphere p, norm_eq_of_mem_sphere q, mul_one, abs_le] at h
  exact Real.cos_arccos h.1 h.2

/-- The ambient chord of a unit-sphere arc. -/
theorem roundLink_chord_eq (p q : RoundLink) :
    dist (p : Euc 4) (q : Euc 4) = 2 * sin (sphereAngle p q / 2) := by
  let θ := sphereAngle p q / 2
  have hθ : 2 * θ = sphereAngle p q := by dsimp [θ]; ring
  have hx := angle_cos p q
  rw [← hθ, Real.cos_two_mul] at hx
  have hs : 0 ≤ sin θ := Real.sin_nonneg_of_nonneg_of_le_pi
    (div_nonneg (Real.arccos_nonneg _) (by norm_num)) (by
      dsimp [θ, sphereAngle]
      linarith [Real.arccos_le_pi ⟪(p : Euc 4), (q : Euc 4)⟫, Real.pi_pos])
  have hsq : dist (p : Euc 4) (q : Euc 4) ^ 2 = (2 * sin θ) ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, norm_eq_of_mem_sphere p, norm_eq_of_mem_sphere q]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  exact (sq_eq_sq₀ dist_nonneg (by linarith : 0 ≤ 2 * sin θ)).mp hsq

private theorem angle_chord_upper (p q : RoundLink) : dist (p : Euc 4) (q : Euc 4) ≤
    sphereAngle p q := by
  rw [roundLink_chord_eq]
  have hx : 0 ≤ sphereAngle p q / 2 := div_nonneg (Real.arccos_nonneg _) (by norm_num)
  linarith [Real.sin_le hx]

private theorem angle_chord_lower (p q : RoundLink) (h : sphereAngle p q ≤ 1) :
    (9 / 10) * sphereAngle p q ≤ dist (p : Euc 4) (q : Euc 4) := by
  rw [roundLink_chord_eq]
  let x := sphereAngle p q / 2
  have hx : 0 ≤ x := div_nonneg (Real.arccos_nonneg _) (by norm_num)
  have hb : x ≤ 1/2 := by dsimp [x]; linarith
  have hs := Real.sin_ge_sub_cube hx
  have hsq := pow_le_pow_left₀ hx hb 2
  have hcube := mul_le_mul_of_nonneg_right hsq hx
  change 9 / 10 * sphereAngle p q ≤ 2 * sin x
  have he : sphereAngle p q = 2 * x := by dsimp [x]; ring
  rw [he]
  nlinarith

/-- Squared distance of the two product points in the flat ambient
Hilbert space after embedding each slice sphere with its given radius. -/
def cylinderChordSq (t : Iio (0 : ℝ)) (x y : RoundCylinder) : ℝ :=
  (sliceRadius t * dist (x.1 : Euc 4) (y.1 : Euc 4)) ^ 2 + (x.2 - y.2) ^ 2

theorem cylinderChordSq_le_intrinsic (t : Iio (0 : ℝ)) (x y : RoundCylinder) :
    cylinderChordSq t x y ≤ roundCylinderLength t x y ^ 2 := by
  rw [roundCylinderLength_sq]
  apply add_le_add _ le_rfl
  apply pow_le_pow_left₀ (mul_nonneg (sliceRadius_pos t).le dist_nonneg)
  exact mul_le_mul_of_nonneg_left (angle_chord_upper _ _) (sliceRadius_pos t).le

theorem intrinsic_le_chordSq_locally (t : Iio (0 : ℝ)) (x y : RoundCylinder)
    (h : roundCylinderLength t x y ≤ sliceRadius t) :
    (9 / 10) ^ 2 * roundCylinderLength t x y ^ 2 ≤ cylinderChordSq t x y := by
  have ht := sliceRadius_pos t
  have hlen := roundCylinderLength_sq t x y
  have htheta : sphereAngle x.1 y.1 ≤ 1 := by
    have hnon : 0 ≤ sliceRadius t * sphereAngle x.1 y.1 :=
      mul_nonneg ht.le (Real.arccos_nonneg _)
    have hsq := pow_le_pow_left₀ (show 0 ≤ roundCylinderLength t x y from ENNReal.toReal_nonneg) h 2
    have hle : sliceRadius t * sphereAngle x.1 y.1 ≤ sliceRadius t := by
      nlinarith [sq_nonneg (x.2 - y.2)]
    exact (le_of_mul_le_mul_left (hle.trans_eq (mul_one _).symm) ht)
  have hc := mul_le_mul_of_nonneg_left (angle_chord_lower _ _ htheta) ht.le
  have hn : 0 ≤ sliceRadius t * (9 / 10 * sphereAngle x.1 y.1) :=
    mul_nonneg ht.le (mul_nonneg (by norm_num) (Real.arccos_nonneg _))
  have hsq := pow_le_pow_left₀ hn hc 2
  rw [hlen]
  unfold cylinderChordSq
  nlinarith [sq_nonneg (x.2 - y.2)]

end
end BryantBlueprint.SphericalEnd
