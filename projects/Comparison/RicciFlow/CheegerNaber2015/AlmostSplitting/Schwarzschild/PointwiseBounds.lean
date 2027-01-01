/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.Radial

/-! # Spectral and Hessian estimates used in the Schwarzschild splitting triple -/

noncomputable section

namespace DifferentialGeometry.Schwarzschild

theorem tangential_sq_sub_radialFactor {m r : ℝ} (hr : 0 < r) :
    (amplitude m r / r) ^ 2 - radialFactor m r = m ^ 2 / (4 * r ^ 2) := by
  unfold amplitude radialFactor; field_simp; ring

theorem amplitude_spectral_bounds {m r : ℝ} (hm : 0 < m) (hr : m ≤ r) :
    0 ≤ radialFactor m r ∧ radialFactor m r ≤ (amplitude m r / r) ^ 2 ∧
      (amplitude m r / r) ^ 2 ≤ 1 := by
  have hr' := hm.trans_le hr
  refine ⟨(radialFactor_mem_unitInterval hm hr).1,?_,?_⟩
  · apply sub_nonneg.mp
    rw [tangential_sq_sub_radialFactor hr']; positivity
  · have hpos : 0 ≤ amplitude m r := by unfold amplitude; linarith
    have hle : amplitude m r / r ≤ 1 := (div_le_one hr').mpr (by unfold amplitude; linarith)
    nlinarith [(sq_le_sq₀ (div_nonneg hpos hr'.le) zero_le_one).mpr hle]

/-- The radial eigenvalue and the two tangential eigenvalues applied to
the orthonormal components of any unit covector. -/
theorem unperturbed_direction_gradient_sq_le {m r a b c : ℝ} (hm : 0 < m) (hr : m ≤ r)
    (hunit : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    radialFactor m r * a ^ 2 + (amplitude m r / r) ^ 2 * (b ^ 2 + c ^ 2) ≤ 1 := by
  have h := amplitude_spectral_bounds hm hr
  calc
    _ ≤ 1 * a ^ 2 + 1 * (b ^ 2 + c ^ 2) := add_le_add
      (mul_le_mul_of_nonneg_right (h.2.1.trans h.2.2) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right h.2.2 (by positivity))
    _ = _ := by linarith

/-- Bilinear Gram error for any two unit covectors in the spherical
frame. Cauchy–Schwarz gives the sharp deficit m/r. -/
theorem unperturbed_gram_error_le {m r a b c A B C : ℝ} (hm : 0 < m) (hr : m ≤ r)
    (hunit : a ^ 2 + b ^ 2 + c ^ 2 = 1) (hUnit : A ^ 2 + B ^ 2 + C ^ 2 = 1) :
    |radialFactor m r * (a*A) + (amplitude m r / r) ^ 2 * (b*B + c*C) -
      (a*A + b*B + c*C)| ≤ m / r := by
  have hr' := hm.trans_le hr
  have h := amplitude_spectral_bounds hm hr
  let α := 1 - radialFactor m r
  let β := 1 - (amplitude m r / r) ^ 2
  have hα : α = m/r := by dsimp [α,radialFactor]; ring
  have hβ : 0 ≤ β := sub_nonneg.mpr h.2.2
  have hβα : β ≤ α := by dsimp [α,β]; linarith [h.2.1]
  have hbs : |b*B + c*C| ≤ |b| * |B| + |c| * |C| := by
    simpa only [abs_mul] using abs_add_le (b*B) (c*C)
  have hcs : |a| * |A| + |b| * |B| + |c| * |C| ≤ 1 := by
    nlinarith [sq_nonneg (|a| - |A|), sq_nonneg (|b| - |B|), sq_nonneg (|c| - |C|),
      sq_abs a,sq_abs b,sq_abs c,sq_abs A,sq_abs B,sq_abs C]
  rw [show radialFactor m r * (a*A) + (amplitude m r / r) ^ 2 * (b*B+c*C) -
    (a*A+b*B+c*C) = -(α*(a*A) + β*(b*B+c*C)) by dsimp [α,β]; ring,abs_neg]
  apply (abs_add_le _ _).trans
  rw [abs_mul α,abs_of_nonneg (hβ.trans hβα),abs_mul β,abs_of_nonneg hβ,abs_mul a]
  calc
    _ ≤ α * (|a| * |A|) + α * (|b| * |B| + |c| * |C|) :=
      add_le_add_right (mul_le_mul hβα hbs (abs_nonneg _) (hβ.trans hβα)) _
    _ = α * (|a| * |A| + |b| * |B| + |c| * |C|) := by ring
    _ ≤ _ := by rw [← hα]; simpa only [mul_one] using mul_le_mul_of_nonneg_left hcs (hβ.trans hβα)

/-- Squared Frobenius norm for the explicit Hessian of an unperturbed
component in the original orthonormal polar frame. -/
def modeHessianSq (m r a b c : ℝ) :=
  (m / (2 * r ^ 2)) ^ 2 * (4 * a ^ 2 + 2 * radialFactor m r * (b ^ 2 + c ^ 2))

theorem modeHessianSq_le {m r a b c : ℝ} (hm : 0 < m) (hr : m ≤ r)
    (hunit : a ^ 2 + b ^ 2 + c ^ 2 = 1) : modeHessianSq m r a b c ≤ (m / r ^ 2) ^ 2 := by
  have h := mul_le_mul_of_nonneg_right (radialFactor_mem_unitInterval hm hr).2
    (show 0 ≤ b ^ 2 + c ^ 2 by positivity)
  have hinner : 4*a^2 + 2*radialFactor m r*(b^2+c^2) ≤ 4 := by nlinarith [sq_nonneg b,sq_nonneg c]
  apply (mul_le_mul_of_nonneg_left hinner (sq_nonneg _)).trans_eq
  ring

theorem primitive_hessian_diagonal_bounds {m r : ℝ} (hm : 0 < m) (hr : m ≤ r) :
    let d := primitiveSlope m r
    let A := radialFactor m r * (2/3 * (1 - m^2/r^2)) + m/r^2*d/2
    let B := m/r^2*d/2
    let C := radialFactor m r*d/r
    0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ A^2 + B^2 + 2*C^2 ≤ 16 := by
  dsimp only
  have hr' := hm.trans_le hr
  have hf := radialFactor_mem_unitInterval hm hr
  have hd := primitiveSlope_bounds hm hr
  have he : 0 ≤ 1 - m^2/r^2 := sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hr')).mpr
    ((sq_le_sq₀ hm.le hr'.le).mpr hr))
  have he' : 1 - m^2/r^2 ≤ 1 := sub_le_self _ (by positivity)
  have hA := mul_nonneg hf.1 (mul_nonneg (by norm_num : (0:ℝ)≤2/3) he)
  have hB := div_nonneg (mul_nonneg (div_nonneg hm.le (sq_nonneg r)) hd.1) (by norm_num : (0:ℝ)≤2)
  have hC := div_nonneg (mul_nonneg hf.1 hd.1) hr'.le
  have hA' := mul_le_mul hf.2 (mul_le_mul_of_nonneg_left he' (by norm_num : (0:ℝ)≤2/3))
    (mul_nonneg (by norm_num) he) zero_le_one
  have hB' : m/r^2 * primitiveSlope m r / 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hd.2 (show 0 ≤ m/r^2 by positivity)
    field_simp [hr'.ne'] at h ⊢
    nlinarith [mul_le_mul_of_nonneg_right hr hr'.le]
  have hC' : radialFactor m r * primitiveSlope m r / r ≤ 2 := by
    apply (div_le_iff₀ hr').mpr
    exact (mul_le_mul_of_nonneg_right hf.2 hd.1).trans (by simpa using hd.2)
  refine ⟨add_nonneg hA hB,hB,hC,?_⟩
  have hA'' : radialFactor m r * (2/3 * (1 - m^2/r^2)) + m/r^2 * primitiveSlope m r / 2 ≤ 2 := by
    linarith
  nlinarith only [(sq_le_sq₀ (add_nonneg hA hB) (by norm_num)).mpr hA'',
    (sq_le_sq₀ hB zero_le_one).mpr hB',(sq_le_sq₀ hC (by norm_num)).mpr hC']

end DifferentialGeometry.Schwarzschild
