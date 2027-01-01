/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.RoundHeat
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.TensorHeat
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.TensorBlocks
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Product

/-! # The component exponents and the cylinder tensor norm

The mixed and tangential modes of the Lichnerowicz heat equation on the
shrinking round cylinder have damping 2 and 6 on the fixed unit link.
Together with the scalar spectral gap, the norm changes of the covariant
slots give the exponent `-1/4` in Brendle's Lemma 4.1 and Law's Proposition 3.4.
-/

noncomputable section
open Set Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
namespace BryantLaw

private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp [LinkAmbient]⟩
local notation "g₃" => roundLinkMetric
local notation "CovField" => Tensor0SField (I := 𝓡 3) (M := RoundLink) (n := ∞)

/-- The two non-scalar heat modes on the actual round link, with the initial
bound given at the usual reference time one-half. The trace-free condition for
the second mode is used to obtain its equation and plays no role in its estimate. -/
theorem shrinking_round_tensor_mode_bounds (σ : ℝ → CovField 1) (k : ℝ → CovField 2)
    {T B : ℝ} (hT : 1 / 2 ≤ T) (hT' : T < 1) (hB : 0 ≤ B)
    (hσc : ContinuousOn (fun p : ℝ × RoundLink => normSq0S g₃ p.2 1 (σ p.1 p.2))
      (Icc (1 / 2) T ×ˢ univ))
    (hkc : ContinuousOn (fun p : ℝ × RoundLink => normSq0S g₃ p.2 2 (k p.1 p.2))
      (Icc (1 / 2) T ×ˢ univ))
    (hσ : SolvesDampedTensorHeat g₃ σ 2 (1 / 2) T (fun t => (4 * (1 - t))⁻¹))
    (hk : SolvesDampedTensorHeat g₃ k 6 (1 / 2) T (fun t => (4 * (1 - t))⁻¹))
    (hσ₀ : ∀ x, Real.sqrt (normSq0S g₃ x 1 (σ (1 / 2) x)) ≤ B)
    (hk₀ : ∀ x, Real.sqrt (normSq0S g₃ x 2 (k (1 / 2) x)) ≤ B) (x : RoundLink) :
    Real.sqrt (normSq0S g₃ x 1 (σ T x)) ≤ B * (2 * (1 - T)) ^ (1 / 2 : ℝ) ∧
    Real.sqrt (normSq0S g₃ x 2 (k T x)) ≤ B * (2 * (1 - T)) ^ (3 / 2 : ℝ) := by
  constructor
  · convert shrinking_link_tensor_heat_bound g₃ σ hT hT' hB hσc hσ hσ₀ x using 2
    ring_nf
  · convert shrinking_link_tensor_heat_bound g₃ k hT hT' hB hkc hk hk₀ x using 2
    ring_nf

private theorem cylinder_norm_arithmetic {d B F H S Z : ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hB : 0 ≤ B) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (hhor : H ≤ 3 * B * d ^ (3 / 4 : ℝ)) (hmix : S ≤ B * d ^ (1 / 2 : ℝ))
    (hax : |Z| ≤ B)
    (hnorm : F = ((4 * d)⁻¹) ^ 2 * H ^ 2 + 2 * (4 * d)⁻¹ * S ^ 2 + Z ^ 2) :
    Real.sqrt F ≤ 2 * B * d ^ (-1 / 4 : ℝ) := by
  let r := d ^ (1 / 4 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hd _
  have hr₁ : r ≤ 1 := Real.rpow_le_one hd.le hd₁ (by norm_num)
  have hpow (j : ℕ) : d ^ ((1 / 4 : ℝ) * j) = r ^ j := by
    rw [Real.rpow_mul hd.le, Real.rpow_natCast]
  have h₃ : d ^ (3 / 4 : ℝ) = r ^ 3 := by
    convert hpow 3 using 2
    norm_num
  have h₂ : d ^ (1 / 2 : ℝ) = r ^ 2 := by
    convert hpow 2 using 2
    norm_num
  have h₄ : d = r ^ 4 := by simpa using hpow 4
  rw [h₃] at hhor
  rw [h₂] at hmix
  rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.rpow_neg hd.le]
  change Real.sqrt F ≤ 2 * B * r⁻¹
  apply (Real.sqrt_le_left (by positivity)).mpr
  rw [hnorm]
  have hA := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH hhor 2) (sq_nonneg (4 * d)⁻¹)
  have hM := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS hmix 2)
    (show 0 ≤ 2 * (4 * d)⁻¹ by positivity)
  have hZ : Z ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg hB] using hax)
  apply (add_le_add (add_le_add hA hM) hZ).trans
  rw [h₄]
  field_simp [hr.ne']
  nlinarith only [sq_nonneg B, mul_nonneg (sq_nonneg B)
    (sub_nonneg.mpr (pow_le_one₀ hr.le hr₁ (n := 2)))]

/-- A tensor with the four cylinder component bounds has norm at most
`2 B (1-t)^(-1/4)` after subtraction of the constant Ricci mode. Here
`φ` denotes the centered trace coefficient of the remaining tensor. -/
theorem shrinking_round_cylinder_norm_bound {t B φ χ : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hB : 0 ≤ B) (x : RoundLink) (z : ℝ)
    (T : Tensor0SSpace 2 ((𝓡 3).prod 𝓘(ℝ)) (x, z))
    (k : Tensor0SSpace 2 (𝓡 3) x) (σ : Tensor0SSpace 1 (𝓡 3) x)
    (hhor : ∀ v w : TangentSpace (𝓡 3) x,
      T (vec2 (I := (𝓡 3).prod 𝓘(ℝ)) (v, 0) (w, 0)) =
        (φ • metricTensor0S g₃ x + k) (vec2 (I := 𝓡 3) v w))
    (hmix : ∀ v : TangentSpace (𝓡 3) x,
      T (vec2 (I := (𝓡 3).prod 𝓘(ℝ)) (v, 0) (0, 1)) = σ (fun _ => v) ∧
      T (vec2 (I := (𝓡 3).prod 𝓘(ℝ)) (0, 1) (v, 0)) = σ (fun _ => v))
    (hax : T (vec2 (I := (𝓡 3).prod 𝓘(ℝ)) (0, 1) (0, 1)) = χ)
    (hφ : |φ| ≤ B * (1 - t) ^ (3 / 4 : ℝ))
    (hk : Real.sqrt (normSq0S g₃ x 2 k) ≤ B * (1 - t) ^ (3 / 2 : ℝ))
    (hσ : Real.sqrt (normSq0S g₃ x 1 σ) ≤ B * (1 - t) ^ (1 / 2 : ℝ))
    (hχ : |χ| ≤ B) :
    Real.sqrt (normSq0S (cylinderMetric (scaleMetric (4 * (1 - t))
      (mul_pos (by norm_num) (sub_pos.mpr ht')) g₃)) (x, z) 2 T) ≤
      2 * B * (1 - t) ^ (-1 / 4 : ℝ) := by
  let d := 1 - t
  let K := φ • metricTensor0S g₃ x + k
  have hd : 0 < d := sub_pos.mpr ht'
  have hd₁ : d ≤ 1 := sub_le_self _ ht
  obtain ⟨e, he⟩ := Tensor0SBundle.exists_orthonormal_basis g₃ x
  have hi := metricInverseInBasis_of_orthonormal g₃ e he
  have hK := sqrt_normSq0S_add_le g₃ (φ • metricTensor0S g₃ x) k e hi
  have hg : normSq0S g₃ x 2 (metricTensor0S g₃ x) = 3 := by
    rw [normSq0S_metricTensor0S_eq_card g₃ e _ hi]
    simp only [Fintype.card_fin]
    change (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3
    simp
  rw [sqrt_normSq0S_smul, hg] at hK
  refine cylinder_norm_arithmetic (d := d) hd hd₁ hB (Real.sqrt_nonneg (normSq0S g₃ x 2 K))
    (Real.sqrt_nonneg _) ?_ hσ hχ ?_
  · have hpow := Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num : (3 / 4 : ℝ) ≤ 3 / 2)
    have hsqrt : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    change Real.sqrt (normSq0S g₃ x 2 K) ≤ |φ| * Real.sqrt 3 + Real.sqrt (normSq0S g₃ x 2 k) at hK
    change |φ| ≤ B * d ^ (3 / 4 : ℝ) at hφ
    nlinarith only [hK, mul_le_mul hφ hsqrt (Real.sqrt_nonneg _)
      (mul_nonneg hB (Real.rpow_nonneg hd.le _)), hk.trans (mul_le_mul_of_nonneg_left hpow hB)]
  · rw [Real.sq_sqrt (normSq0S_nonneg ..), Real.sq_sqrt (normSq0S_nonneg ..)]
    exact normSq_cylinder_blocks g₃ (mul_pos (by norm_num) hd) x z T K σ χ hhor hmix hax

end BryantLaw
