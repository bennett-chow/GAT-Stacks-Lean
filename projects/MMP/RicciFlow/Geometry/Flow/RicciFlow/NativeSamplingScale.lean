/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeMarkedLimit

/-! # Polynomial choice of the marking scale -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

open UniformSpace

/-- Choose the inner integer power before the constants and the radius.
The background mass is controlled by a squared error at the inner scale. -/
def nativeSamplingScaleContract : Prop :=
  ∀ (k Q : ℕ) (θ : ℝ), 0 < θ →
    ∃ A : ℕ, 1 < A ∧ ∀ c D C : ℝ, 0 < c → 0 ≤ D → 0 ≤ C →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ m b : ℝ, 0 ≤ m →
        b ≤ D * m ^ θ → r ^ 2 * m ≤ C * (r ^ A) ^ 2 →
        b < c * (r ^ k / 2) ^ Q

/-- Leave a full power of the outer radius after both the change
of measure and the comparison with the ball mass. -/
theorem native_sampling_scale : nativeSamplingScaleContract := by
  intro k Q θ hθ
  obtain ⟨n, hn⟩ := exists_nat_gt (((k * Q + 1 : ℕ) : ℝ) / θ)
  have hn' := (div_lt_iff₀ hθ).mp hn
  refine ⟨n + 2, by omega, ?_⟩
  intro c D C hc hD hC
  have ht₀ : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht : Tendsto (fun r : ℝ => D * C ^ θ * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht₀.const_mul (D * C ^ θ)
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one,
    ht.eventually_lt_const (show 0 < c / 2 ^ Q by positivity)] with r hr hr' hsmall
  have hr₀ : 0 < r := hr
  have hr₁ : r ≤ 1 := hr'.2.le
  intro m b hm hb hmass
  have hm' : m ≤ C * r ^ n := by
    apply le_of_mul_le_mul_left _ (pow_pos hr₀ 2)
    refine hmass.trans ?_
    rw [← pow_mul]
    calc
      _ ≤ C * r ^ (n + 2) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr₀.le hr₁ (by omega)) hC
      _ = r ^ 2 * (C * r ^ n) := by rw [pow_add]; ring
  have hp := Real.rpow_le_rpow_of_exponent_ge hr₀ hr₁ hn'.le
  rw [Real.rpow_natCast_mul hr₀.le, Real.rpow_natCast] at hp
  calc
    b ≤ D * (C * r ^ n) ^ θ := hb.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm hm' hθ.le) hD)
    _ = D * C ^ θ * (r ^ n) ^ θ := by rw [Real.mul_rpow hC (by positivity), mul_assoc]
    _ ≤ D * C ^ θ * r ^ (k * Q + 1) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = D * C ^ θ * r * (r ^ k) ^ Q := by rw [pow_succ, pow_mul]; ring
    _ < c / 2 ^ Q * (r ^ k) ^ Q := mul_lt_mul_of_pos_right hsmall (by positivity)
    _ = c * (r ^ k / 2) ^ Q := by rw [div_pow]; ring

end DifferentialGeometry.PDE.RicciFlow
end
