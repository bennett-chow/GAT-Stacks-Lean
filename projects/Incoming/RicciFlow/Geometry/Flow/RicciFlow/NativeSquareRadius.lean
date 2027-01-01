/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSquareSupport

/-! # Uniform constants for the squared support estimate -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The threshold and constant depend only on the dimension,
trace coefficients and moment. The radius may depend on b. -/
def nativeSquareRadiusContract : Prop :=
  ∀ n γ D A : ℝ, 0 < n → 0 < γ → 0 ≤ D → 0 ≤ A →
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ b ∈ Ioc (0 : ℝ) a,
      ∃ r : ℝ, 0 < r ∧ D * r ≤ γ / 4 ∧ 2 * (1 + A) * Real.sqrt b ≤ r ^ n ∧
        r = γ / 2 * C * b ^ (1 / (2 * n))

/-- Take the power of the support mass that turns the low
branch into precisely the square root cost. The extra one
in the threshold also covers a zero lower order loss. -/
theorem native_square_radius : nativeSquareRadiusContract := by
  intro n γ D A hn hγ hD hA
  let K := (2 * (1 + A)) ^ (1 / n)
  let t := γ / (4 * (1 + D) * K)
  have hK : 0 < K := by unfold K; positivity
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t ^ (2 * n), K / (γ / 2), by positivity, by positivity, ?_⟩
  intro b hb
  have hb₀ := hb.1
  have hroot : b ^ (1 / (2 * n)) ≤ t := by
    have h := Real.rpow_le_rpow hb₀.le hb.2 (by positivity : 0 ≤ 1 / (2 * n))
    rwa [← Real.rpow_mul ht.le, mul_one_div_cancel (by positivity : 2 * n ≠ 0),
      Real.rpow_one] at h
  refine ⟨K * b ^ (1 / (2 * n)), by positivity, ?_, ?_, ?_⟩
  · calc
      _ ≤ (1 + D) * (K * t) :=
        mul_le_mul (le_add_of_nonneg_left zero_le_one)
          (mul_le_mul_of_nonneg_left hroot hK.le) (by positivity) (by positivity)
      _ = γ / 4 := by unfold t; field_simp
  · rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hb₀.le,
      show 1 / (2 * n) * n = 1 / 2 by field_simp, Real.sqrt_eq_rpow]
    unfold K
    rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * (1 + A)),
      one_div_mul_cancel hn.ne', Real.rpow_one]
  · rw [mul_div_cancel₀ K (by positivity : γ / 2 ≠ 0)]

end DifferentialGeometry.PDE.RicciFlow
end
