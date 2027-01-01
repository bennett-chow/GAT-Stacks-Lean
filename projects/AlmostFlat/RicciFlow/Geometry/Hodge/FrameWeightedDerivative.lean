/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameWeightedTest
/-!
# Derivative bound for the actual nonlinear coefficient test

The smooth test r ^ q u has squared derivative bounded by
2(1+4q ^ 2) r ^ (2q) times the original coefficient derivative energy.
The estimate holds for every real power and has no output-cardinality loss.
No metric, measure, PDE, or derivative of geometric coefficients is assumed.
-/
noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : Type*} [Fintype σ]

/-- The derivative of the actual weighted finite-array test has a polynomial power bound. -/
theorem weightedCoefficientDerivative_sq_le
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (u : σ → C^∞⟮I, M; ℝ⟯) (ε : ℝ) (hε : 0 < ε) (q : ℝ) (x : M) :
    ∑ a, (directionalDerivative Y (regularizedCoefficientPower u ε hε q * u a) x) ^ 2 ≤
      2 * (1 + 4 * q ^ 2) * regularizedCoefficientNormSq u ε x ^ (2 * q) *
        ∑ a, (directionalDerivative Y (u a) x) ^ 2 := by
  let r := regularizedCoefficientNormSq u ε x
  let w := regularizedCoefficientPower u ε hε q
  let a := ∑ i, (directionalDerivative Y (u i) x) ^ 2
  let c := ∑ i, (u i x) ^ 2
  have hr : 0 < r := by
    dsimp only [r]
    rw [regularizedCoefficientNormSq_apply]
    exact add_pos_of_pos_of_nonneg hε (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have ha : 0 ≤ a := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hc : 0 ≤ c := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcr : c ≤ r := by
    dsimp only [r]
    rw [regularizedCoefficientNormSq_apply]
    dsimp only [c]
    linarith
  have hd := regularizedCoefficientPower_derivative_sq_le Y u ε hε (2 * q - 1) x
  have he : (2 * q - 1 + 1) / 2 = q := by ring
  rw [he] at hd
  change (directionalDerivative Y w x) ^ 2 ≤ (2 * q - 1 + 1) ^ 2 * r ^ (2 * q - 1) * a at hd
  have hp : r ^ (2 * q - 1) * r = r ^ (2 * q) := by
    calc
      _ = r ^ (2 * q - 1) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ ((2 * q - 1) + 1) := (Real.rpow_add hr _ _).symm
      _ = _ := by congr 1; ring
  have hb : (directionalDerivative Y w x) ^ 2 * c ≤ 4 * q ^ 2 * r ^ (2 * q) * a := by
    calc
      _ ≤ (directionalDerivative Y w x) ^ 2 * r :=
        mul_le_mul_of_nonneg_left hcr (sq_nonneg _)
      _ ≤ ((2 * q - 1 + 1) ^ 2 * r ^ (2 * q - 1) * a) * r :=
        mul_le_mul_of_nonneg_right hd hr.le
      _ = 4 * q ^ 2 * (r ^ (2 * q - 1) * r) * a := by ring
      _ = _ := by rw [hp]
  have hw : (w x) ^ 2 = r ^ (2 * q) := by
    change (r ^ q) ^ 2 = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    ring
  have hs : (∑ i, (directionalDerivative Y (w * u i) x) ^ 2) ≤
      2 * (w x) ^ 2 * a + 2 * (directionalDerivative Y w x) ^ 2 * c := by
    calc
      _ ≤ ∑ i, (2 * (w x) ^ 2 * (directionalDerivative Y (u i) x) ^ 2 +
          2 * (directionalDerivative Y w x) ^ 2 * (u i x) ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        have hm : directionalDerivative Y (w * u i) x =
            w x * directionalDerivative Y (u i) x + u i x * directionalDerivative Y w x := by
          change mvfderiv I (fun y => w y * u i y) x (Y x) = _
          rw [mvfderiv_mul_apply w.mdifferentiableAt (u i).mdifferentiableAt]
          rfl
        rw [hm]
        nlinarith [sq_nonneg (w x * directionalDerivative Y (u i) x -
          u i x * directionalDerivative Y w x)]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hw] at hs
  change (∑ i, (directionalDerivative Y (w * u i) x) ^ 2) ≤ _
  calc
    _ ≤ 2 * r ^ (2 * q) * a + 2 * (directionalDerivative Y w x) ^ 2 * c := hs
    _ ≤ 2 * r ^ (2 * q) * a + 2 * (4 * q ^ 2 * r ^ (2 * q) * a) := by linarith
    _ = _ := by ring
end DifferentialGeometry.Geometry.Hodge.Frame
