/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSquareRate

/-! # Absorbing the forcing in two consecutive squared norms -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open FCapacityCanonicalApproximation

/-- x and y are the two coordinate norms and j and k are
the roots of the two derivative squares. All constants are
chosen before the pointwise values. -/
def nativeDiscSystemAbsorptionContract : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∃ C a c : ℝ, 0 ≤ C ∧ 0 < a ∧ 0 < c ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ M * M → a * x ^ 2 ≤ 1 / 2) ∧
    ∀ x y d h j k p q : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ d → 0 ≤ h → 0 ≤ j → 0 ≤ k →
      x ≤ M * M → y ≤ M * d → d ≤ M * y → d ≤ M * M * j → h ≤ M * M * k →
      q ≤ 2 * x * (M * (M * (1 + d))) - 2 * j ^ 2 →
      p ≤ 2 * y * (M * (M * (1 + d ^ 2 + h))) - 2 * k ^ 2 →
      p ≤ C * (1 + y ^ 2) + a * c / 2 * (y ^ 2) ^ 2 - k ^ 2 ∧
        q ≤ C - c * y ^ 2

private theorem cubic_cost (M δ y : ℝ) (hd : 0 < δ) :
    2 * M ^ 4 * y ^ 3 ≤ δ * (y ^ 2) ^ 2 + (M ^ 4) ^ 2 / δ * y ^ 2 := by
  apply le_of_mul_le_mul_left _ hd
  have he : δ * ((M ^ 4) ^ 2 / δ) = (M ^ 4) ^ 2 :=
    mul_div_cancel₀ _ hd.ne'
  linarith only [sq_nonneg (δ * y ^ 2 - M ^ 4 * y), congrArg (fun t => t * y ^ 2) he]

private theorem higher_cost (M δ C y d h k : ℝ)
    (hd : 0 < δ) (hy : 0 ≤ y) (hu : 0 ≤ d)
    (hb : d ≤ M * y) (hh : h ≤ M * M * k)
    (hc : M ^ 4 + 1 + (M ^ 4) ^ 2 / δ + (M ^ 4) ^ 2 ≤ C) :
    2 * y * (M * (M * (1 + d ^ 2 + h))) - 2 * k ^ 2 ≤
      C * (1 + y ^ 2) + δ * (y ^ 2) ^ 2 - k ^ 2 := by
  have hx : d ^ 2 + h ≤ (M * y) ^ 2 + M * M * k :=
    add_le_add (pow_le_pow_left₀ hu hb 2) hh
  have h₁ : M ^ 4 ≤ C := by
    refine le_trans ?_ hc
    linarith only [show 0 ≤ (M ^ 4) ^ 2 / δ by positivity, sq_nonneg (M ^ 4)]
  have h₂ := mul_le_mul_of_nonneg_right hc (sq_nonneg y)
  linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ 2 * y * M ^ 2 by positivity),
    sq_nonneg (M ^ 2 - y), cubic_cost M δ y hd, sq_nonneg (M ^ 4 * y - k),
    h₁, h₂, mul_nonneg (show 0 ≤ M ^ 4 by positivity) (sq_nonneg y)]

private theorem lower_cost (M C x y d j : ℝ)
    (hm : 0 < M) (hy : 0 ≤ y) (hu : 0 ≤ d) (hx : x ≤ M * M)
    (hv : y ≤ M * d) (hb : d ≤ M * M * j) (hc : 2 * M ^ 4 + (M ^ 6) ^ 2 ≤ C) :
    2 * x * (M * (M * (1 + d))) - 2 * j ^ 2 ≤ C - 1 / (M ^ 3) ^ 2 * y ^ 2 := by
  have h₁ : y ≤ M ^ 3 * j := by
    linarith only [hv, mul_le_mul_of_nonneg_left hb hm.le]
  have h₂ : 1 / (M ^ 3) ^ 2 * y ^ 2 ≤ j ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ hy h₁ 2]
  have h₃ := mul_le_mul_of_nonneg_right hx (show 0 ≤ M * (M * (1 + d)) by positivity)
  linarith only [hc, h₂, h₃, mul_le_mul_of_nonneg_left hb (show 0 ≤ M ^ 4 by positivity),
    sq_nonneg (M ^ 6 - j)]

/-- Spend one of two derivative squares at each level and
choose the coefficient of the fourth power after the lower rate. -/
theorem native_disc_system_absorption : nativeDiscSystemAbsorptionContract := by
  intro M hM
  have hm := zero_lt_one.trans_le hM
  let a := 1 / (2 * (M * M) ^ 2)
  let c := 1 / (M ^ 3) ^ 2
  let δ := a * c / 2
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < δ := by unfold δ; positivity
  let C₁ := 2 * M ^ 4 + (M ^ 6) ^ 2
  let C₂ := M ^ 4 + 1 + (M ^ 4) ^ 2 / δ + (M ^ 4) ^ 2
  have hn : 0 ≤ C₁ := by unfold C₁; positivity
  refine ⟨max C₁ C₂, a, c, hn.trans (le_max_left _ _), ha, hc, ?_, ?_⟩
  · intro x hx h
    unfold a
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [pow_le_pow_left₀ hx h 2]
  intro x y d h j k p q _ hy hu _ _ _ hx hv hb hj hk hq hp
  exact ⟨hp.trans (higher_cost M δ _ y d h k hd hy hu hb hk (le_max_right C₁ C₂)),
    hq.trans (lower_cost M _ x y d j hm hy hu hx hv hj (le_max_left C₁ C₂))⟩

end DifferentialGeometry.PDE.RicciFlow
end
