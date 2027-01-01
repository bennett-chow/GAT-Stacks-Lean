/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFlatTrace
import DifferentialGeometry.Geometry.Operator.Laplacian.Comparison
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import DifferentialGeometry.Geometry.Operator.Restriction

/-! # Spatial Laplacian comparison with the squared weight -/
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

/-- A squared weight on the energy costs exactly twice its
logarithmic Laplacian at a point of contact. -/
def nativeDiscTouchLapContract (g : SmoothRiemannianMetric II M) : Prop :=
  ∀ (x : M) (d e Q : M → ℝ),
    let u := Real.log ∘ d
    let A := fun y => Real.log (1 + e y)
    let U := fun y => Real.log (1 + Q y)
    let Δ := laplacian (LeviCivita g) g
    ContMDiffAt II 𝓘(ℝ) ∞ u x → ContMDiffAt II 𝓘(ℝ) ∞ A x →
    ContMDiffAt II 𝓘(ℝ) ∞ U x → d x = 1 → Q x = e x →
    (∀ᶠ y in 𝓝 x, 1 ≤ d y ∧ 0 ≤ e y ∧ e y ≤ d y ^ 2 * Q y) →
    Δ A x - 2 * Δ u x ≤ Δ U x

omit [T2Space M] [SigmaCompactSpace M] in
/-- The flat logarithm minus two copies of the weight touches
from below. The spatial minimum gives the required sign. -/
theorem native_disc_touch_lap (g : SmoothRiemannianMetric II M) :
    nativeDiscTouchLapContract g := by
  intro x d e Q u A U Δ hu hA hU hd he h
  have hmin : IsLocalMin (fun y => U y - (A y - u y - u y)) x := by
    filter_upwards [h] with y hy
    change U x - (A x - u x - u x) ≤ U y - (A y - u y - u y)
    have hu₀ : u x = 0 := by simp only [u, Function.comp_apply, hd, Real.log_one]
    have hx : U x = A x := by simp only [U, A, he]
    have hd' : 0 < d y := zero_lt_one.trans_le hy.1
    have hd₂ : (1 : ℝ) ≤ d y ^ 2 := one_le_pow₀ hy.1
    have he' : 0 < 1 + e y := add_pos_of_pos_of_nonneg one_pos hy.2.1
    have hle : 1 + e y ≤ d y ^ 2 * (1 + Q y) := by
      rw [mul_add, mul_one]
      exact add_le_add hd₂ hy.2.2
    have hp : 0 < 1 + Q y := pos_of_mul_pos_right (he'.trans_le hle) (sq_nonneg _)
    have hm := Real.log_le_log he' hle
    rw [Real.log_mul (pow_ne_zero 2 hd'.ne') hp.ne', Real.log_pow] at hm
    rw [hu₀, hx]
    change A y ≤ (2 : ℕ) * Real.log (d y) + U y at hm
    norm_num only [Nat.cast_ofNat] at hm
    change A y ≤ 2 * u y + U y at hm
    linarith only [hm]
  have hc : IsMetricCompatible (LeviCivita g) g := by
    simpa only [LeviCivita] using leviCivitaConnectionOfMetric_isMetricCompatible g
  have h₂ := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hlap := laplacian_le_of_isLocalMin_sub (LeviCivita g) g hc
    BoundarylessManifold.isInteriorPoint (hU.of_le h₂) (((hA.sub hu).sub hu).of_le h₂) hmin
  rw [laplacian_sub_at_of_contMDiffAt _ _ (hA.sub hu) hu,
    laplacian_sub_at_of_contMDiffAt _ _ hA hu] at hlap
  unfold Δ
  linarith only [hlap]

end DifferentialGeometry.PDE.RicciFlow
end
