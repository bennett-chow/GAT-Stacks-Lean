/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTwoMaxima

/-! # A signed cutoff estimate for the differentiated energy -/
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

/-- A squared cutoff consumes one negative derivative square.
The small coefficient of the quadratic energy is unchanged. -/
def nativeDiscCutoffEnergyContract : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (e : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X) (z : X)
    (ρ Y : ℝ → X → ℝ) (t k p K C δ J : ℝ),
    let U := fun r x => (ρ r x) ^ 2 * Y r x
    let R := nativeMetricTrace e z
    1 ≤ K → 0 ≤ C → 0 < Y t z →
    ContDiffAt ℝ ∞ (ρ t) z → ContDiffAt ℝ ∞ (Y t) z →
    HasDerivAt (fun r => ρ r z) k t → HasDerivAt (fun r => Y r z) p t →
    |ρ t z| ≤ K → |k + R (ρ t)| ≤ K →
    (∑ i, (fderiv ℝ (ρ t) z (e i)) ^ 2) ≤ K →
    (∑ i, (fderiv ℝ (Y t) z (e i)) ^ 2) ≤ 4 * Y t z * J →
    p + R (Y t) ≤ C * (1 + Y t z) + δ * (Y t z) ^ 2 - J →
    ContDiffAt ℝ ∞ (U t) z ∧ ∃ d, HasDerivAt (fun r => U r z) d t ∧
      d + R (U t) ≤ (C + K ^ 2 * C + 2 * K ^ 2 + 16 * K) * (1 + Y t z) +
        δ * U t z * Y t z

private theorem energy_mixed {n : ℕ} (r u J K : ℝ) (x y : Fin n → ℝ)
    (hu : 0 < u) (hx : (∑ i, x i ^ 2) ≤ K) (hy : (∑ i, y i ^ 2) ≤ 4 * u * J) :
    -(2 * ∑ i, (r * x i + r * x i) * y i) ≤ r ^ 2 * J + 16 * K * u := by
  have hs : 0 ≤ r ^ 2 * (∑ i, y i ^ 2) + 64 * u ^ 2 * (∑ i, x i ^ 2) +
      8 * u * (∑ i, (r * x i + r * x i) * y i) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun i _ => by linarith only [sq_nonneg (r * y i + 8 * u * x i)]
  apply le_of_mul_le_mul_left _ hu
  linarith only [hs, mul_le_mul_of_nonneg_left hy (sq_nonneg r),
    mul_le_mul_of_nonneg_left hx (sq_nonneg u)]

private theorem energy_product (r u k p a b j l K C δ J : ℝ)
    (hu : 0 < u) (hC : 0 ≤ C) (hr : |r| ≤ K) (hk : |k + a| ≤ K) (hj : 0 ≤ j)
    (hl : -(2 * l) ≤ r ^ 2 * J + 16 * K * u)
    (hp : p + b ≤ C * (1 + u) + δ * u ^ 2 - J) :
    (k * r + r * k) * u + r * r * p +
      (r * r * b + u * (r * a + r * a - 2 * j) - 2 * l) ≤
      (C + K ^ 2 * C + 2 * K ^ 2 + 16 * K) * (1 + u) + δ * (r * r * u) * u := by
  have hK := (abs_nonneg r).trans hr
  have hr₂ : r ^ 2 ≤ K ^ 2 := sq_le_sq.mpr (hr.trans (le_abs_self _))
  have hm : r * (k + a) ≤ K ^ 2 := by
    rw [sq]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hr hk (abs_nonneg _) hK)
  linarith only [hl, mul_le_mul_of_nonneg_left hp (sq_nonneg r),
    mul_le_mul_of_nonneg_right hr₂ (show 0 ≤ C * (1 + u) by positivity),
    mul_le_mul_of_nonneg_right hm hu.le, mul_nonneg hu.le hj,
    show 0 ≤ C * (1 + u) by positivity, sq_nonneg K, hK]

/-- Use the negative trace on the two cutoff factors first,
then absorb the mixed term in the same frame. -/
theorem native_disc_cutoff_energy : nativeDiscCutoffEnergyContract := by
  intro X _ _ e z ρ Y t k p K C δ J U R _ hC hy hr hs dk dp hb hd hx hg hp
  simp only [U, sq (ρ _ _)]
  refine ⟨(hr.mul hr).mul hs, _, ((dk.mul dk).mul dp), ?_⟩
  change _ + nativeMetricTrace e z ((ρ t * ρ t) * Y t) ≤ _
  rw [native_trace_product X e z (ρ t * ρ t) (Y t) (hr.mul hr) hs,
    native_trace_product X e z (ρ t) (ρ t) hr hr,
    fderiv_mul (hr.differentiableAt (by simp)) (hr.differentiableAt (by simp))]
  simp only [Pi.mul_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  have hm := energy_mixed (ρ t z) (Y t z) J K (fun i => fderiv ℝ (ρ t) z (e i))
    (fun i => fderiv ℝ (Y t) z (e i)) hy hx hg
  exact energy_product _ _ _ _ _ _ _ _ K C δ J hy hC hb hd
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) hm hp

end DifferentialGeometry.PDE.RicciFlow
end
