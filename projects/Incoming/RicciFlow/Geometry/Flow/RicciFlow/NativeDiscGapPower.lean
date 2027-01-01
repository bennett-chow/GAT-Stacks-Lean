/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPuncturedBox

/-! # Quadratic heat and gradient control at the support exponent -/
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

open scoped BoundedContinuousFunction

/-- The real dimension gives the gap power. Keep the gradient
term of reverse Poincaré for every bounded continuous source. -/
def nativeDiscGapPowerContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (a T d : ℝ) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    let g := S.family.metric
    let μ := fun s => riemannianVolumeMeasure II M (g s)
    1 < d →
    (∀ s ∈ Ico a T, ∀ f : M →ᵇ ℝ, ∀ t ∈ Ioo s T, ∀ x,
      2 * (t - s) * normGradSqFun (g t) (P s t f) x ≤
        P s t (f * f) x - P s t f x ^ 2) →
    ∃ q : ℝ, 1 < q ∧ 1 - 1 / q = 1 / d ∧ q / (q - 1) = d ∧
      ∀ K : ℝ, (∀ s ∈ Ico a T, ∀ f : M →ᵇ ℝ, (∀ x, 0 ≤ f x) → ∀ t ∈ Ioo s T, ∀ x,
        P s t f x ≤ K / (t - s) ^ (q / (q - 1)) * ∫ y, f y ∂μ s) →
      ∀ s ∈ Ico a T, ∀ f : M →ᵇ ℝ, ∀ t ∈ Ioo s T, ∀ x,
        (t - s) ^ d * (P s t f x ^ 2 +
          2 * (t - s) * normGradSqFun (g t) (P s t f) x) ≤ K * ∫ y, f y ^ 2 ∂μ s

/-- Use the square as the nonnegative source. The same power
of the gap controls the square and the scaled gradient together. -/
theorem native_disc_gap_power {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscGapPowerContract S := by
  intro a T d P g μ hd hv
  let q := d / (d - 1)
  have hd' : 0 < d - 1 := sub_pos.mpr hd
  have hd₀ : 0 < d := zero_lt_one.trans hd
  have hq : 1 < q := (one_lt_div hd').mpr (sub_lt_self d one_pos)
  have hs : 1 - 1 / q = 1 / d := by
    dsimp only [q]
    field_simp
    ring
  have he : q / (q - 1) = d := by
    rw [div_eq_iff (sub_pos.mpr hq).ne']
    dsimp only [q]
    field_simp
    ring
  refine ⟨q, hq, hs, he, ?_⟩
  intro K hK s hss f t ht x
  have hk := hK s hss (f * f) (fun y => mul_self_nonneg (f y)) t ht x
  rw [he, div_mul_eq_mul_div] at hk
  have hpos : 0 < (t - s) ^ d := Real.rpow_pos_of_pos (sub_pos.mpr ht.1) _
  have hvar := hv s hss f t ht x
  have hsum := (le_sub_iff_add_le'.mp hvar).trans hk
  have heq : (fun y => (f * f) y) = fun y => f y ^ 2 := funext fun _ => (sq _).symm
  rw [heq] at hsum
  exact (le_div_iff₀' hpos).mp hsum

end DifferentialGeometry.PDE.RicciFlow
end
