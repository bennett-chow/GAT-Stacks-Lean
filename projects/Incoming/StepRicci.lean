/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import MetricTraceInputs

/-! # Contract the Ricci step in the current metric -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)

omit [FiniteDimensional ℂ F] in
/-- The contraction is taken in the current frame. This accounts for
both occurrences of the inverse of the new metric. -/
theorem step_ricci [T2Space G] (g₀ g : SmoothRiemannianMetric I G) (h : SmoothRiemannianMetric J B)
    (f : G → B) (τ : ℝ)
    (step : ∀ x v w, 2 * τ * ricciTensorBilin g x v w = g₀.inner x v w - g.inner x v w)
    (x : G) : 2 * τ * sourceRicci g h f x = previousTrace g₀ g h f x - markedTrace g h f x := by
  unfold sourceRicci previousTrace markedTrace energy
  simp only [Finset.mul_sum, ← mul_assoc, step, sub_mul, Finset.sum_sub_distrib]
  simp [frame_orthonormal, ite_mul]

end MMPCheck.Projective
end
