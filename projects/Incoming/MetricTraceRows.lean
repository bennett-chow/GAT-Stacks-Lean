/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import MetricTraceInputs

/-! # Evaluate the same target covector in the two source metrics -/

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

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

local notation "n" => Module.finrank ℝ E
local notation "m" => Module.finrank ℝ F

/-- Raise the pullback of one target orthonormal covector in g. -/
def traceRow (g : SmoothRiemannianMetric I G) (h : SmoothRiemannianMetric J B)
    (f : G → B) (x : G) (a : Fin m) : TangentSpace I x :=
  ∑ i, h.inner (f x) (frame h (f x) a) (mfderiv I J f x (frame g x i)) • frame g x i

/-- The covector obtained on lowering is independent of the source metric. -/
theorem trace_row_pair (g : SmoothRiemannianMetric I G) (h : SmoothRiemannianMetric J B)
    (f : G → B) (x : G) (a : Fin m) (v : TangentSpace I x) :
    g.inner x (traceRow g h f x a) v =
      h.inner (f x) (frame h (f x) a) (mfderiv I J f x v) := by
  conv_rhs => rw [eq_sum_frame g x v]
  simp only [traceRow, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Contract any continuous bilinear form with the pullback of h. -/
theorem trace_row_sum (g : SmoothRiemannianMetric I G) (h : SmoothRiemannianMetric J B)
    (f : G → B) (x : G)
    (P : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    ∑ a, P (traceRow g h f x a) (traceRow g h f x a) =
      ∑ i, ∑ j, P (frame g x i) (frame g x j) *
        h.inner (f x) (mfderiv I J f x (frame g x i)) (mfderiv I J f x (frame g x j)) := by
  let u := fun i => mfderiv I J f x (frame g x i)
  let c := fun i a => h.inner (f x) (frame h (f x) a) (u i)
  have gram (i j) : h.inner (f x) (u i) (u j) = ∑ a, c i a * c j a := by
    conv_lhs => arg 1; rw [eq_sum_frame h (f x) (u i)]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    rfl
  have exp (a) : P (traceRow g h f x a) (traceRow g h f x a) =
      ∑ i, ∑ j, P (frame g x i) (frame g x j) * (c i a * c j a) := by
    simp only [traceRow, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [c, u]
    ring
  simp_rw [exp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← gram i j]

end MMPCheck.Projective
end
