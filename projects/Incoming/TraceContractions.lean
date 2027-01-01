/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import MetricTraceRows

/-! # The first directional square and the sharp later trace contraction -/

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

omit [FiniteDimensional ℂ F] in
/-- Diagonal sum of the marked metric in the current real frame. -/
theorem marked_diagonal (g : SmoothRiemannianMetric I G) (h : SmoothRiemannianMetric J B)
    (f : G → B) (x : G) :
    ∑ i, h.inner (f x) (mfderiv I J f x (frame g x i)) (mfderiv I J f x (frame g x i)) =
      markedTrace g h f x := by
  unfold markedTrace energy
  ring

/-- Retain the diagonal squares at the first node before using the dimension. -/
theorem first_diagonal (g₀ g : SmoothRiemannianMetric I G) (h : SmoothRiemannianMetric J B)
    (f : G → B) (x : G) (a : ℝ) (ha : 0 < a)
    (bound : ∀ v, a * h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤
      g₀.inner x v v) :
    a * ∑ i, (h.inner (f x) (mfderiv I J f x (frame g x i))
      (mfderiv I J f x (frame g x i))) ^ 2 ≤ previousTrace g₀ g h f x := by
  let P := (h.inner (f x)).bilinearComp (mfderiv I J f x) (mfderiv I J f x)
  let r := traceRow g h f x
  have lower : a * (∑ b, P (r b) (r b)) ≤ ∑ b, g₀.inner x (r b) (r b) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => bound (r b)
  unfold r at lower
  erw [trace_row_sum g h f x P, trace_row_sum g h f x (g₀.inner x)] at lower
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ha.le) lower
  refine Finset.sum_le_sum fun i _ => ?_
  change P (frame g x i) (frame g x i) ^ 2 ≤
    ∑ j, P (frame g x i) (frame g x j) * P (frame g x i) (frame g x j)
  simp_rw [← pow_two]
  exact Finset.single_le_sum (f := fun j => P (frame g x i) (frame g x j) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-- Pair the new and old lifts of the very same covectors in the old metric.
The factor from the real dimension is needed only on the initial step. -/
theorem trace_contractions (g₀ g : SmoothRiemannianMetric I G)
    (h : SmoothRiemannianMetric J B) (f : G → B) : TraceContractions g₀ g h f := by
  intro x σ S Z
  refine ⟨fun v => SchwarzPotential.pullbackValue_le_energy g h f x v, ?_, ?_⟩
  · intro a ha bound
    have diag := first_diagonal g₀ g h f x a ha bound
    have cs : S ^ 2 ≤ (n : ℝ) * ∑ i, (σ (frame g x i)) ^ 2 := by
      unfold S
      rw [← marked_diagonal]
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun _ : Fin n => (1 : ℝ)) (fun i => σ (frame g x i))
    refine (mul_le_mul_of_nonneg_left cs ha.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left diag (Nat.cast_nonneg _)
  · have total (k : SmoothRiemannianMetric I G) :
        ∑ b, k.inner x (traceRow k h f x b) (traceRow k h f x b) =
          markedTrace k h f x := by
      rw [trace_row_sum, ← marked_diagonal]
      simp [frame_orthonormal, ite_mul]
    have old : ∑ b, g₀.inner x (traceRow g h f x b) (traceRow g h f x b) = Z :=
      trace_row_sum g h f x (g₀.inner x)
    have cross : ∑ b, g₀.inner x (traceRow g₀ h f x b) (traceRow g h f x b) = S := by
      refine Eq.trans ?_ (total g)
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [trace_row_pair, trace_row_pair]
    rw [← cross, ← old, ← total g₀, mul_comm]
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun _ _ => metric_inner_self_nonneg g₀ x _)
      (fun _ _ => metric_inner_self_nonneg g₀ x _)
      (fun _ _ => g₀.metric_inner_cauchy_schwarz_sq x _ _)

end MMPCheck.Projective
end
