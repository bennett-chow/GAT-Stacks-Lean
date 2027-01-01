import DerivativeTerms

/-! Chern's local formula in positive even dimension. -/
noncomputable section
set_option maxHeartbeats 3200000
open Bundle Manifold Module DifferentialGeometry Equiv Equiv.Perm
open DifferentialGeometry.MetricUnitTangent DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators

namespace IndexTheory.EvenRank
variable {n m : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)
local notation "SFiber" => (Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)


private theorem normal_factor (k : ℕ) (A B : ℝ) (hd : n+1 = 2*m) (hk : k < m) :
    1/(2^k : ℝ) * (A + ((n-2*k : ℕ) : ℝ) * B / 2) =
    1/(2^k : ℝ) * A -
      (2*((m-k-1 : ℕ) : ℝ)+1)/(2*((k : ℝ)+1)) *
        (1/(2^(k+1) : ℝ) * (-2 * ((k : ℝ)+1) * B)) := by
  rw [show n-2*k = 2*(m-k-1)+1 by omega,Nat.cast_add,Nat.cast_mul,Nat.cast_two,
    Nat.cast_one,pow_succ]
  have hp : (k : ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

/-- Every coefficient is obtained from the derivative of the explicit
polynomial on the metric unit tangent bundle. -/
theorem chern_step [NeZero n] (hd : n+1 = 2*m)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n+1))
    (k : ℕ) (hk : k < m) (p : MetricUnitTangent g) (X : Fin (n+1) → TangentSpace SModel p) :
    DifferentialForm.exteriorDerivative (numerator k g o) p X =
      mixed k g o p X -
        (2*((m-k-1 : ℕ) : ℝ)+1)/(2*((k : ℝ)+1)) * mixed (k+1) g o p X := by
  have h : 2*k+1 < n+1 := by omega
  erw [derivative_skew k g o p X,tensor_sum k (by omega),all_curve_terms k h,
    normalize_mixed,normalize_mixed,reduce_normal k h]
  exact normal_factor k _ _ hd hk

/-- The local transgression equation for Chern's angular form. -/
theorem angular_transgression (hd : n+1 = 2*m)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n+1)) :
    DifferentialForm.exteriorDerivative (angular m g o) =
      -DifferentialForm.pullback (projection g) (projection g).contMDiff (euler m g o) := by
  let : NeZero n := ⟨by omega⟩
  exact transgression_of_recurrence hd g o (chern_step hd g o)
end IndexTheory.EvenRank
