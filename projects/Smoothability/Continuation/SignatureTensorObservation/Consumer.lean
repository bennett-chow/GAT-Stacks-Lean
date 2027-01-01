import Continuation.SignatureTensorObservation.All

/-! A finite collection of smooth two-forms distinguishes any two alternating fiber values. -/
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle IndexTheory
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

example (g : SmoothRiemannianMetric I M) :
    ∃ t : Finset (DifferentialForm I M 2), ∀ (x : M)
      (v w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ B ∈ t, (twoFormMetricData g x).inner v (B x) = (twoFormMetricData g x).inner w (B x)) →
        v = w := by
  obtain ⟨t, ht⟩ := exists_finset_twoFormMetric_observations g
  refine ⟨t, fun x v w h => ?_⟩
  have hh := ht x (v - w)
  have hz (B) (hB : B ∈ t) : (twoFormMetricData g x).inner (v - w) (B x) = 0 := by
    change ((twoFormMetricData g x).flat (v - w)) (B x) = 0
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact h B hB
  have ht0 : (∑ B ∈ t, ((twoFormMetricData g x).inner (v - w) (B x))^2) = 0 :=
    Finset.sum_eq_zero fun B hB => by rw [hz B hB, zero_pow (by decide : 2 ≠ 0)]
  rw [ht0, mul_zero] at hh
  exact sub_eq_zero.mp (((twoFormMetricData g x).inner_self_eq_zero_iff _).mp
    (le_antisymm hh ((twoFormMetricData g x).nonneg _)))
