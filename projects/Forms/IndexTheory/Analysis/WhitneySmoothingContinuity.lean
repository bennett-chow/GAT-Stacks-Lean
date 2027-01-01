import IndexTheory.Geometry.WhitneyFormMetricBound
import IndexTheory.Geometry.WhitneyFormSection
import Mathlib.Topology.EMetricSpace.Lipschitz

/-! # Joint continuity of bounded linear families of smooth forms -/
noncomputable section
open Bundle Manifold Set Filter Topology DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.Whitney.Data
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (W : IndexTheory.Whitney.Data E M)

/-- A linear family of smooth forms with a uniform Whitney norm bound is jointly
continuous in its normed input and the point of the manifold. -/
theorem continuous_formVec_family_of_bound {k : ℕ}
    (S : F →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M k) {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ (f : F) (x : M), ‖W.formVec k (S f) x‖ ≤ C * ‖f‖) :
    Continuous (fun q : F × M => W.formVec k (S q.1) q.2) := by
  apply continuous_prod_of_continuous_lipschitzWith _ ⟨C, hC⟩
  · intro f
    exact W.continuous_formVec k (S f)
  · intro x
    apply LipschitzWith.of_dist_le_mul
    intro f h
    rw [dist_eq_norm, dist_eq_norm]
    have he : W.formVec k (S (f - h)) x =
        W.formVec k (S f) x - W.formVec k (S h) x := by
      change W.ι k x (S (f - h) x) = W.ι k x (S f x) - W.ι k x (S h x)
      rw [map_sub, DifferentialForm.sub_apply]
      change W.ι k x ((S f) x + (-1 : ℝ) • (S h) x) = _
      apply ContinuousAlternatingMap.ext
      intro v
      change (S f x) (fun i => W.P x (v i)) +
        (-1 : ℝ) * (S h x) (fun i => W.P x (v i)) =
        (S f x) (fun i => W.P x (v i)) - (S h x) (fun i => W.P x (v i))
      ring
    rw [← he]
    exact hS (f - h) x

/-- On a compact manifold, a uniform intrinsic metric bound suffices for the
joint continuity of a linear family of smooth forms in Whitney coordinates. -/
theorem continuous_formVec_family_of_metric_bound [FiniteDimensional ℝ E] [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {k : ℕ}
    (S : F →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M k) {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ (f : F) (x : M), metricExteriorInnerAt g x (S f x) (S f x) ≤
      (C * ‖f‖) ^ 2) :
    Continuous (fun q : F × M => W.formVec k (S q.1) q.2) := by
  obtain ⟨A, hA, hι⟩ := W.exists_norm_ι_le g k
  apply W.continuous_formVec_family_of_bound S (mul_nonneg hA hC)
  intro f x
  have hs : Real.sqrt (metricExteriorInnerAt g x (S f x) (S f x)) ≤ C * ‖f‖ :=
    Real.sqrt_le_iff.mpr ⟨mul_nonneg hC (norm_nonneg _), hS f x⟩
  exact ((hι x (S f x)).trans (mul_le_mul_of_nonneg_left hs hA)).trans_eq (by ring)

end IndexTheory.Whitney.Data
