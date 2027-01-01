import IndexTheory.Geometry.MetricFormPairing
import IndexTheory.Geometry.MetricHodgeStarEndomorphism
import IndexTheory.Analysis.TwoFormHeatKernel
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # Star traces of small two-form fibre operators

The metric star endomorphism is a fibrewise isometry of the exterior metric,
so composing it with an operator that is small for the tensor fibre metric
gives a trace bounded by the fibre dimension times that size. This is the
finite-dimensional step that converts a kernel remainder into a trace remainder.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

namespace IndexTheory

private theorem abs_trace_le_of_norm_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (A : F →ₗ[ℝ] F) {δ : ℝ}
    (hA : ∀ v, ‖A v‖ ≤ δ * ‖v‖) :
    |LinearMap.trace ℝ F A| ≤ Module.finrank ℝ F * δ := by
  let b := stdOrthonormalBasis ℝ F
  rw [LinearMap.trace_eq_sum_inner A b]
  have hterm (i : Fin (Module.finrank ℝ F)) : |inner ℝ (b i) (A (b i))| ≤ δ := by
    have h1 := abs_real_inner_le_norm (b i) (A (b i))
    have h2 := hA (b i)
    rw [b.orthonormal.1 i] at h1 h2
    linarith
  calc |∑ i, inner ℝ (b i) (A (b i))| ≤ ∑ i, |inner ℝ (b i) (A (b i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ F), δ := Finset.sum_le_sum fun i _ => hterm i
    _ = Module.finrank ℝ F * δ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

/-- The metric star endomorphism preserves the exterior inner product in each
fibre, for arbitrary alternating covectors and not only values of smooth forms. -/
theorem metricExteriorInnerAt_hodgeStarTwoFormEndomorphism
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (a b : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x (metricHodgeStarTwoFormEndomorphism g o x a)
      (metricHodgeStarTwoFormEndomorphism g o x b) = metricExteriorInnerAt g x a b := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  let S := exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
    (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x) o.dimension_eq.symm
  let u := (exteriorPower.musicalEquiv 2).symm a
  let v := (exteriorPower.musicalEquiv 2).symm b
  have h := metric_hodgeStar_isSymmetric g o x u (S v)
  change ⟪S u, S v⟫ = ⟪u, S (S v)⟫ at h
  have hs : S (S v) = v := metric_hodgeStar_apply_twice g o x v
  rw [hs] at h
  rw [metricHodgeStarTwoFormEndomorphism_apply, metricHodgeStarTwoFormEndomorphism_apply]
  unfold metricExteriorInnerAt
  erw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  exact h

omit [T2Space M] in
private theorem fiber_inner_exterior (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

/-- The metric star endomorphism is an isometry of the tensor fibre metric. -/
theorem twoFormMetricData_inner_hodgeStarTwoFormEndomorphism
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (a b : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner (metricHodgeStarTwoFormEndomorphism g o x a)
      (metricHodgeStarTwoFormEndomorphism g o x b) = (twoFormMetricData g x).inner a b := by
  rw [fiber_inner_exterior, fiber_inner_exterior,
    metricExteriorInnerAt_hodgeStarTwoFormEndomorphism]

/-- If a fibre operator is bounded by `δ` for the tensor fibre metric, then its
star trace is bounded by the fibre dimension times `δ`. -/
theorem abs_trace_hodgeStar_comp_le_of_fiber_bound
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (T : (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hT : ∀ a, (twoFormMetricData g x).inner (T a) (T a) ≤
      δ ^ 2 * (twoFormMetricData g x).inner a a) :
    |LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
      ((metricHodgeStarTwoFormEndomorphism g o x).comp T).toLinearMap| ≤
      Module.finrank ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) * δ := by
  let F := TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ
  let D := twoFormMetricData g x
  let : NormedAddCommGroup F := D.toNormedAddCommGroupOfTopology
  let : SeminormedAddCommGroup F := D.toNormedAddCommGroupOfTopology.toSeminormedAddCommGroup
  let : InnerProductSpace ℝ F := D.toInnerProductSpaceOfTopology
  have hn (v : F) : ‖v‖ ^ 2 = D.inner v v := by
    rw [← real_inner_self_eq_norm_sq]
    rfl
  apply abs_trace_le_of_norm_le
  intro a
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mp
  rw [mul_pow, hn, hn]
  change D.inner (metricHodgeStarTwoFormEndomorphism g o x (T a))
    (metricHodgeStarTwoFormEndomorphism g o x (T a)) ≤ _
  rw [twoFormMetricData_inner_hodgeStarTwoFormEndomorphism]
  exact hT a

end IndexTheory
