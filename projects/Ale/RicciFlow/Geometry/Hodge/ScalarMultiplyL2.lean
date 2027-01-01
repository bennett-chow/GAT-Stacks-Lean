/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.ScalarMultiply
import RicciFlow.Geometry.Hodge.L2Completion
import DifferentialGeometry.Tensor.Exterior.ZeroForm
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Adjoint
/-!
# Bounded multiplication by a fixed smooth form and its actual adjoint

Compactness bounds the actual normalized pointwise norm of a fixed smooth form.
The resulting bound is uniform in the scalar function, and extends genuine
smooth scalar multiplication to the geometric scalar L2 completion. Its Hilbert
adjoint on a smooth form is exactly the actual normalized metric contraction.

The construction preserves the existing alternating-map norm and uses actual
Riemannian integration. These are fixed-geometry bounds, not dimension-only or
collapse-uniform constants. No measurable-bundle L2 representation is assumed.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace
namespace DifferentialGeometry.DifferentialForm
open Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private theorem norm_zeroFormL2_sq (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) :
    ‖toFormL2 g 0 (zeroFormLinearEquiv.symm f)‖^2 =
      ∫ x, (f x)^2 ∂riemannianVolumeMeasure I M g := by
  rw [toFormL2_norm_sq, l2Pairing_apply]
  simp only [normalizedMetric_inner_zero]
  have he (x : M) : (zeroFormLinearEquiv.symm f x) 0 = f x :=
    congrArg (fun h : C^∞⟮I, M; ℝ⟯ => h x) (zeroFormLinearEquiv.apply_symm_apply f)
  simp only [he, pow_two]

/-- Multiplication by a fixed smooth form has a uniform scalar L2 bound. -/
theorem exists_scalarMultiplyL2_bound (g : SmoothRiemannianMetric I M)
    {k : ℕ} (α : DifferentialForm I M k) :
    ∃ C : ℝ, And (0 ≤ C) (∀ f : C^∞⟮I, M; ℝ⟯,
      ‖toFormL2 g k (scalarMultiply f α)‖ ≤ C * ‖toFormL2 g 0 (zeroFormLinearEquiv.symm f)‖) := by
  have hc := (contMDiff_normalizedMetric_inner g α α).continuous
  obtain ⟨C₀, hC₀⟩ := ((isCompact_univ (X := M)).image hc).bddAbove
  let C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hbound (x : M) : (normalizedMetric g k).inner x (α x) (α x) ≤ C :=
    (hC₀ ⟨x, Set.mem_univ _, rfl⟩).trans (le_max_left _ _)
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, fun f => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hC, norm_zeroFormL2_sq, toFormL2_norm_sq, l2Pairing_apply,
    ← integral_const_mul]
  have hi : Integrable (fun x => C * (f x)^2) (riemannianVolumeMeasure I M g) :=
    (Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (f.contMDiff.continuous.pow 2) (HasCompactSupport.of_compactSpace _)).const_mul C
  apply integral_mono (integrable_normalizedMetric_inner g (scalarMultiply f α)
    (scalarMultiply f α)) hi
  intro x
  simp only [scalarMultiply_apply, map_smul, _root_.smul_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (hbound x) (sq_nonneg (f x))]

private def scalarMultiplyL2Core (g : SmoothRiemannianMetric I M)
    {k : ℕ} (α : DifferentialForm I M k) : DifferentialForm I M 0 →ₗ[ℝ] FormL2 g k :=
  ((toFormL2 g k).comp (scalarMultiplyLinear α)).comp zeroFormLinearEquiv.toLinearMap

private theorem scalarMultiplyL2Core_bound (g : SmoothRiemannianMetric I M)
    {k : ℕ} (α : DifferentialForm I M k) :
    ∃ C : ℝ, ∀ f : DifferentialForm I M 0,
      ‖scalarMultiplyL2Core g α f‖ ≤ C * ‖toFormL2 g 0 f‖ := by
  obtain ⟨C, _, hC⟩ := exists_scalarMultiplyL2_bound g α
  refine ⟨C, fun f => ?_⟩
  change ‖toFormL2 g k (scalarMultiply (zeroFormLinearEquiv f) α)‖ ≤ C * ‖toFormL2 g 0 f‖
  simpa only [LinearEquiv.symm_apply_apply] using hC (zeroFormLinearEquiv f)

/-- Actual multiplication by a fixed smooth form on the scalar L2 completion. -/
def scalarMultiplyL2 (g : SmoothRiemannianMetric I M)
    {k : ℕ} (α : DifferentialForm I M k) : FormL2 g 0 →L[ℝ] FormL2 g k :=
  (scalarMultiplyL2Core g α).extendOfNorm (toFormL2 g 0)

/-- The completed multiplier agrees with actual smooth scalar multiplication. -/
theorem scalarMultiplyL2_smooth (g : SmoothRiemannianMetric I M)
    {k : ℕ} (α : DifferentialForm I M k) (f : C^∞⟮I, M; ℝ⟯) :
    scalarMultiplyL2 g α (toFormL2 g 0 (zeroFormLinearEquiv.symm f)) =
      toFormL2 g k (scalarMultiply f α) := by
  rw [scalarMultiplyL2, LinearMap.extendOfNorm_eq (toFormL2_denseRange g 0)
    (scalarMultiplyL2Core_bound g α)]
  change toFormL2 g k (scalarMultiply (zeroFormLinearEquiv (zeroFormLinearEquiv.symm f)) α) = _
  rw [LinearEquiv.apply_symm_apply]

/-- Actual normalized metric contraction as a smooth scalar function. -/
def smoothMetricPairing (g : SmoothRiemannianMetric I M)
    {k : ℕ} (α β : DifferentialForm I M k) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => (normalizedMetric g k).inner x (α x) (β x), contMDiff_normalizedMetric_inner g α β⟩

/-- The multiplier adjoint is exactly normalized metric contraction on smooth forms. -/
theorem scalarMultiplyL2_adjoint_smooth (g : SmoothRiemannianMetric I M)
    {k : ℕ} (α β : DifferentialForm I M k) :
    (scalarMultiplyL2 g α).adjoint (toFormL2 g k β) =
      toFormL2 g 0 (zeroFormLinearEquiv.symm (smoothMetricPairing g α β)) := by
  apply ext_inner_right ℝ
  intro w
  refine (toFormL2_denseRange g 0).induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) w
  rintro _ ⟨γ, rfl⟩
  obtain ⟨f, rfl⟩ := zeroFormLinearEquiv.symm.surjective γ
  rw [ContinuousLinearMap.adjoint_inner_left, scalarMultiplyL2_smooth,
    toFormL2_inner, toFormL2_inner, l2Pairing_apply, l2Pairing_apply]
  simp only [scalarMultiply_apply, map_smul, smul_eq_mul, normalizedMetric_inner_zero]
  have he (h : C^∞⟮I, M; ℝ⟯) (x : M) : (zeroFormLinearEquiv.symm h x) 0 = h x :=
    congrArg (fun h : C^∞⟮I, M; ℝ⟯ => h x) (zeroFormLinearEquiv.apply_symm_apply h)
  apply integral_congr_ae
  filter_upwards [] with x
  rw [he, he, (normalizedMetric g k).symm x (β x) (α x)]
  change f x * (normalizedMetric g k).inner x (α x) (β x) =
    (normalizedMetric g k).inner x (α x) (β x) * f x
  exact mul_comm _ _

end DifferentialGeometry.DifferentialForm
