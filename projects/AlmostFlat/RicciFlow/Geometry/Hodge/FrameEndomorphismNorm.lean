/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameEndomorphism
import RicciFlow.Geometry.Hodge.ScalarEnergy
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # Sharp metric bound for a synthesized endomorphism

The operator bound uses the sum of the original normalized scalar one-form
squared norms, with no extra output-dimension factor and no ambient tangent
operator norm substitution.
-/

noncomputable section
open Bundle ContinuousLinearMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orthonormal output extraction recovers the actual one-form component. -/
theorem frameEndomorphism_inner
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (α : ι → DifferentialForm I M 1) (x : M) (v : TangentSpace I x) (a : ι) :
    g.inner x (frameEndomorphism X α x v) (X a x) = toCotangent (α a) x v := by
  rw [frameEndomorphism_apply, map_sum]
  simp only [sum_apply, map_smul, _root_.smul_apply, smul_eq_mul, horth,
    mul_ite, mul_one, mul_zero]
  simp

/-- The actual synthesized endomorphism has metric operator norm bounded by
the Euclidean sum of the actual geometric one-form norms. No full-frame
spanning assumption or extra dimension factor is needed. -/
theorem frameEndomorphism_metric_norm_le
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (α : ι → DifferentialForm I M 1) (x : M) (v : TangentSpace I x) :
    Real.sqrt (g.inner x (frameEndomorphism X α x v) (frameEndomorphism X α x v)) ≤
      Real.sqrt (∑ a, (normalizedMetric g 1).inner x (α a x) (α a x)) *
        Real.sqrt (g.inner x v v) := by
  have he : g.inner x (frameEndomorphism X α x v) (frameEndomorphism X α x v) =
      ∑ a, (toCotangent (α a) x v) ^ 2 := by
    conv_lhs => arg 1; rw [frameEndomorphism_apply]
    rw [map_sum]
    simp only [sum_apply, map_smul, _root_.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [g.symm, frameEndomorphism_inner g X horth, pow_two]
  have hc (a : ι) : (toCotangent (α a) x v) ^ 2 ≤
      (normalizedMetric g 1).inner x (α a x) (α a x) * g.inner x v v := by
    rw [normalizedMetric_inner_one, oneFormInner, toCotangent_apply,
      ← inner_sharpOneForm g (α a)]
    exact g.metric_inner_cauchy_schwarz_sq x _ v
  have hn : 0 ≤ ∑ a, (normalizedMetric g 1).inner x (α a x) (α a x) :=
    Finset.sum_nonneg (fun a _ => by
      rw [normalizedMetric_inner_one, oneFormInner]
      exact metric_inner_self_nonneg g x _)
  rw [he, ← Real.sqrt_mul hn]
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun a _ => hc a)

end DifferentialGeometry.Geometry.Hodge.Frame
