/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.ScalarHessian
import RicciFlow.Geometry.Curvature.IsotropicRicci
import RicciFlow.Geometry.Curvature.Metric.ScalarCriticalPersistence

/-! # Scalar maxima from actual steady-soliton tip data

These theorems derive the scalar criticality and negative Hessian used by the
metric-family persistence engine. They do not construct a soliton or derive
isotropy from an orthogonal action. Nearby metrics need not be solitons.
-/

noncomputable section
open Manifold Set Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Tensor.Coordinates

namespace DifferentialGeometry.Geometry
open Connection Curvature Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- Normalizing the actual scalar to one in dimension three determines the
isotropic Ricci coefficient and hence the scalar Hessian at a steady tip. -/
theorem steadySoliton_hessFun_scalar_of_normalized_isotropic_critical
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : gradientRicciSoliton g f 0) {x : M} (hcrit : gradFun g f x = 0)
    (hdim : Module.finrank ℝ E = 3) (hscalar : metricScalarAt g x = 1)
    (hiso : ∃ c : ℝ, ∀ v w : TangentSpace I x,
      ricciTensor g x v w = c * g.inner x v w) (X Y : TangentSpace I x) :
    hessFun g (fun y => metricScalarAt g y) x X Y =
      -(2 / 9 : ℝ) * g.inner x X Y := by
  obtain ⟨c, hRic⟩ := hiso
  have hc := ricci_coefficient_eq_third_of_scalar_one g x hdim hscalar hRic
  rw [steadySoliton_hessFun_scalar_of_isotropic_critical hsol hcrit hRic, hc]
  norm_num

/-- A nonzero isotropic Ricci coefficient gives a strictly negative actual
intrinsic scalar Hessian at a critical point of a steady potential. -/
theorem steadySoliton_abstractHessian_scalar_neg
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {c : ℝ}
    (hsol : gradientRicciSoliton g f 0) {x : M} (hcrit : gradFun g f x = 0)
    (hRic : ∀ v w : TangentSpace I x, ricciTensor g x v w = c * g.inner x v w)
    (hc : c ≠ 0) (v : TangentSpace I x) (hv : v ≠ 0) :
    abstractHessian g (metricScalarAt g) x v v < 0 := by
  rw [← hessFun_eq_abstract g (metricScalar_smooth g),
    steadySoliton_hessFun_scalar_of_isotropic_critical hsol hcrit hRic]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hc)))
    (g.pos x v hv)

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry
open Connection Curvature Operator
variable {E M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [TopologicalSpace P]

/-- Actual steady-soliton tip data at one parameter produce a continuous branch
of scalar maxima for nearby actual metrics whose original Gram jets through
order four are jointly continuous. Only the base metric is assumed a soliton.
The deficit and uniform Hessian bound are in the fixed base chart. -/
theorem steadySoliton_exists_continuous_scalar_maximum_family_of_gramJets
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M) (p₀ : P) (x₀ : M)
    (hGj : ∀ j ≤ 4, ContinuousOn (fun z : P × E =>
      iteratedFDeriv ℝ j (chartGramPi (g z.1) x₀) z.2)
      (univ ×ˢ (chartAt E x₀).target))
    {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {a : ℝ}
    (hsol : gradientRicciSoliton (g p₀) f 0)
    (hcrit : gradFun (g p₀) f x₀ = 0)
    (hRic : ∀ v w : TangentSpace 𝓘(ℝ, E) x₀,
      ricciTensor (g p₀) x₀ v w = a * (g p₀).inner x₀ v w)
    (ha : a ≠ 0) :
    ∃ μ > 0, ∃ U : Set P, ∃ W : Set M,
      IsOpen U ∧ p₀ ∈ U ∧ IsOpen W ∧ x₀ ∈ W ∧
      W ⊆ (chartAt E x₀).source ∧ ∃ c : P → M,
        ContinuousOn c U ∧ c p₀ = x₀ ∧
        (∀ p ∈ U, c p ∈ W ∧ mvfderiv 𝓘(ℝ, E) (metricScalarAt (g p)) (c p) = 0) ∧
        (∀ p ∈ U, ∀ x ∈ W, mvfderiv 𝓘(ℝ, E) (metricScalarAt (g p)) x = 0 → x = c p) ∧
        (∀ p ∈ U, ∀ x ∈ W, metricScalarAt (g p) x ≤ metricScalarAt (g p) (c p) - μ *
          ‖extChartAt 𝓘(ℝ, E) x₀ x - extChartAt 𝓘(ℝ, E) x₀ (c p)‖ ^ 2) ∧
        (∀ p ∈ U, IsLocalMax (metricScalarAt (g p)) (c p) ∧
          ∀ᶠ x in 𝓝[≠] (c p), metricScalarAt (g p) x < metricScalarAt (g p) (c p)) ∧
        ∀ p ∈ U, ∀ x ∈ W,
          (fderiv ℝ (fderiv ℝ (metricScalarAt (g p) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm))
            (extChartAt 𝓘(ℝ, E) x₀ x)).IsInvertible ∧
          ∀ v : E, fderiv ℝ (fderiv ℝ (metricScalarAt (g p) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm))
            (extChartAt 𝓘(ℝ, E) x₀ x) v v ≤ -(2 * μ) * ‖v‖ ^ 2 := by
  exact exists_continuous_scalar_maximum_family_of_gramJets g p₀ x₀ hGj
    (gradientRicciSoliton_mvfderiv_scalar_eq_zero hsol hcrit)
    (steadySoliton_abstractHessian_scalar_neg hsol hcrit hRic ha)

end DifferentialGeometry.Geometry
