/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Divergence
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs

/-! # Continuity of differential operators at finite regularity

The genuine covariant divergence of a C1 section and Levi-Civita Laplacian of a
C2 scalar function are continuous. No smooth replacement is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem divergence_continuous_of_contMDiff_one
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {X : ∀ x, TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun x => (⟨x, X x⟩ : TangentBundle I M))) :
    Continuous (divergence cov X) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact ((hcov.contMDiffAt (hX x) (m := 0) (by decide)).trace_bundle).continuousAt

theorem laplacian_continuous_of_contMDiff_two
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    Continuous (laplacian (LeviCivita g) g f) := by
  apply divergence_continuous_of_contMDiff_one _
    (leviCivitaConnectionOfMetric_contMDiffCovariantDerivative g)
  exact fun x => gradientFun_contMDiffAt_one g (hf x)
end DifferentialGeometry.Geometry.Operator
