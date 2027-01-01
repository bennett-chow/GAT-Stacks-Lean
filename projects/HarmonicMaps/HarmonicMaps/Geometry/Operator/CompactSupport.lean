/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-!
# Support of covariant derivatives and divergence

Both conclusions follow from locality of the actual connection. Neither a
finite-dimensional source nor a smooth-connection hypothesis is required.
-/

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Covariant differentiation is zero outside a smooth section's topological support. -/
theorem covariantDerivative_eq_zero_of_notMem_tsupport
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {x : M}
    (hx : x ∉ tsupport X) : cov X x = 0 := by
  have hnear : ∀ᶠ y in 𝓝 x, X y = 0 := by
    filter_upwards [(isClosed_tsupport X).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have heq := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (σ' := 0) (X.contMDiff.mdifferentiable (by simp) x)
    (mdifferentiableAt_zeroSection ..) univ_mem hnear
  exact heq.trans (cov.isCovariantDerivativeOnUniv.zero (x := x))


end DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M]

/-- Divergence of a compact smooth vector field is compactly supported. -/
theorem hasCompactSupport_divergence
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hXc : HasCompactSupport X) :
    HasCompactSupport (divergence cov X) := by
  apply HasCompactSupport.of_support_subset_isCompact hXc
  intro x hx
  by_contra hn
  have hz := covariantDerivative_eq_zero_of_notMem_tsupport cov X hn
  exact hx (by simp only [divergence, hz, ContinuousLinearMap.toLinearMap_zero, map_zero])


end DifferentialGeometry.Geometry.Operator
end
