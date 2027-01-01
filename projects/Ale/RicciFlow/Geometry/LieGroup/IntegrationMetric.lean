/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.InnerProductSpace.CorePullback
import RicciFlow.Geometry.LieGroup.SolvableIntegration
import RicciFlow.Geometry.LieGroup.InvariantMetric
import RicciFlow.Geometry.LieGroup.ProductDifferential

/-! # The actual integrating metric and the original coframe

The original positive core is transported through the specified tangent Lie
equivalence and then extended by left translation. The exact developing-map
differential identifies its pullback inner product with the original coframe.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold LieGroup DifferentialGeometry
open scoped Manifold ContDiff
namespace LieAlgebra.OrderedIntegration
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
private local instance (s : OrderedIntegration L) :
    LieGroup s.model (minSmoothness ℝ 3) s.Group :=
  LieGroup.of_le (n := ∞) (by simp)

/-- The actual smooth invariant metric induced by the original specified core. -/
def integrationMetric (s : OrderedIntegration L) (c : InnerProductSpace.Core ℝ L) :
    SmoothRiemannianMetric s.model s.Group :=
  leftInvariantMetric (c.comap s.tangentEquiv.symm.toLinearMap s.tangentEquiv.symm.injective)

variable [FiniteDimensional ℝ L] [cL : InnerProductSpace.Core ℝ L]
private local instance : NormedAddCommGroup L := cL.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N]

/-- The exact specified-coefficient development equation gives the actual
metric pullback identity, with the original core and tangent identification. -/
theorem integrationMetric_inner_mfderiv (s : OrderedIntegration L) (F : N → s.Group)
    (omega : ∀ x : N, TangentSpace J x →L[ℝ] L)
    (hd : ∀ x, s.tangentEquiv.toLinearEquiv.toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
      (leftTrivializedDifferential (I := s.model) (J := J) F x) = omega x)
    (x : N) (v w : TangentSpace J x) :
    (s.integrationMetric cL).inner (F x) (mfderiv J s.model F x v) (mfderiv J s.model F x w) =
      cL.inner (omega x v) (omega x w) := by
  have hv := congrArg (fun A : TangentSpace J x →L[ℝ] L => A v) (hd x)
  have hw := congrArg (fun A : TangentSpace J x →L[ℝ] L => A w) (hd x)
  change cL.inner
    (s.tangentEquiv.symm (leftTrivializedDifferential (I := s.model) (J := J) F x v))
    (s.tangentEquiv.symm (leftTrivializedDifferential (I := s.model) (J := J) F x w)) = _
  exact congrArg₂ cL.inner hv hw

/-- The target metric length of the actual differential is precisely the norm
of the original coframe in its specified core norm. -/
theorem integrationMetric_sqrt_inner_mfderiv (s : OrderedIntegration L) (F : N → s.Group)
    (omega : ∀ x : N, TangentSpace J x →L[ℝ] L)
    (hd : ∀ x, s.tangentEquiv.toLinearEquiv.toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
      (leftTrivializedDifferential (I := s.model) (J := J) F x) = omega x)
    (x : N) (v : TangentSpace J x) :
    Real.sqrt ((s.integrationMetric cL).inner (F x)
      (mfderiv J s.model F x v) (mfderiv J s.model F x v)) = ‖omega x v‖ := by
  rw [s.integrationMetric_inner_mfderiv F omega hd]
  exact (norm_eq_sqrt_real_inner (omega x v)).symm

end LieAlgebra.OrderedIntegration
