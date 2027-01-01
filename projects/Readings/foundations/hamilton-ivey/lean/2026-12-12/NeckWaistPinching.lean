/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.Consequences

/-! # Hamilton–Ivey pinching at a rotational neck waist

For sectional curvatures `(-a, -a, b)` at the waist, with `a > 0` and `b > 0`,
Hamilton's least eigenvalue is `-(2 * a)` and the scalar curvature is `2 * b - 4 * a`.
The theorem uses these two geometric identities as inputs.
-/

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [CompactSpace M]

/-- Hamilton–Ivey bounds the ratio of the spherical curvature to the magnitude of
the radial curvature once the least eigenvalue and the scalar curvature are given. -/
theorem hamiltonIvey_neck_waist_ratio
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t₀ t K : ℝ} (ht : t₀ ≤ t) (hK : 0 < K) (hdim : Module.finrank ℝ E = 3)
    (hslab : Icc t₀ t ⊆ D.carrier) (hreg : Ioo t₀ t ⊆ D.regular)
    (hinit : ∀ y, -K ≤ 2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t₀) y
      ⟨S.base.rm04 t₀ y, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t₀) y⟩)
    (x : M) {a b : ℝ} (ha : 0 < a)
    (hleast : 2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
      ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t) x⟩ = -(2 * a))
    (hscalar : S.scalar t x = 2 * b - 4 * a) :
    Real.log ((K⁻¹ + t - t₀) * (2 * a)) - 1 ≤ b / a := by
  have hneg := hleast.trans_lt (show -(2 * a) < 0 by linarith)
  have h := hamilton_ivey_pinching_scaled (I := I) S hS (sub_nonneg.mpr ht) hK
    (by simpa only [add_sub_cancel] using hslab)
    (by simpa only [add_sub_cancel] using hreg) hdim hinit
    t ⟨ht, by simp⟩ x hneg
  rw [hleast, neg_neg, hscalar] at h
  apply (le_div_iff₀ ha).2
  linarith only [h]

end DifferentialGeometry.PDE.RicciFlow
