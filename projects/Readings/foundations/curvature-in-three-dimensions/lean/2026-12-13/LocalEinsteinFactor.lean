/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.RicciRestriction
import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita

/-! # Local Schur rigidity for an actual three-dimensional metric

Restrict the metric to an open set on which the Einstein identity holds, apply
contracted Bianchi there, and pull the differential of scalar curvature back to
the ambient manifold. Neither compactness nor connectedness enters this step.
-/

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.LocalEinsteinFactor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The differential of scalar curvature vanishes at each point whose open
neighborhood satisfies the Einstein identity. -/
theorem scalar_derivative_zero_on_open
    (hdim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M)
    (hEin : ∀ (y : M), y ∈ U → ∀ v w : TangentSpace I y,
      ricciTensor g y v w = (metricScalarAt g y / 3) * g.inner y v w)
    {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    mvfderiv (I := I) (metricScalarAt g) x v = 0 := by
  let p : U := ⟨x, hx⟩
  let k := g.restrictOpen U
  have hEinU (y : U) (u w : TangentSpace I y) :
      metricRicciAt k y (vec2 u w) = (metricScalarAt k y / 3) * k.inner y u w := by
    rw [metricRicciAt_apply_eq_ricciTensor, Geometry.Curvature.ricciTensor_restrictOpen,
      CheegerGromovCompactness.metricScalarAt_restrictOpen,
      SmoothRiemannianMetric.restrictOpen_inner, mfderiv_subtype_val_apply,
      mfderiv_subtype_val_apply]
    exact hEin y y.2 u w
  have hdimT : Module.finrank ℝ (TangentSpace I p) = 3 := hdim
  obtain ⟨basis, horth⟩ := exists_orthonormal_basis k p
  let b := basis.reindex (finCongr hdimT)
  have hb : ∀ i j, k.inner p (b i) (b j) = if i = j then 1 else 0 := by
    intro i j
    simp [b, horth]
  let vU : TangentSpace I p := v
  have hzero := dScalar_zero_ein3_at k b _ (metricInverseInBasis_of_orthonormal k b hb) hEinU vU
  have hfun : metricScalarAt k = fun y : U => metricScalarAt g (y : M) :=
    funext (CheegerGromovCompactness.metricScalarAt_restrictOpen g U)
  change differential1FormFun (I := I) (metricScalarAt k) p (fun _ : Fin 1 => vU) = 0 at hzero
  rw [differential1FormFun_apply_eq_mvfderiv (I := I) (metricScalarAt k) p vU, hfun,
    mvfderiv_restrictOpen U (metricScalarAt g) p vU] at hzero
  · exact hzero
  · exact (metricScalar_smooth g).contMDiffAt.mdifferentiableAt (by simp)
-- End of scalar_derivative_zero_on_open

end RicciFlow.Geometry.LocalEinsteinFactor
