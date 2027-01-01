/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedGaussianRealizationEuclideanSlice
import RicciFlow.Bamler.Spacetime.MyersSteenrodLocal
import DifferentialGeometry.Geometry.Metric.RicciSoliton.ChowLuYang

/-! # Gaussian rigidity of a shrinking realization of the actual Euclidean slice -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Every shrinking realization of a four-dimensional Euclidean metric slice is Gaussian,
with its own potential and scale. The native distance identifies the smooth pullback metric
by Myers--Steenrod, and Gaussian rigidity then applies to the given potential. -/
theorem ShrinkerSliceRealization.gaussian_of_euclidean_isometry
    {X : Type*} [MetricSpace X] (R : ShrinkerSliceRealization (I := 𝓡 4) X)
    (e : X ≃ᵢ EuclideanSpace ℝ (Fin 4)) :
    isGaussianGradientRicciSoliton (E := EuclideanSpace ℝ (Fin 4))
      R.model.metric R.potential R.sigma := by
  let U := EuclideanSpace ℝ (Fin 4)
  let g := R.model.metric
  let G : SmoothRiemannianMetric (𝓡 4) U := euclideanMetric
  let u := R.identify.trans e.toEquiv
  let : ConnectedSpace R.model.M := R.connected
  let : CompleteSpace X := e.completeSpace
  let : TopologicalSpace.MetrizableSpace R.model.M := Manifold.metrizableSpace (𝓡 4) R.model.M
  have iso (x y : R.model.M) : riemannianEDistOf G (u x) (u y) = riemannianEDistOf g x y :=
    (IsRiemannianManifold.out (I := 𝓡 4) (u x) (u y)).symm.trans
      ((e.edist_eq _ _).trans (R.edist_eq x y))
  have back (x y : U) : riemannianEDistOf g (u.symm x) (u.symm y) = riemannianEDistOf G x y := by
    rw [← iso,u.apply_symm_apply,u.apply_symm_apply]
  obtain ⟨sm,inner⟩ := contMDiffOn_and_inner_mfderiv_eq_of_riemannianEDistOf_eq
    g G (f := u) isOpen_univ (fun x _ y _ => iso x y)
  let ψ : R.model.M ≃ₘ⟮𝓡 4, 𝓡 4⟯ U :=
    { u with
      contMDiff_toFun := contMDiffOn_univ.mp sm
      contMDiff_invFun := fun _ => contMDiffAt_of_riemannianEDistOf_eq G g univ_mem
        (fun x _ y _ => back x y) }
  have flat : isGaussianGradientRicciSoliton (E := U) g
      (gaussianPotential.comp ψ.toContMDiffMap) 1 := by
    refine ⟨zero_lt_one,ψ,0,?_,?_⟩
    · apply SmoothRiemannianMetric.ext_inner
      intro x v w
      rw [Diffeomorph.pullbackMetricCross_inner,scaleMetric_inner,one_mul]
      exact inner x (mem_univ _) v w
    · apply ContMDiffMap.ext
      intro x
      exact add_zero _
  exact gradientRicciSoliton_isGaussian_of_scalar_eq_zero_of_pos
    R.toRiemannianSliceRealization.riemannianMetricComplete R.soliton R.sigma_pos
    (isGaussianGradientRicciSoliton_scalarCurvature_eq_zero flat R.model.basepoint)

end RicciFlow.VolumeDichotomy
