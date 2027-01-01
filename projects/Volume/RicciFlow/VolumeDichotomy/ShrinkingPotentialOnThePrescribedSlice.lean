/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedEuclideanSliceGaussianRigidity
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Operations

/-! # The soliton equation on the prescribed smooth realization of a metric slice -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- The identity of the native metric slice, expressed in the two prescribed
identifications, transports the same soliton potential and parameter to the
smooth model on which the closed comparison charts have been constructed. -/
theorem RiemannianSliceRealization.shrinking_potential_of_same_metric_slice
    {X : Type*} [MetricSpace X] (V : RiemannianSliceRealization (I := 𝓡 4) X)
    (R : ShrinkerSliceRealization (I := 𝓡 4) X) :
    ∃ F : C^∞⟮𝓡 4, V.model.M; ℝ⟯,
      (∀ x, F x = R.potential (R.identify.symm (V.identify x))) ∧
        gradientRicciSoliton V.model.metric F R.sigma := by
  let e := V.identify.trans R.identify.symm
  have dist (x y : V.model.M) :
      riemannianEDistOf R.model.metric (e x) (e y) = riemannianEDistOf V.model.metric x y := by
    rw [← R.edist_eq, ← V.edist_eq]
    simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply]
  have eqAt (x : V.model.M) : ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDistOf R.model.metric (e a) (e b) = riemannianEDistOf V.model.metric a b :=
    ⟨univ,univ_mem,fun a _ b _ => dist a b⟩
  have smooth : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ e :=
    isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.mpr
      (isLocalDiffeomorphOn_of_locally_riemannianEDistOf_eq V.model.metric R.model.metric
        rfl isOpen_univ (fun x _ => eqAt x))
  have inner := (contMDiffOn_and_inner_mfderiv_eq_of_riemannianEDistOf_eq
    V.model.metric R.model.metric (f := e) isOpen_univ (fun x _ y _ => dist x y)).2
  have metric : localPullMetric R.model.metric e smooth = V.model.metric := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    exact (localPullMetric_inner _ _ _ x v w).trans (inner x (mem_univ _) v w)
  refine ⟨R.potential.comp ⟨e,smooth.contMDiff⟩,fun _ => rfl,?_⟩
  rw [← metric]
  exact gradientRicciSoliton_localPullMetric R.soliton smooth

end RicciFlow.VolumeDichotomy
