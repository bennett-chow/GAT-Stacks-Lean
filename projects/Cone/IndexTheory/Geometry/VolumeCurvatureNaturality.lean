import IndexTheory.Geometry.VolumeCurvatureTensor
import IndexTheory.Integration.VolumeFormNaturality
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalIterCov

/-! # Naturality of the actual oriented volume–curvature tensor -/
noncomputable section
open Bundle Manifold Module DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.AngularForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

/-- The actual volume–curvature contraction commutes with an oriented local
isometry. Its curvature transport is proved from the local pullback metric. -/
theorem volumeCurvatureTensor_localPullMetric
    (g : SmoothRiemannianMetric I N) {p : M → N} (hp : IsLocalDiffeomorph I I ∞ p)
    (oM : ManifoldOrientation I M 4) (oN : ManifoldOrientation I N 4)
    (hpos : ∀ x, Orientation.map (Fin 4)
      (hp.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (oM.orientation x) =
        oN.orientation (p x)) (x : M) (v : Fin 4 → TangentSpace I x) :
    volumeCurvatureTensor (localPullMetric g p hp) oM x v =
      volumeCurvatureTensor g oN (p x) (fun i => mfderiv I I p x (v i)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [oM.dimension_eq]; norm_num)
  let L := hp.mfderivToContinuousLinearEquiv (by simp) x
  obtain ⟨b,hb⟩ := exists_orthonormal_basis (localPullMetric g p hp) x
  let c := b.map L.toLinearEquiv
  have hc (i j) : g.inner (p x) (c i) (c j) = if i = j then 1 else 0 := by
    exact (localPullMetric_inner g p hp x (b i) (b j)).symm.trans (hb i j)
  have hv := metricVolumeFormAt_map (localPullMetric g p hp) g oM oN x (p x) L
    (fun a b => (localPullMetric_inner g p hp x a b).symm) (hpos x)
  rw [volumeCurvatureTensor_apply_orthonormal _ _ _ b hb,
    volumeCurvatureTensor_apply_orthonormal _ _ _ c hc]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  · have h := congrArg (fun A : TangentSpace I x [⋀^Fin 4]→L[ℝ] ℝ =>
      A ![v 0,v 1,b i,b j]) hv
    have he : (fun k => L (![v 0,v 1,b i,b j] k)) =
        ![mfderiv I I p x (v 0),mfderiv I I p x (v 1),c i,c j] := by
      funext k
      fin_cases k <;> rfl
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h
    change metricVolumeFormAt g oN (p x) (fun k => L (![v 0,v 1,b i,b j] k)) = _ at h
    rw [he] at h
    exact h.symm
  · have h := DifferentialGeometry.Geometry.Tensor.metricRm04At_localPullMetric g p hp x (vec4 (v 2) (v 3) (b j) (b i))
    exact h

end IndexTheory.AngularForm
