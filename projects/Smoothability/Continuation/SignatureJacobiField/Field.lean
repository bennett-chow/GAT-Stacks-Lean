import Continuation.SignatureNormalChart.All
import Continuation.SignatureChartConnection.DerivativeBridge

/-! The unchanged original exponential variation field. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def radialCurve (g : SmoothRiemannianMetric I M) (p : M)
    (x : E) (t : ℝ) : M :=
  expMap (I := I) g p (show TangentSpace I p from (t • x))

@[simp] lemma radialCurve_apply
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) (t : ℝ) :
    radialCurve (I := I) g p x t =
      expMap (I := I) g p (show TangentSpace I p from (t • x)) := rfl

lemma radialCurve_one
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) :
    radialCurve (I := I) g p x 1 =
      expMap (I := I) g p (show TangentSpace I p from x) := by
  simp [radialCurve]

lemma radialCurve_zero [I.Boundaryless] [T2Space (TangentBundle I M)]
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) :
    radialCurve (I := I) g p x 0 = p := by
  unfold radialCurve
  rw [zero_smul]
  exact expMap_zero (I := I) g p

noncomputable def radialJacobiField (g : SmoothRiemannianMetric I M) (p : M)
    (x w : E) (t : ℝ) :
    TangentSpace I
      ((expMap (I := I) g p (show TangentSpace I p from (t • x)) : M)) :=
  (tangentSpaceModelContinuousLinearEquiv (I := I)
      (expMap (I := I) g p (show TangentSpace I p from (t • x)))).symm
    (tangentSpaceModelContinuousLinearEquiv (I := I)
      (expMap (I := I) g p
        (show TangentSpace I p from (t • (x + (0 : ℝ) • w))))
      (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ =>
        (expMap (I := I) g p
          (show TangentSpace I p from (t • (x + s • w))) : M)) 0 (1 : ℝ)))

lemma radialJacobiField_eq
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (t : ℝ) :
    radialJacobiField (I := I) g p x w t =
      (show TangentSpace I
          (expMap (I := I) g p (show TangentSpace I p from (t • x))) from
        mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ =>
          (expMap (I := I) g p
            (show TangentSpace I p from (t • (x + s • w))) : M)) 0 (1 : ℝ)) := by
  apply (tangentSpaceModelContinuousLinearEquiv (I := I)
    (expMap (I := I) g p (show TangentSpace I p from (t • x)))).injective
  rw [radialJacobiField, ContinuousLinearEquiv.apply_symm_apply]
  have hbase :
      (expMap (I := I) g p
          (show TangentSpace I p from (t • (x + (0 : ℝ) • w))) : M) =
        expMap (I := I) g p (show TangentSpace I p from (t • x)) := by
    apply congrArg (fun z : E =>
      (expMap (I := I) g p (show TangentSpace I p from z) : M))
    module
  rw [hbase]

theorem radialJacobiField_zero
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) :
    radialJacobiField (I := I) g p x w 0 = 0 := by
  rw [radialJacobiField_eq]
  have hcurve : (fun s : ℝ => expMap (I := I) g p
      (show TangentSpace I p from (0 : ℝ) • (x + s • w))) =
      (fun _ : ℝ => expMap (I := I) g p (0 : TangentSpace I p)) := by
    funext s
    exact congrArg (fun v : E => expMap (I := I) g p (show TangentSpace I p from v))
      (zero_smul ℝ (x + s • w))
  have hmf : (mfderiv 𝓘(ℝ, ℝ) I
      (fun s : ℝ => expMap (I := I) g p (show TangentSpace I p from (0 : ℝ) • (x + s • w)))
      0 : ℝ →L[ℝ] E) = 0 := by
    rw [hcurve]
    exact mfderiv_const
  exact congrArg (fun A : ℝ →L[ℝ] E => A (1 : ℝ)) hmf

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
