import Continuation.DiracPontryagin.PontryaginForm
import Continuation.DiracPontryagin.NativeCurvature
import Continuation.DiracCurvatureIntegral.NativeIntegral

/-! Comparison with the literal original Pontryagin form. -/
noncomputable section
open Bundle IndexTheory DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace Smoothability.TangentSpinLift
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
  (s : TangentSpinLift 𝓘(ℝ, Euclidean4) M)

private local instance smoothTangentConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.tangentMetricConnection ∞ :=
  s.tangentMetricConnection_contMDiff

/-- The original Pontryagin form is exactly the normalized trace wedge of the
original tangent curvature. This is an equality of forms, independent of integration. -/
theorem pontryaginFormAt_metric_eq_smul_curvatureTrace (x : M) :
    pontryaginFormAt s.metric x =
      (-(1 / (8 * Real.pi ^ 2))) • s.tangentCurvatureTraceFourForm x := by
  ext v
  rw [pontryaginFormAt_apply, ContinuousAlternatingMap.smul_apply,
    tangentCurvatureTraceFourForm_apply_perm, smul_eq_mul, mul_assoc]
  apply congrArg ((-(1 / (8 * Real.pi ^ 2))) * ·)
  apply congrArg ((1 / 4 : ℝ) * ·)
  apply Finset.sum_congr rfl
  intro σ _
  congr 2
  congr 1 <;> ext w <;> exact s.riemannOp_LeviCivita_metric_eq x _ _ w

/-- The original Pontryagin form is a smooth differential form for the original
tangent metric and atlas. -/
theorem isSmoothBundleForm_pontryaginFormAt_metric :
    TauCeti.IsSmoothBundleForm (I := 𝓘(ℝ, Euclidean4)) (F := ℝ)
      (V := Bundle.Trivial M ℝ) ∞ (fun x => pontryaginFormAt s.metric x) := by
  have he : (fun x => pontryaginFormAt s.metric x) =
      ((-(1 / (8 * Real.pi ^ 2))) • s.tangentCurvatureTraceSmoothFourForm).1 := by
    funext x
    exact s.pontryaginFormAt_metric_eq_smul_curvatureTrace x
  rw [he]
  exact (((-(1 / (8 * Real.pi ^ 2))) • s.tangentCurvatureTraceSmoothFourForm) :
    TauCeti.SmoothForm 𝓘(ℝ, Euclidean4) M ℝ 4).contMDiff

/-- Integration of the original Pontryagin form has the same normalization in
every orientation. -/
theorem integralTopForm_pontryaginFormAt_metric
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, Euclidean4) M (Fin 4)) :
    TauCeti.integralTopForm o (fun x => pontryaginFormAt s.metric x) =
      (-(1 / (8 * Real.pi ^ 2))) *
        TauCeti.integralTopForm o (fun x => s.tangentCurvatureTraceFourForm x) := by
  have he : (fun x => pontryaginFormAt s.metric x) =
      (-(1 / (8 * Real.pi ^ 2))) • (fun x => s.tangentCurvatureTraceFourForm x) := by
    funext x
    exact s.pontryaginFormAt_metric_eq_smul_curvatureTrace x
  rw [he, TauCeti.integralTopForm_smul]

end Smoothability.TangentSpinLift
