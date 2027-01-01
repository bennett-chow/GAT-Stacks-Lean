import Continuation.SignaturePontryaginCoordinates.VolumeCoefficient
import Continuation.DiracOriginalIntegral.NativeIndex

/-! The original native Pontryagin density in the original metric curvature coordinates. -/

noncomputable section
open IndexTheory IndexTheory.CurvatureCoordinates4 IndexTheory.MetricCurvature4
open scoped Manifold ContDiff Matrix.Norms.Frobenius
namespace Smoothability.TangentSpinLift
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
  (s : TangentSpinLift 𝓘(ℝ, Euclidean4) M)

/-- The original native Pontryagin density has the Weyl-block coefficient in any positive
orthonormal basis. Its smoothness comes from the original bundled form. -/
theorem topFormDensity_pontryaginDifferentialForm_eq_weyl_norm (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, s.metric.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = s.manifoldOrientation.orientation x) :
    topFormDensity s.metric s.manifoldOrientation s.pontryaginDifferentialForm x =
      (‖selfDualWeylBlock (coefficients s.metric x b)‖ ^ 2 -
        ‖antiSelfDualWeylBlock (coefficients s.metric x b)‖ ^ 2) / (4 * Real.pi ^ 2) := by
  apply topFormDensity_eq_of_eq_smul
  rw [pontryaginDifferentialForm_apply]
  exact pontryaginFormAt_eq_weyl_norm_smul_volume s.metric s.manifoldOrientation x b hON hpos

end Smoothability.TangentSpinLift
