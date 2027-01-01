import Continuation.SignatureParameterDerivative.Sign
import Continuation.SignatureParameterDerivative.LinearCoordinates

/-! The actual tangent-oriented class in the translated chart on the Pi parameter model. -/
noncomputable section
open CategoryTheory Set Manifold Bundle DifferentialGeometry DifferentialGeometry.Topology
open IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open LocalHomologyTransition LocalHomologyLinearCoordinates IntegralEuclideanModelSimplex
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "P₄" => Fin 4 → ℝ
local notation "I₄" => 𝓘(ℝ, E₄)
local notation "K₄" => (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ))
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [CompactSpace M]

/-- The normalized chart followed by the Euclidean-to-Pi coordinate equivalence sends the
restriction of the given tangent-oriented integral class to the actual model simplex with
the computed determinant sign of the positive parametrization in this chart. -/
theorem normalizedChart_parameter_integralClass (o : ManifoldOrientation I₄ M 4)
    (ψ : OrientedBallParam 3 o) (p : M) (y : P₄) (hy : y ∈ ψ.domain)
    (hx : ψ.toFun y ∈ (chartAt E₄ p).source) :
    (normalizedLocalHomologyIso 4
      ((chartAt E₄ p).trans
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).toHomeomorph.toOpenPartialHomeomorph)
      (ψ.toFun y)
      ⟨hx, Set.mem_univ _⟩).hom.hom
      (integralAbsoluteToRelative 4 ({ψ.toFun y}ᶜ : Set M) (tangentOrientedIntegralClass o)) =
      (SignType.sign (LinearMap.det
        (fderiv ℝ (fun z => K₄ (chartAt E₄ p (ψ.toFun z))) y).toLinearMap) : ℤ) •
          IntegralModelSimplex.integralModelSimplex 3 := by
  rw [normalizedLocalHomologyIso_linear_postcompose]
  change (integralEuclideanModelIso 3).hom.hom
      ((normalizedLocalHomologyIso 4 (chartAt E₄ p) (ψ.toFun y) hx).hom.hom _) = _
  have he := tangentOrientedIntegralClass_calibration o p (ψ.toFun y) hx
  change (normalizedLocalHomologyIso 4 (chartAt E₄ p) (ψ.toFun y) hx).hom.hom _ =
    signedChartGenerator o p (ψ.toFun y) hx at he
  rw [he, ← parameterChart_sign_smul_modelSimplex o ψ p y hy hx,
    map_zsmul, integralEuclideanModelIso_modelSimplex]

end IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
