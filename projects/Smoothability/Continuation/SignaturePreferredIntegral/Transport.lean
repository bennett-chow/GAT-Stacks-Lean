import Continuation.SignatureOrientedParamExistence.Affine
import Continuation.SignaturePreferredIntegral.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Parametrization

/-! The signed preferred-chart coefficient under the actual affine parameter. -/
noncomputable section
open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.DeRham.OrientedBallParam.IsAffineInChart
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "P₄" => Fin 4 → ℝ
local notation "I₄" => 𝓘(ℝ, E₄)
local notation "K₄" => (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ))
variable {M : Type} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
    {o : ManifoldOrientation I₄ M 4} {ψ : OrientedBallParam 3 o} {p : M} {A : P₄ ≃L[ℝ] E₄}

/-- The unsigned Jacobian and the original oriented geometric chart coefficient together
give the actual parameter pullback on the ordered Pi basis. -/
theorem preferredChart_coefficient (h : ψ.IsAffineInChart p A)
    (η : DifferentialForm I₄ M 4) (z : E₄) (hz : K₄ z ∈ ψ.domain) :
    let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let l := basisChartOrientationLift o b
    let φ := (differentialFormEquivSmoothForm I₄ M 4 η).1
    (Orientation.signBasis l.modelOrientation b : ℝ) * |((K₄).trans A).toContinuousLinearMap.det| *
        φ.signedInChartAt b p (fun x => l.signAt p x) (extChartAt I₄ p (ψ.toFun (K₄ z))) =
      pullbackModel η ψ.toFun (K₄ z) (stdBasis 4) := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let l := basisChartOrientationLift o b
  let φ := (differentialFormEquivSmoothForm I₄ M 4 η).1
  let K : E₄ ≃L[ℝ] P₄ := K₄
  let Q := ψ.toFun ∘ K
  obtain ⟨D, hDv, hDo⟩ := ψ.orientation_eq (K z) hz
  let B := K.trans D
  have hD : mfderiv 𝓘(ℝ, P₄) I₄ ψ.toFun (K z) = D.toContinuousLinearMap := by
    ext v
    exact (hDv v).symm
  have hψ : HasMFDerivAt 𝓘(ℝ, P₄) I₄ ψ.toFun (K z) D.toContinuousLinearMap := by
    rw [← hD]
    exact ((ψ.contMDiffOn.contMDiffAt (ψ.isOpen_domain.mem_nhds hz)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hQ : HasMFDerivAt I₄ I₄ Q z
      (B.toContinuousLinearMap.comp (NormedSpace.fromTangentSpace z).toContinuousLinearMap) :=
    hψ.comp z K.hasFDerivAt.hasMFDerivAt
  have ho : Orientation.map (Fin 4) B.toLinearEquiv b.orientation = l.orientationAt (Q z) := by
    change Orientation.map _ (K.toLinearEquiv.trans D.toLinearEquiv) b.orientation = _
    rw [DifferentialGeometry.orientation_map_trans,
      SpinCIndex.IntegralEuclideanModelSimplex.euclidean_model_orientation, hDo]
    exact (TauCeti.Manifold.OrientationLift.orientationAt_ofVectorBundleOrientation
      b.orientation (by simp) o.toVectorBundleOrientation (Q z)).symm
  have hs : Q z ∈ (extChartAt I₄ p).source := h.mapsTo_source hz
  have hc := l.sign_mul_abs_det_mul_inChartAt_eq b φ Q z p
    (by simpa only [extChartAt_source] using hs) B hQ ho
  have hd : HasFDerivAt (extChartAt I₄ p ∘ Q) (K.trans A).toContinuousLinearMap z :=
    h.hasFDerivAt_euclideanCoordinate z hz
  rw [hd.fderiv] at hc
  have hb (i : Fin 4) : K (b i) = stdBasis 4 i := by
    change (EuclideanSpace.basisFun (Fin 4) ℝ i).ofLp = Pi.single i (1 : ℝ)
    rw [EuclideanSpace.basisFun_apply]
    rfl
  change (Orientation.signBasis l.modelOrientation b : ℝ) *
      |(K.trans A).toContinuousLinearMap.det| *
      φ.signedInChartAt b p (fun x => l.signAt p x) (extChartAt I₄ p (Q z)) = _
  rw [TauCeti.RoughForm.signedInChartAt_apply_of_mem_source _ _ _ _ hs]
  calc
    _ = (Orientation.signBasis l.modelOrientation b : ℝ) * (l.signAt p (Q z) : ℝ) *
        |(K.trans A).toContinuousLinearMap.det| * φ.inChartAt p (extChartAt I₄ p (Q z)) b := by ring
    _ = φ (Q z) (fun i => B (b i)) := hc
    _ = _ := by
      change η (ψ.toFun (K z)) (fun i => D (K (b i))) =
        η (ψ.toFun (K z)) (fun i => mfderiv 𝓘(ℝ, P₄) I₄ ψ.toFun (K z) (stdBasis 4 i))
      simp only [hb, hDv]

end IndexTheory.DeRham.OrientedBallParam.IsAffineInChart
