import Continuation.SignatureOrientedSimplex.OrientedBall
import Continuation.SignatureTangentOrientation.ChartDerivative
import Continuation.SignatureTangentOrientation.LocalFamily

/-! The sign of the actual chart derivative of a positive four-dimensional parametrization. -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open IntegralEuclideanModelSimplex TangentChartCoordinateOrientation
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "P₄" => Fin 4 → ℝ
local notation "I₄" => 𝓘(ℝ, E₄)
local notation "K₄" => (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ))
variable {M : Type} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]

open Classical in
/-- The determinant sign on the Pi parameter model is the sign of the given tangent orientation
in the preferred Euclidean chart. The base point can be anywhere in both chart domains. -/
theorem parameterChart_det_sign (o : ManifoldOrientation I₄ M 4) (ψ : OrientedBallParam 3 o)
    (p : M) (y : P₄) (hy : y ∈ ψ.domain) (hx : ψ.toFun y ∈ (chartAt E₄ p).source) :
    (SignType.sign (LinearMap.det
      (fderiv ℝ (fun z => K₄ (chartAt E₄ p (ψ.toFun z))) y).toLinearMap) : ℤ) =
      if o.inChart p (ψ.toFun y) (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)
          = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation then 1 else -1 := by
  have hb : ψ.toFun y ∈ (trivializationAt E₄ (TangentSpace I₄) p).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  let B := (trivializationAt E₄ (TangentSpace I₄) p).continuousLinearEquivAt ℝ (ψ.toFun y) hb
  obtain ⟨A, hAv, hAo⟩ := ψ.orientation_eq y hy
  have hA : mfderiv 𝓘(ℝ, P₄) I₄ ψ.toFun y = A.toContinuousLinearMap := by
    ext v
    exact (hAv v).symm
  have hψ : HasMFDerivAt 𝓘(ℝ, P₄) I₄ ψ.toFun y A.toContinuousLinearMap := by
    rw [← hA]
    exact ((ψ.contMDiffOn.contMDiffAt (ψ.isOpen_domain.mem_nhds hy)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  let K : E₄ ≃L[ℝ] P₄ := K₄
  let C := (A.trans B).trans K
  have hC : HasFDerivAt (fun z => K₄ (chartAt E₄ p (ψ.toFun z))) C.toContinuousLinearMap y :=
    K.hasFDerivAt.comp y ((hasMFDerivAt_chartAt_trivialization p (ψ.toFun y) hx).comp y
      hψ).hasFDerivAt
  let πo := (Pi.basisFun ℝ (Fin 4)).orientation
  have hor : Orientation.map (Fin 4) C.toLinearEquiv πo =
      Orientation.map (Fin 4) K.toLinearEquiv (o.inChart p (ψ.toFun y) hb) := by
    change Orientation.map _ ((A.toLinearEquiv.trans B.toLinearEquiv).trans K.toLinearEquiv)
        (Pi.basisFun ℝ (Fin 4)).orientation =
      Orientation.map _ K.toLinearEquiv (Orientation.map _ B.toLinearEquiv (o.orientation _))
    rw [DifferentialGeometry.orientation_map_trans, DifferentialGeometry.orientation_map_trans, hAo]
  have hpos : 0 < LinearMap.det C.toLinearEquiv.toLinearMap ↔
      o.inChart p (ψ.toFun y) hb = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation := by
    rw [← Orientation.map_eq_iff_det_pos πo C.toLinearEquiv (by simp), hor]
    change (Orientation.map _ K.toLinearEquiv _ = (Pi.basisFun ℝ (Fin 4)).orientation) ↔ _
    rw [← euclidean_model_orientation 4]
    exact (Orientation.map _ K.toLinearEquiv).injective.eq_iff
  rw [hC.fderiv]
  change (SignType.sign (LinearMap.det C.toLinearEquiv.toLinearMap) : ℤ) = _
  by_cases h : o.inChart p (ψ.toFun y) hb = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
  · simp only [ite_eq_left h, sign_pos (hpos.mpr h), SignType.coe_one]
  · have hneg : LinearMap.det C.toLinearEquiv.toLinearMap < 0 :=
      lt_of_le_of_ne (le_of_not_gt fun ht => h (hpos.mp ht)) C.toLinearEquiv.isUnit_det'.ne_zero
    simp only [ite_eq_right h, sign_neg hneg, SignType.coe_neg_one]

open Classical in
/-- Translating the parameterized chart to send y to zero leaves the determinant sign unchanged. -/
theorem normalizedParameterChart_det_sign (o : ManifoldOrientation I₄ M 4)
    (ψ : OrientedBallParam 3 o) (p : M) (y : P₄) (hy : y ∈ ψ.domain)
    (hx : ψ.toFun y ∈ (chartAt E₄ p).source) :
    (SignType.sign (LinearMap.det (fderiv ℝ
      (fun z => K₄ (chartAt E₄ p (ψ.toFun z)) - K₄ (chartAt E₄ p (ψ.toFun y)))
        y).toLinearMap) : ℤ) =
      if o.inChart p (ψ.toFun y) (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)
          = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation then 1 else -1 := by
  rw [fderiv_sub_const]
  exact parameterChart_det_sign o ψ p y hy hx

/-- The determinant sign acts on the historical integral model simplex by exactly the
tangent-oriented chart choice, with the original Euclidean-to-Pi basis identification. -/
theorem parameterChart_sign_smul_modelSimplex (o : ManifoldOrientation I₄ M 4)
    (ψ : OrientedBallParam 3 o) (p : M) (y : P₄) (hy : y ∈ ψ.domain)
    (hx : ψ.toFun y ∈ (chartAt E₄ p).source) :
    (SignType.sign (LinearMap.det
      (fderiv ℝ (fun z => K₄ (chartAt E₄ p (ψ.toFun z))) y).toLinearMap) : ℤ) •
        integralEuclideanModelSimplex 3 = signedChartGenerator o p (ψ.toFun y) hx := by
  classical
  rw [parameterChart_det_sign o ψ p y hy hx]
  unfold signedChartGenerator
  have hb : ψ.toFun y ∈ (trivializationAt E₄ (TangentSpace I₄) p).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  let a := o.inChart p (ψ.toFun y) hb
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
  let c := integralEuclideanModelSimplex 3
  change (if a = b then (1 : ℤ) else -1) • c = if a = b then c else -c
  split_ifs <;> simp

end IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
