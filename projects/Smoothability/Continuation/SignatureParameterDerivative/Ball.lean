import Continuation.SignatureParameterDerivative.Coordinates
import Continuation.SignatureParameterDerivative.ParamSimplex
import Continuation.SignatureOrientedSimplex.PointCalibration

/-! The signed tangent fundamental class has coefficient one on every positive parameter ball. -/
noncomputable section
open CategoryTheory Set Bundle Metric Manifold DifferentialGeometry DifferentialGeometry.Topology
open IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open OrientedBallLocalHomology IntegralParamOrientation IntegralSmoothRelativeSimplex
open LocalHomologyTransition TangentChartCoordinateOrientation IntegralModelSimplex
open IntegralPointSimplexCalibration4 IntegralLocalOrientationCalibration4
open IntegralRealSmoothHomology
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "P₄" => Fin 4 → ℝ
local notation "I₄" => 𝓘(ℝ, E₄)
local notation "K₄" => (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ))
variable {M : Type} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]

/-- The normalized preferred chart acts on the actual integral simplex by the determinant
sign of its transition from the positive parameter. -/
theorem normalizedChart_parameter_simplex [T1Space M]
    (o : ManifoldOrientation I₄ M 4) (ψ : OrientedBallParam 3 o)
    (p : M) (y : P₄) (hy : y ∈ ψ.domain) (hx : ψ.toFun y ∈ (chartAt E₄ p).source)
    (hnorm : ‖y‖ < 1 / ((3 : ℝ) + 1))
    (hσ : ∀ (i : Fin 5) t, (ψ.simplex.face i).1 t ∈ ({ψ.toFun y}ᶜ : Set M)) :
    (normalizedLocalHomologyIso 4
      ((chartAt E₄ p).trans
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).toHomeomorph.toOpenPartialHomeomorph)
      (ψ.toFun y) ⟨hx, Set.mem_univ _⟩).hom.hom
        (integralSmoothRelativeClass (I := I₄) 3 ({ψ.toFun y}ᶜ : Set M) ψ.simplex hσ) =
      (SignType.sign (LinearMap.det
        (fderiv ℝ (fun z => K₄ (chartAt E₄ p (ψ.toFun z))) y).toLinearMap) : ℤ) •
        integralModelSimplex 3 := by
  let K : E₄ ≃L[ℝ] P₄ := K₄
  let e := (chartAt E₄ p).trans K.toHomeomorph.toOpenPartialHomeomorph
  let g := (partialHomeomorph ψ).trans e
  have he : ψ.toFun y ∈ e.source := ⟨hx, Set.mem_univ _⟩
  have hg : y ∈ g.source := ⟨hy, he⟩
  have hb : ψ.toFun y ∈ (trivializationAt E₄ (TangentSpace I₄) p).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  let B := (trivializationAt E₄ (TangentSpace I₄) p).continuousLinearEquivAt ℝ (ψ.toFun y) hb
  obtain ⟨A, hAv, -⟩ := ψ.orientation_eq y hy
  have hA : mfderiv 𝓘(ℝ, P₄) I₄ ψ.toFun y = A.toContinuousLinearMap := by
    ext v
    exact (hAv v).symm
  have hψ : HasMFDerivAt 𝓘(ℝ, P₄) I₄ ψ.toFun y A.toContinuousLinearMap := by
    rw [← hA]
    exact ((ψ.contMDiffOn.contMDiffAt (ψ.isOpen_domain.mem_nhds hy)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  let C := (A.trans B).trans K
  have hd : HasFDerivAt g C.toContinuousLinearMap y :=
    K.hasFDerivAt.comp y ((hasMFDerivAt_chartAt_trivialization p (ψ.toFun y) hx).comp y
      hψ).hasFDerivAt
  have hdinv : HasFDerivAt g.symm C.symm.toContinuousLinearMap (g y) := by
    apply g.hasFDerivAt_symm (g.map_source hg)
    rwa [g.left_inv hg]
  have hxp : ψ.toFun y ∈ ψ.imageOpens := ⟨y, hy, rfl⟩
  have hleft : (partialHomeomorph ψ).symm (ψ.toFun y) = y := (partialHomeomorph ψ).left_inv hy
  have hsign := normalizedLocalMaps_transition_sign (partialHomeomorph ψ).symm e (ψ.toFun y) hxp he
  simp only [OpenPartialHomeomorph.symm_symm] at hsign
  have hd' : HasFDerivAt g C.toContinuousLinearMap ((partialHomeomorph ψ).symm (ψ.toFun y)) := by
    simpa only [hleft] using hd
  have hi' : DifferentiableAt ℝ g.symm (g ((partialHomeomorph ψ).symm (ψ.toFun y))) := by
    simpa only [hleft] using hdinv.differentiableAt
  have h := hsign hd'.differentiableAt hi'
  erw [hd'.fderiv] at h
  have hn : Module.finrank ℝ P₄ = 4 := by simp
  erw [hn] at h
  let u := integralSmoothRelativeClass (I := I₄) 3 ({ψ.toFun y}ᶜ : Set M) ψ.simplex hσ
  have hv := LinearMap.congr_fun h u
  change (SignType.sign (LinearMap.det C.toLinearEquiv.toLinearMap) : ℤ) •
    (normalizedLocalHomologyIso 4 (partialHomeomorph ψ).symm (ψ.toFun y) hxp).hom.hom u =
      (normalizedLocalHomologyIso 4 e (ψ.toFun y) he).hom.hom u at hv
  have hnorm' : ‖(partialHomeomorph ψ).symm (ψ.toFun y)‖ < 1 / ((3 : ℝ) + 1) := by
    rwa [hleft]
  have hu : (normalizedLocalHomologyIso 4
      (partialHomeomorph ψ).symm (ψ.toFun y) hxp).hom.hom u = integralModelSimplex 3 :=
    normalizedInverseMap_simplexClass ψ (ψ.toFun y) hxp hnorm' hσ
  rw [hu] at hv
  change (normalizedLocalHomologyIso 4 e (ψ.toFun y) he).hom.hom u =
    (SignType.sign (LinearMap.det (fderiv ℝ g y).toLinearMap) : ℤ) • integralModelSimplex 3
  rw [hd.fderiv]
  exact hv.symm

variable [T2Space M] [CompactSpace M]

/-- The selected tangent-oriented integral class has the unit-simplex restriction at every
point inside an allowed positive chart ball. -/
theorem tangentOrientedIntegralClass_pointCalibration (o : ManifoldOrientation I₄ M 4) :
    IntegralOrientedPointSimplexCalibration4 o (tangentOrientedIntegralClass o) := by
  intro ψ r _ hr x hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hr1 : r ≤ 1 := by norm_num at hr; linarith
  have hyD := ψ.closedBall_subset (Metric.closedBall_subset_closedBall hr1 hy)
  have hnorm : ‖y‖ < 1 / ((3 : ℝ) + 1) := (mem_closedBall_zero_iff.mp hy).trans_lt hr
  let p := ψ.toFun y
  have hxc := mem_chart_source E₄ p
  let K : E₄ ≃L[ℝ] P₄ := K₄
  let e := (chartAt E₄ p).trans K.toHomeomorph.toOpenPartialHomeomorph
  have he : ψ.toFun y ∈ e.source := ⟨hxc, Set.mem_univ _⟩
  apply (normalizedLocalHomologyIso 4 e (ψ.toFun y) he).toLinearEquiv.injective
  exact (normalizedChart_parameter_integralClass o ψ p y hyD hxc).trans
    (normalizedChart_parameter_simplex o ψ p y hyD hxc hnorm _).symm

/-- Each actual parameter-ball restriction equals the original integral simplex class. -/
theorem tangentOrientedIntegralClass_ballCalibration (o : ManifoldOrientation I₄ M 4) :
    IntegralOrientedBallCalibration4 o (tangentOrientedIntegralClass o) :=
  integralOrientedBallCalibration4_of_pointSimplex o _
    (tangentOrientedIntegralClass_pointCalibration o)

/-- The canonical smooth real lift of the tangent-oriented integral class satisfies the
coefficient-one characterization of a smooth fundamental class. -/
theorem tangentOrientedIntegralClass_isSmoothFundamental (o : ManifoldOrientation I₄ M 4) :
    IsSmoothFundamentalClass o (integralRealSmoothHomology I₄ 4 (tangentOrientedIntegralClass o)) :=
  isSmoothFundamentalClass_of_integralOrientedBallCalibration4 o _
    (tangentOrientedIntegralClass_ballCalibration o)

end IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
