/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedJointDivergenceAtlas
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationGlobal
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationPairing

/-! # Integrated cancellation of the two signed divergences on a common compact atlas -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology BigOperators Matrix
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
  {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {K : Set M} {k : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The combined density adds the signed-ray divergence and the weak lower
tensor divergence to the exact mixed cost paid for by the core polynomial. -/
def signedJointResidualDensity (D : SignedJointDivergenceData g f K k)
    (m : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (T : ℝ) (x : M) : ℝ :=
  axialGlobalRayDensity g f D.rayFlux D.rayRic D.b (m*D.om) T x +
    m x*(4*g.inner x (gradFun g D.w x) (gradFun g D.b x)-D.om x*D.b x)*
      gaussianWeight (f : M → ℝ) T x +
    m x*gaussianWeight (f : M → ℝ) T x*covDiv0SField g D.lowerTensor x ![D.test x]

omit [SigmaCompactSpace M] in
/-- Near each point the global residual is the exact physical expression with
the horizontal div C₀ term canceled, using the same oriented representative
in both identities. -/
theorem signed_joint_residual_eq_local [NeZero (Module.finrank ℝ E)]
    (D : SignedJointDivergenceData g f K k) (x : M) (hx : x ∈ K)
    (hw : D.w x ≠ 0) (hden : D.w x - D.b x / 2 ≠ 0)
    (m : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (T : ℝ) :
    ∃ ν n : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M),
      BianchiActualPrincipalGerm g f x ν n ∧
      let A := (metricCov g (fun y => n y) x).toLinearMap
      let Z := bianchiHorizontalTestField g ν n D.w D.ζ x
      signedJointResidualDensity D m T x =
        (m x*(D.om x*(LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x) (A*A)-
          (axialDivergence g n x)^2)+
          (axialMixedRayResidual g ν n D.w D.b D.ζ k x+
            covDiv0SField g (bianchiCenteredLowerTensor g ν n D.w D.b) x ![Z]))+
          D.om x*g.inner x (gradFun g m x) (axialYanoFlux g n x))*
            gaussianWeight (f : M → ℝ) T x := by
  obtain ⟨ν,n,hg,hX,hr,hC,hZ⟩ := D.local_data x hx
  obtain ⟨_,e,ho,h0,h1,_⟩ := hg.self_of_nhds
  have hν : g.inner x (ν x) (ν x) = 1 := by rw [← h0,ho]; simp
  have hνn : g.inner x (ν x) (n x) = 0 := by rw [← h0,← h1,ho]; norm_num
  have hu : (fun y => g.inner y (n y) (n y)) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [hg] with y hy
    obtain ⟨_,e',ho',_,h1',_⟩ := hy
    rw [← h1',ho']
    simp
  have hframe (i j) := smoothOrthoFrame_orthonormal_at_center g x i j
  have h := axial_mixed_global_signed_ray_density_identity g f D.rayRic D.rayFlux ν n
    D.w D.b D.om D.ζ m k T x (smoothOrthoFrameBasis g x)
    (fun i j => by simpa only [smoothOrthoFrameBasis_apply] using hframe i j)
    hν hu hνn hw hden (D.om_eq.filter_mono (nhds_le_nhdsSet hx))
    (D.coeff_eq.filter_mono (nhds_le_nhdsSet hx)) hX hr.self_of_nhds
  refine ⟨ν,n,hg,?_⟩
  dsimp only
  unfold signedJointResidualDensity
  have hz : D.test x = bianchiHorizontalTestField g ν n D.w D.ζ x := hZ.self_of_nhds
  rw [axial_covDiv_congr_of_germ g hC,hz]
  linear_combination h

/-- The absolute integrated error is bounded by the sum of the two *actual*
weak flux pairings. Compact support gives integrability of all three summands. -/
theorem signed_joint_integrated_residual (D : SignedJointDivergenceData g f K k)
    (m : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hm : HasCompactSupport (m : M → ℝ)) (T : ℝ) :
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    let G := gaussianWeight (f : M → ℝ) T
    let source := fun x => m x*(4*g.inner x (gradFun g D.w x) (gradFun g D.b x)-
      D.om x*D.b x)*G x
    let ray := axialGlobalRayDensity g f D.rayFlux D.rayRic D.b (m*D.om) T
    let lower := fun x => m x*G x*covDiv0SField g D.lowerTensor x ![D.test x]
    Integrable (signedJointResidualDensity D m T) μ ∧
      |(∫ x, source x ∂μ)-(∫ x, signedJointResidualDensity D m T x ∂μ)| ≤
        |∫ x, ray x ∂μ|+|∫ x, lower x ∂μ| := by
  intro μ G source ray lower
  have hG : Continuous G := (gaussianSmoothWeight f T).contMDiff.continuous
  let W : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M) :=
    ⟨gradFun g D.w,gradFun_contMDiff_total g D.w.contMDiff⟩
  let B : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M) :=
    ⟨gradFun g D.b,gradFun_contMDiff_total g D.b.contMDiff⟩
  have hs : Continuous source := (m.contMDiff.continuous.mul
    ((continuous_const.mul
      (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g W B).continuous).sub
      (D.om.contMDiff.continuous.mul D.b.contMDiff.continuous))).mul hG
  have hi := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hs
    (show HasCompactSupport source from hm.mul_right.mul_right)
  have htest : Continuous (fun x => covDiv0SField g D.lowerTensor x ![D.test x]) := by
    have h := (inner0S_contMDiff g (covDiv0SField g D.lowerTensor)
      (partialEval0SField (metricTensorField g) D.test)).continuous
    exact h.congr fun x => axial_mixed_covector_lower_pairing g x _ D.test
  have hl := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    ((m.contMDiff.continuous.mul hG).mul htest)
    (show HasCompactSupport lower from hm.mul_right.mul_right)
  have he := axialGlobalRayError_integrable g f D.rayRic D.b (m*D.om) D.rayFlux T hm.mul_right
  have hr := (integral_axialGlobalRayDensity_eq_error g f (m*D.om) D.rayFlux D.rayRic D.b T
    hm.mul_right he).1
  change Integrable ray μ at hr
  change Integrable source μ at hi
  change Integrable lower μ at hl
  refine ⟨(hr.add hi).add hl,?_⟩
  change |(∫ x, source x ∂μ)-(∫ x, (ray x+source x)+lower x ∂μ)| ≤ _
  have hrs : Integrable (fun x => ray x+source x) μ := hr.add hi
  rw [integral_add hrs hl,integral_add hr hi]
  rw [show (∫ x, source x ∂μ)-((∫ x, ray x ∂μ)+(∫ x, source x ∂μ)+(∫ x, lower x ∂μ)) =
    -((∫ x, ray x ∂μ)+(∫ x, lower x ∂μ)) by ring,abs_neg]
  exact abs_add_le _ _

end RicciFlow.VolumeDichotomy
