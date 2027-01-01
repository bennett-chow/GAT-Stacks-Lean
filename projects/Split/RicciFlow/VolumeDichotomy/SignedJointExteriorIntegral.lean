/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedJointWeakErrorIntegrated
import RicciFlow.VolumeDichotomy.SignedJointMixedIntegral
import RicciFlow.VolumeDichotomy.SignedJointWeakErrorEnvelopes

/-! # Removing the mixed divergence terms from the tested exterior integral -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integrate a tested differential inequality after its principal-energy costs
have been paid pointwise. The two mixed divergence terms disappear and leave
only the explicit Gaussian ray error. All geometric integrability is supplied by
the actual compact fields, including at a tie of the lower eigenvalues. -/
theorem original_signed_exterior_integral_of_test_bound
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c) :
    ∃ C R L δ₀ : ℝ, 0 < C ∧ 0 < R ∧ 0 < L ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀,
      ∃ F : ℝ, 11 ≤ F ∧ ∀ (m : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (k : ℝ)
        (D : SignedJointDivergenceData g f (tsupport (m : M → ℝ)) k),
        HasCompactSupport (m : M → ℝ) → (∀ x, 0 ≤ m x) →
        let s := fun x => signedPrincipalSpectrum g x (potentialUnitNormal g f x)
        (∀ x ∈ tsupport (m : M → ℝ), F ≤ f x ∧ metricScalarAt g x ≤ 5 ∧
          (s x 1 + s x 2) / s x 0 ≤ 4 * δ) → ∀ T > (0 : ℝ),
        let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
        let G := gaussianWeight (f : M → ℝ) T
        let ray := fun x => |(m * D.om) x| *
          (C * signedBandError (f x) + T⁻¹ * (4 * R + 1 / 2)) * G x
        let lower := fun x => G x * (s x 2 - s x 1) *
          (m x + Real.sqrt (normGradSqFun g m x) * Real.sqrt (normGradSqFun g D.w x))
        ∀ (density pay : M → ℝ), Integrable density μ → Integrable pay μ →
          (∀ x, density x - m x*(4*g.inner x (gradFun g D.w x) (gradFun g D.b x)-
            D.om x*D.b x)*G x + signedJointResidualDensity D m T x + L*lower x ≤ pay x) →
          (∫ x, density x ∂μ) ≤ (∫ x, pay x ∂μ) + ∫ x, ray x ∂μ := by
  obtain ⟨C,R,L,δ₀,hC,hR,hL,hδ₀,hbound⟩ := original_joint_weak_error_integrable_bound_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  refine ⟨C,R,L,δ₀,hC,hR,hL,hδ₀,?_⟩
  intro δ hδ
  obtain ⟨F,hF,hfamily⟩ := hbound δ hδ
  refine ⟨F,hF,?_⟩
  intro m k D hm hmpos s hband T hT μ G ray lower density pay hdensity hpay hp
  obtain ⟨_,hlower,hweak⟩ := hfamily m k D hm hmpos hband T hT
  let source := fun x => m x*(4*g.inner x (gradFun g D.w x) (gradFun g D.b x)-
    D.om x*D.b x)*G x
  let W : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M) :=
    ⟨gradFun g D.w,gradFun_contMDiff_total g D.w.contMDiff⟩
  let B : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M) :=
    ⟨gradFun g D.b,gradFun_contMDiff_total g D.b.contMDiff⟩
  have hs : Continuous source := (m.contMDiff.continuous.mul
    ((continuous_const.mul
      (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g W B).continuous).sub
      (D.om.contMDiff.continuous.mul D.b.contMDiff.continuous))).mul
        (gaussianSmoothWeight f T).contMDiff.continuous
  have hi := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hs
    (show HasCompactSupport source from hm.mul_right.mul_right)
  change Integrable source μ at hi
  have hres := (signed_joint_integrated_residual D m hm T).1
  change Integrable (signedJointResidualDensity D m T) μ at hres
  change Integrable lower μ at hlower
  have hsub : Integrable (fun x => density x - source x) μ := hdensity.sub hi
  have hpre : Integrable (fun x => density x - source x + signedJointResidualDensity D m T x) μ :=
    hsub.add hres
  have htest := integral_mono (hpre.add (hlower.const_mul L)) hpay hp
  change (∫ x, (density x - source x + signedJointResidualDensity D m T x) +
    L*lower x ∂μ) ≤ _ at htest
  rw [integral_add hpre (hlower.const_mul L),integral_add hsub hres,
    integral_sub hdensity hi,integral_const_mul] at htest
  change |(∫ x, source x ∂μ)-(∫ x, signedJointResidualDensity D m T x ∂μ)| ≤
    (∫ x, ray x ∂μ)+L*(∫ x, lower x ∂μ) at hweak
  linarith only [htest,(le_abs_self _).trans hweak]

end RicciFlow.VolumeDichotomy
