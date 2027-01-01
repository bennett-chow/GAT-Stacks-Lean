/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedJointMixedIntegral
import RicciFlow.VolumeDichotomy.SignedJointWeakErrorEnvelopes

/-! # Original-shrinker constants for compact signed-ray on a spectral patch -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual joint mixed-error estimate comes with integrability of BOTH
control envelopes. All constants precede the test and its same joint atlas;
there is no caller measurability or integrability premise about a local energy X. -/
theorem original_joint_weak_error_integrable_bound_of_zero_avr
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
        Integrable ray μ ∧ Integrable lower μ ∧
        |(∫ x, m x * (4 * g.inner x (gradFun g D.w x) (gradFun g D.b x) -
              D.om x * D.b x) * G x ∂μ) -
          (∫ x, signedJointResidualDensity D m T x ∂μ)| ≤
            (∫ x, ray x ∂μ) + L * ∫ x, lower x ∂μ := by
  obtain ⟨C,R,L,δ₀,hC,hR,hL,hδ₀,hbound⟩ := original_joint_mixed_integral_bound_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  refine ⟨C,R,L,δ₀,hC,hR,hL,hδ₀,?_⟩
  intro δ hδ
  obtain ⟨F,hF,hpoint⟩ := hbound δ hδ
  refine ⟨F,hF,?_⟩
  intro m k D hm hpos s hband T hT μ G ray lower
  refine ⟨joint_weak_ray_envelope_integrable D m T C R hm (fun x hx =>
    hF.trans (hband x hx).1),joint_weak_bianchi_envelope_integrable D m T hm hpos
      (fun _ hx => hx),?_⟩
  exact hpoint m k D hm hpos hband T hT

end RicciFlow.VolumeDichotomy
