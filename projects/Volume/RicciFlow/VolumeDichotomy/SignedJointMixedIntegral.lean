/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedJointDivergenceAtlas
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasData
import RicciFlow.VolumeDichotomy.SignedAxialGlobalOriginal

import RicciFlow.VolumeDichotomy.SignedJointDivergenceRay
import RicciFlow.VolumeDichotomy.SignedJointDivergenceDensity
import RicciFlow.VolumeDichotomy.SignedBianchiExteriorBoundsJoint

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

/-- Integrated replacement of the two mixed terms by the unsigned physical residual.
Both weak flux errors are evaluated using the same actual test and compact atlas.
Their constants precede the band width, the coefficients and the temperature. -/
theorem original_joint_mixed_integral_bound_of_zero_avr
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
          (s x 1+s x 2)/s x 0 ≤ 4*δ) → ∀ T > (0:ℝ),
        let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
        let G := gaussianWeight (f : M → ℝ) T
        |(∫ x, m x*(4*g.inner x (gradFun g D.w x) (gradFun g D.b x)-D.om x*D.b x)*G x ∂μ)-
          (∫ x, signedJointResidualDensity D m T x ∂μ)| ≤
          (∫ x, |m x*D.om x| * (C*signedBandError (f x)+T⁻¹*(4*R+1/2))*G x ∂μ)+
          L*(∫ x, G x*(s x 2-s x 1)*(m x+Real.sqrt (normGradSqFun g m x)*
            Real.sqrt (normGradSqFun g D.w x)) ∂μ) := by
  obtain ⟨Fr,C,R,hFr,hC,hR,hray⟩ := original_joint_divergence_ray_bound_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude
  obtain ⟨L,δ₀,hL,hδ,hlower⟩ := original_inner_joint_bianchi_integral_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  refine ⟨C,R,L,δ₀,hC,hR,hL,hδ,?_⟩
  intro δ hd
  obtain ⟨Fb,_,hB⟩ := hlower δ hd
  refine ⟨max Fr Fb,hFr.trans (le_max_left _ _),?_⟩
  intro m k D hm hmpos s hband T hT μ G
  have h₁ := hray D (fun x hx => ⟨(le_max_left _ _).trans (hband x hx).1,(hband x hx).2.1⟩)
    m hm Subset.rfl T hT
  have h₂ := hB _ k D m T hm hmpos Subset.rfl
    (fun x hx => ⟨(le_max_right _ _).trans (hband x hx).1,(hband x hx).2⟩)
  exact (signed_joint_integrated_residual D m hm T).2.trans (add_le_add h₁ h₂)

end RicciFlow.VolumeDichotomy
