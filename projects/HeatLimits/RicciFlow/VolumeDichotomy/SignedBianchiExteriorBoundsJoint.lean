/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiExteriorBoundsUnoriented
import RicciFlow.VolumeDichotomy.SignedJointDivergenceAtlas

/-! # The common-atlas canonical Bianchi integral -/
noncomputable section
open Bundle Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators Matrix Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The Bianchi estimate for the same joint atlas fields used by the Yano
identity. The constants are chosen before the compact set, joining coefficient,
scalar test, temperature and supplied joint data. In particular the test may
be the actual joined multiplier λθ. -/
theorem original_inner_joint_bianchi_integral_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c) :
    let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
    ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀, ∃ F : ℝ, 11 ≤ F ∧
      ∀ (K : Set M) (k : ℝ) (D : SignedJointDivergenceData g f K k)
        (a : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (T : ℝ),
      HasCompactSupport (a : M → ℝ) → (∀ x, 0 ≤ a x) →
      tsupport (a : M → ℝ) ⊆ K →
      (∀ x ∈ tsupport (a : M → ℝ), F ≤ f x ∧ metricScalarAt g x ≤ 5 ∧
        (μ x 1 + μ x 2) / μ x 0 ≤ 4 * δ) →
      |∫ x, a x * gaussianWeight (f : M → ℝ) T x *
        covDiv0SField g D.lowerTensor x ![D.test x]
        ∂(riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)| ≤
      C * ∫ x, gaussianWeight (f : M → ℝ) T x * (μ x 2 - μ x 1) *
        (a x + Real.sqrt (normGradSqFun g a x) * Real.sqrt (normGradSqFun g D.w x))
        ∂(riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) := by
  intro μ
  obtain ⟨C,δ₀,hC,hδ₀,hbound⟩ := original_inner_unoriented_bianchi_integral_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  refine ⟨C,δ₀,hC,hδ₀,?_⟩
  intro δ hδ
  obtain ⟨F,hF,hb⟩ := hbound δ hδ
  refine ⟨F,hF,?_⟩
  intro K k D a T ha hapos hsupport hband
  apply hb a T D.lowerTensor D.test D.w D.b D.ζ ha hapos hband
  · intro x hx
    obtain ⟨ν,n,hp,_,_,hC,hZ⟩ := D.local_data x (hsupport hx)
    exact ⟨ν,n,hp,hC,hZ⟩
  · intro x hx
    exact ⟨D.top_eq.filter_mono (nhds_le_nhdsSet (hsupport hx)),
      D.trace_eq.filter_mono (nhds_le_nhdsSet (hsupport hx))⟩
  · intro x hx
    exact D.coeff_eq.filter_mono (nhds_le_nhdsSet (hsupport hx))

end RicciFlow.VolumeDichotomy
