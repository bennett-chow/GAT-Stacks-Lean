/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundExterior
import RicciFlow.VolumeDichotomy.SignedTopProjectionBoundRepresentativeExterior
import RicciFlow.VolumeDichotomy.SignedInnerTopDomain
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipalCanonical

/-! # Physical Bianchi jets from the actual inner ratio geometry -/
noncomputable section
open Bundle Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators Matrix Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual local principal data, with only geometric equalities of germs.
No derivative bounds are part of this interface. A sign may be chosen separately
on every patch; the projection estimate transfers to its given representatives. -/
structure BianchiExteriorPrincipalPatch (x : M)
    (ν n : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M)) (w : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) where
  basis : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x)
  frame : PotentialSynchronousFrameAt g f x (fun i => basis i.succ)
  diagonal : pointwiseHorizontalHodgeMatrix g x (fun i => basis i.succ) =
    Matrix.diagonal (signedPrincipalSpectrum g x (potentialUnitNormal g f x))
  coefficients : Fin 3 → C^∞⟮𝓘(ℝ, E), M; ℝ⟯
  centered : ∀ j, coefficients j x = if j = 0 then 1 else 0
  eigen_germ : ∀ᶠ y in 𝓝 x,
    g.inner y (topCoefficientsField frame.horizontal coefficients y)
      (topCoefficientsField frame.horizontal coefficients y) = 1 ∧
    g.inner y (topCoefficientsField frame.horizontal coefficients y) (frame.normal y) = 0 ∧
    horizontalHodgeSectionalMatrix g frame.horizontal y *ᵥ (fun j => coefficients j y) =
      Matrix.trace (horizontalHodgeSectionalMatrix g frame.horizontal y *
        topLineProjection (horizontalHodgeSectionalMatrix g frame.horizontal y)) •
          (fun j => coefficients j y)
  normal_germ : (fun y => ν y) =ᶠ[𝓝 x] fun y => frame.normal y
  axis_germ : (fun y => n y) =ᶠ[𝓝 x] fun y => topCoefficientsField frame.horizontal coefficients y
  value_germ : (w : M → ℝ) =ᶠ[𝓝 x] fun y =>
    Matrix.trace (horizontalHodgeSectionalMatrix g frame.horizontal y *
      topLineProjection (horizontalHodgeSectionalMatrix g frame.horizontal y))

/-- Uniform genuine projection and scalar Hessian bounds on the sufficiently
remote inner ratio band. Constants precede the joining scale, support and test.
Every local patch may choose its own axis sign. -/
theorem original_inner_bianchi_physical_jets_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c) :
    ∃ P H δ₀ : ℝ, 0 < P ∧ 0 < H ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀,
      ∃ F : ℝ, 11 ≤ F ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      let μ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
      (μ 1+μ 2)/μ 0 ≤ 4*δ →
      ∀ (ν n : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M)) (w : C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
      BianchiExteriorPrincipalPatch (g := g) (f := f) x ν n w →
      Real.sqrt (normSq0S g x 3 (metricNabla0S g (bianchiLowerPlaneTensor g ν n) x)) ≤ P ∧
      Real.sqrt (normSq0S g x 2 (metricNabla0S g
        (partialEval0SField (metricTensorField g) (bianchiTopGradient g w)) x)) ≤ H := by
  obtain ⟨γ,δ₀,hγ,hδ₀,hdom⟩ := original_inner_ratio_top_domain_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  obtain ⟨FP,P,hFP,hP,hproj⟩ := original_principal_representative_projection_bound_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hγ
  obtain ⟨FH,H,_,hH,hhess⟩ := original_top_physical_hessian_bound_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hγ
  refine ⟨P,H,δ₀,hP,hH,hδ₀,?_⟩
  intro δ hδ
  obtain ⟨FD,_,hD⟩ := hdom δ hδ
  refine ⟨max FP (max FH FD),hFP.trans (le_max_left _ _),?_⟩
  intro x hx hS μ hratio ν n w patch
  have hxP := (le_max_left _ _).trans hx
  have hxH := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxD := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  obtain ⟨hgap,hpatch⟩ := hD x hxD hS hratio
  have hd := patch.frame.hodge_center.trans patch.diagonal
  have htop := hpatch patch.basis patch.frame patch.diagonal
  constructor
  · exact hproj x hxP hS _ patch.frame μ 0 hd hgap htop patch.coefficients
      patch.centered patch.eigen_germ ν n patch.normal_germ patch.axis_germ
  · exact hhess x hxH hS _ patch.frame μ 0 hd hgap htop patch.coefficients
      patch.centered patch.eigen_germ w patch.value_germ

end RicciFlow.VolumeDichotomy
