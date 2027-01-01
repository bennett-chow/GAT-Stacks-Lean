/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiExteriorBoundsPrincipal

/-! # Physical Bianchi jets for arbitrary actual principal tensor germs -/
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

/-- The actual principal tensor germ alone supplies the physical projection
and Hessian bounds. No synchronous coefficients, eigenvector orientation or
bounded field extension is an input. Constants precede every support and test. -/
theorem original_inner_bianchi_actual_principal_jets_of_zero_avr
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
      BianchiActualPrincipalGerm g f x ν n →
      ((w : M → ℝ) =ᶠ[𝓝 x] fun y =>
        signedPrincipalSpectrum g y (potentialUnitNormal g f y) 0) →
      Real.sqrt (normSq0S g x 3 (metricNabla0S g (bianchiLowerPlaneTensor g ν n) x)) ≤ P ∧
      Real.sqrt (normSq0S g x 2 (metricNabla0S g
        (partialEval0SField (metricTensorField g) (bianchiTopGradient g w)) x)) ≤ H := by
  obtain ⟨P,H,δP,hP,hH,hδP,hjet⟩ := original_inner_bianchi_physical_jets_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  obtain ⟨γ,δD,_,hδD,hdom⟩ := original_inner_ratio_top_domain_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  refine ⟨P,H,min δP δD,hP,hH,lt_min hδP hδD,?_⟩
  intro δ hδ
  obtain ⟨FP,hFP,hJP⟩ := hjet δ ⟨hδ.1,hδ.2.trans (min_le_left _ _)⟩
  obtain ⟨FD,_,hJD⟩ := hdom δ ⟨hδ.1,hδ.2.trans (min_le_right _ _)⟩
  refine ⟨max FP FD,hFP.trans (le_max_left _ _),?_⟩
  intro x hx hS μ hr ν n w hprincipal hw
  have hxP := (le_max_left _ _).trans hx
  have hxD := (le_max_right _ _).trans hx
  have hfx := hFP.trans hxP
  have hp : 0 < normGradSqFun g f x := by have he := hn.2.2 x; linarith
  obtain ⟨_,hpatch⟩ := hJD x hxD hS hr
  obtain ⟨n',⟨patch⟩,hPgerm⟩ := exists_bianchi_coefficient_patch_of_principal_germ
    hdim x hp ν n w hw hprincipal hpatch
  have hb := hJP x hxP hS hr ν n' w patch
  constructor
  · rw [axial_metricNabla_congr_of_germ g hPgerm]
    exact hb.1
  · exact hb.2

end RicciFlow.VolumeDichotomy
