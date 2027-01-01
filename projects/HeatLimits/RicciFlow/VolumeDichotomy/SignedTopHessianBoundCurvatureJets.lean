/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBandRadialBounds

/-! # A uniform finite actual curvature jet package -/
noncomputable section
open Bundle Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology BigOperators Matrix Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original curvature estimates provide one constant and exterior
threshold for every genuine covariant curvature jet through order two. -/
theorem original_curvature_jets_through_two_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F K : ℝ, 11 ≤ F ∧ 0 < K ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ j : ℕ, j ≤ 2 → Real.sqrt (normSq0S g x (4+j)
        (iterCov g 4 (metricRm04 g) j x)) ≤ K := by
  obtain ⟨F₀,K₀,hF₀,hK₀,h₀⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 0
  obtain ⟨F₁,K₁,_,hK₁,h₁⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 1
  obtain ⟨F₂,K₂,_,hK₂,h₂⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 2
  refine ⟨max F₀ (max F₁ F₂),K₀+K₁+K₂,
    hF₀.trans (le_max_left _ _),by positivity,?_⟩
  intro x hx hS j hj
  have hx₀ := (le_max_left _ _).trans hx
  have hx₁ := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx₂ := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have he : Real.sqrt (normSq0S g x (4+j) (iterCov g 4 (metricRm04 g) j x)) =
      curvDerivNorm j g x := by
    rw [curvDerivNorm,curvDerivNormSq,curvCovDeriv_normSq_eq]
  rw [he]
  interval_cases j
  · linarith [h₀ x hx₀ hS]
  · linarith [h₁ x hx₁ hS]
  · linarith [h₂ x hx₂ hS]

end RicciFlow.VolumeDichotomy
