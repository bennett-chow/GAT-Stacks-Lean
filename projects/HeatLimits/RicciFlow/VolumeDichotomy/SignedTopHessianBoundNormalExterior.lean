/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundNormalCurvature
import RicciFlow.VolumeDichotomy.SignedGapFirstOrderExterior

/-! # Uniform genuine second normal derivatives on the exterior scalar band -/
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

/-- Uniform second normal-covector control from the original curvature jets.
The quantifiers precede every point and every smooth normal representative. -/
theorem original_normal_second_covector_bound_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ ν : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M),
      (fun y => ν y) =ᶠ[𝓝 x] potentialUnitNormal g f →
      Real.sqrt (normSq0S g x 3 (metricNabla0S g (metricNabla0S g
        (partialEval0SField (metricTensorField g) ν)) x)) ≤ C := by
  obtain ⟨F₀,K₀,hF₀,hK₀,h₀⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 0
  obtain ⟨F₁,K₁,_,hK₁,h₁⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 1
  obtain ⟨FN,N,_,hN,hν⟩ := original_normal_derivative_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  refine ⟨max F₀ (max F₁ FN),8*(32*K₁+2*(1/2+4*K₀)*N+N^2),
    hF₀.trans (le_max_left _ _),by positivity,?_⟩
  intro x hx hS ν hνg
  have hx₀ := (le_max_left _ _).trans hx
  have hx₁ := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxN := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hfx := hF₀.trans hx₀
  have herror : signedBandError (f x) ≤ 1 := by
    apply (inv_le_one₀ (Real.sqrt_pos.mpr (by linarith : 0 < 1+f x))).mpr
    exact Real.one_le_sqrt.mpr (by linarith)
  apply potential_unit_normal_second_covector_norm_le hn hdim x hfx hS ν hνg
    hK₀.le hK₁.le hN.le
  · have hh := h₀ x hx₀ hS
    rw [curvDerivNorm,curvDerivNormSq,curvCovDeriv_normSq_eq] at hh
    exact hh
  · exact h₁ x hx₁ hS
  · intro V hV
    exact (hν x hxN hS V hV).trans (mul_le_of_le_one_right hN.le herror)

end RicciFlow.VolumeDichotomy
