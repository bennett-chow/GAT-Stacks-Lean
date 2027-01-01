/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundNormalExterior
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundNormalLowJets
import RicciFlow.VolumeDichotomy.SignedGapFirstOrderExterior

/-! # A uniform finite normal-covector jet package -/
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

/-- A single uniform constant bounds every actual normal-covector jet through
order two. This package feeds the all-covariant product/trace calculus. -/
theorem original_normal_covector_jets_through_two_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ ν : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M),
      (fun y => ν y) =ᶠ[𝓝 x] potentialUnitNormal g f → ∀ j : ℕ, j ≤ 2 →
      Real.sqrt (normSq0S g x (1+j) (iterCov g 1
        (partialEval0SField (metricTensorField g) ν) j x)) ≤ C := by
  obtain ⟨F₂,C₂,hF₂,hC₂,h₂⟩ := original_normal_second_covector_bound_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨F₁,A,_,hA,h₁⟩ := original_normal_derivative_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  refine ⟨max F₂ F₁,2+4*A+C₂,hF₂.trans (le_max_left _ _),by positivity,?_⟩
  intro x hx hS ν hν j hj
  have hx₂ := (le_max_left _ _).trans hx
  have hx₁ := (le_max_right _ _).trans hx
  have hfx := hF₂.trans hx₂
  have hp : 0 < normGradSqFun g f x := by have he := hn.2.2 x; linarith
  have hu : g.inner x (ν x) (ν x) = 1 := by
    have he : ν x = potentialUnitNormal g f x := hν.self_of_nhds
    rw [he]
    exact potentialUnitNormal_unit g f x hp
  have herror : signedBandError (f x) ≤ 1 := by
    apply (inv_le_one₀ (Real.sqrt_pos.mpr (by linarith : 0 < 1+f x))).mpr
    exact Real.one_le_sqrt.mpr (by linarith)
  have hD (V : TangentSpace 𝓘(ℝ, E) x) (hV : g.inner x V V = 1) :
      tangentMetricNorm g x (metricCov g (fun y => ν y) x V) ≤ A := by
    have hdν := (metricCov g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ν.mdifferentiableAt
      ((potentialUnitNormal_contMDiffAt g f.contMDiff x hp).mdifferentiableAt (by simp))
      univ_mem hν
    rw [congrArg (fun L => L V) hdν]
    exact (h₁ x hx₁ hS V hV).trans (mul_le_of_le_one_right hA.le herror)
  interval_cases j
  · have hh := unit_normal_covector_norm_le_two g hdim ν x hu
    change Real.sqrt (normSq0S g x 1 (partialEval0SField (metricTensorField g) ν x)) ≤ _
    linarith
  · have hh := unit_normal_covector_first_norm_le g hdim ν x hu hA.le hD
    change Real.sqrt (normSq0S g x 2 (metricNabla0S g
      (partialEval0SField (metricTensorField g) ν) x)) ≤ _
    linarith
  · have hh := h₂ x hx₂ hS ν hν
    change Real.sqrt (normSq0S g x 3 (metricNabla0S g (metricNabla0S g
      (partialEval0SField (metricTensorField g) ν)) x)) ≤ _
    linarith

end RicciFlow.VolumeDichotomy
