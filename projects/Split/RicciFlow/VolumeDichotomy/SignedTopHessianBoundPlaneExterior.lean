/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundNormalJets
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundCurvatureJets
import RicciFlow.VolumeDichotomy.SignedPlaneTensorContractionBound

/-! # Uniform genuine signed-plane tensor jets on the exterior scalar band -/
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

/-- The actual curvature and potential-normal estimates bound every genuine
signed-plane tensor jet through order two. The uniform constant is chosen
before the point and arbitrary smooth normal representative. -/
theorem original_signedPlaneTensor_jets_through_two_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ ν : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M),
      (fun y => ν y) =ᶠ[𝓝 x] potentialUnitNormal g f →
      signedTensorJetsBound g (signedPlaneTensor g ν) C x := by
  obtain ⟨FR,K,hFR,hK,hR⟩ := original_curvature_jets_through_two_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨FN,N,_,hN,hν⟩ := original_normal_covector_jets_through_two_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨C,hC,hE⟩ := exists_signedPlaneTensor_jet_bound g hdim K N hK.le hN.le
  refine ⟨max FR FN,C,hFR.trans (le_max_left _ _),hC,?_⟩
  intro x hx hS ν hνg
  exact hE x ν (hR x ((le_max_left _ _).trans hx) hS)
    (hν x ((le_max_right _ _).trans hx) hS ν hνg)

end RicciFlow.VolumeDichotomy
