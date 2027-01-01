/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularTensorEnergyCoercivity
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactTensorH1Scalar
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.ScalarH10

/-! Zero-boundary Dirichlet spaces on arbitrary open domains, using the canonical H1 completion. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
open Tensor0SBundle Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A smooth-test Poincare bound extends to the actual scalar L2 class and
canonical gradient of every element of the Dirichlet completion. -/
theorem scalarH10_poincare_of_test_bound
    (g : SmoothRiemannianMetric I M) (Ω : Set M) {C : ℝ}
    (hP : ∀ S : SmoothCcTensorH1 g 0 0, S ∈ smoothScalarTestsOn g Ω →
      ‖S.toCcTensor‖ ^ 2 ≤ C * ‖covGrad g 0 0 S.toCcTensor‖ ^ 2)
    (u : scalarH10 g Ω) :
    ‖tensorH1ScalarLpNoncompact g u‖ ^ 2 ≤ C * ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 := by
  have hc : IsClosed {w : TensorH1Compl g 0 0 |
      ‖tensorH1ScalarLpNoncompact g w‖ ^ 2 ≤ C * ‖tensorCovGradL2Compl g 0 0 w‖ ^ 2} :=
    isClosed_le ((tensorH1ScalarLpNoncompact g).continuous.norm.pow 2)
      (continuous_const.mul ((tensorCovGradL2Compl g 0 0).continuous.norm.pow 2))
  apply (closure_minimal (t := {w : TensorH1Compl g 0 0 |
    ‖tensorH1ScalarLpNoncompact g w‖ ^ 2 ≤ C * ‖tensorCovGradL2Compl g 0 0 w‖ ^ 2}) ?_ hc)
    u.property
  rintro w ⟨S, hS, rfl⟩
  change ‖tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 S)‖ ^ 2 ≤
    C * ‖tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 S)‖ ^ 2
  rw [tensorH1ScalarLpNoncompact_smooth, Lp.norm_toLp,
    ← SmoothCcTensor.norm_eq_scalar0_eLpNorm,
    tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe, UniformSpace.Completion.norm_coe]
  exact hP S hS

/-- The H1 norm has the same quantitative coercivity, with the added gradient
component explicitly contributing one. -/
theorem scalarH10_coercivity_of_test_bound
    (g : SmoothRiemannianMetric I M) (Ω : Set M) {C : ℝ}
    (hP : ∀ S : SmoothCcTensorH1 g 0 0, S ∈ smoothScalarTestsOn g Ω →
      ‖S.toCcTensor‖ ^ 2 ≤ C * ‖covGrad g 0 0 S.toCcTensor‖ ^ 2)
    (u : scalarH10 g Ω) :
    ‖u‖ ^ 2 ≤ (C + 1) * ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 := by
  have hp := scalarH10_poincare_of_test_bound g Ω hP u
  have hnorm := tensorH1Compl_norm_sq_components_noncompact g 0 0 (u : TensorH1Compl g 0 0)
  have hs : ‖tensorH1ScalarLpNoncompact g u‖ = ‖TensorH1ComplToTensorL2 g 0 0 u‖ :=
    tensorScalarToLpNoncompact_norm g _
  rw [hs] at hp
  change ‖(u : TensorH1Compl g 0 0)‖ ^ 2 ≤ _
  nlinarith

end RicciFlow.Analysis.Elliptic
