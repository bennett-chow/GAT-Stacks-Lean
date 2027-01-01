/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashBoundedTimeJets
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryEuclideanHeatConstant

/-! # Actual bounded continuous constant-diffusion heat jets -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.Euclidean DifferentialGeometry.Analysis.Schauder
open scoped Topology NNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The actual limit equation in literal curried-Hessian form. -/
theorem RegularNativeKernelBlowupLimit.matrix_heat_equation
    {φ : F.RegularChart} {p : φ.Carrier} {t : φ.times} {r : ℕ → ℝ≥0}
    (B : RegularNativeKernelBlowupLimit φ p t r) {σ : ℝ} (hσ : 0 < σ)
    (x : φ.Coord) :
    deriv (fun τ => B.kernelLimit τ x) σ =
      matrixLap (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p)⁻¹
        (fderiv ℝ (fderiv ℝ (B.kernelLimit σ)) x) := by
  have h := B.equation σ hσ x
  simp only [parabolicNondivergenceOperator,parabolicVariableMatrixOperator,
    parabolicLowerOrderTerm,parabolicPotentialTerm,parabolicDriftTerm,
    parabolicTimeDerivative,parabolicVariableMatrixLap,parabolicSpatialJet,
    parabolicPoint_time,parabolicPoint_space,Pi.add_apply,Pi.sub_apply,
    zero_smul,Finset.sum_const_zero,add_zero,sub_zero,
    hessianCurryEquiv_iteratedFDeriv_two_eq_fderiv] at h
  exact sub_eq_zero.mp h

/-- The same actual limit admits literal bounded continuous heat jets,
including a genuine derivative in the bounded-function norm. -/
theorem RegularNativeKernelBlowupLimit.exists_bounded_heat_jets
    {φ : F.RegularChart} {p : φ.Carrier} {t : φ.times} {r : ℕ → ℝ≥0}
    (B : RegularNativeKernelBlowupLimit φ p t r) :
    ∃ u dt : ℝ → BoundedContinuousFunction φ.Coord ℝ,
    ∃ du : ℝ → BoundedContinuousFunction φ.Coord (φ.Coord →L[ℝ] ℝ),
    ∃ dd : ℝ → BoundedContinuousFunction φ.Coord (φ.Coord →L[ℝ] φ.Coord →L[ℝ] ℝ),
      (∀ σ : ℝ, 0 < σ → ∀ x, u σ x = B.kernelLimit σ x) ∧
      (∀ σ : ℝ, 0 < σ → HasDerivAt u (dt σ) σ) ∧
      (∀ σ : ℝ, 0 < σ → ∀ x, HasFDerivAt (u σ : φ.Coord → ℝ) (du σ x) x) ∧
      (∀ σ : ℝ, 0 < σ → ∀ x,
        HasFDerivAt (du σ : φ.Coord → φ.Coord →L[ℝ] ℝ) (dd σ x) x) ∧
      (∀ σ : ℝ, 0 < σ → ∀ x,
        dt σ x = matrixLap (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p)⁻¹
          (dd σ x)) := by
  obtain ⟨u,du,dd,hu,hdu,hdd,hs,hs2⟩ := B.exists_bounded_spatial_jets
  obtain ⟨dt,hdt,ht⟩ := B.exists_bounded_time_derivative u hu
  refine ⟨u,dt,du,dd,hu,ht,hs,hs2,?_⟩
  intro σ hσ x
  rw [hdt σ hσ x,hdd σ hσ x]
  exact B.matrix_heat_equation hσ x

end RicciFlow.VolumeDichotomy.Closing
