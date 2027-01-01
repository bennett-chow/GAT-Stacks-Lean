/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.WeightedPoisson
import RicciFlow.Analysis.Elliptic.WeightedFormBounds

/-! # The normalized Poisson form on a fixed Sobolev space

Adding the product of the weighted means removes the constant kernel without
changing the underlying Sobolev space as the density varies.
-/

noncomputable section
open Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff InnerProductSpace

namespace RicciFlow.Analysis

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The weak form of the weighted Laplacian plus its averaging projection. -/
def weightedPoissonForm (g : SmoothRiemannianMetric I M) (ρ : C^∞⟮I, M; ℝ⟯) :
    H1Compl g →L[ℝ] H1Compl g →L[ℝ] ℝ :=
  weightedDirichletForm g ρ + (weightedMean g ρ).smulRight (weightedMean g ρ)

/-- Evaluation displays the normalization term explicitly. -/
theorem weightedPoissonForm_apply (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (u v : H1Compl g) :
    weightedPoissonForm g ρ u v = weightedDirichletForm g ρ u v +
      weightedMean g ρ u * weightedMean g ρ v := rfl

/-- The fixed-space normalized form is symmetric. -/
theorem weightedPoissonForm_symm (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (u v : H1Compl g) :
    weightedPoissonForm g ρ u v = weightedPoissonForm g ρ v u := by
  simp only [weightedPoissonForm_apply, weightedDirichletForm_symm g ρ u v, mul_comm]

/-- The weighted scalar energy decomposes into its centered part and squared mean. -/
theorem weightedL2Form_center_self (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (hmass : (∫ x, ρ x ∂riemannianVolumeMeasure I M g) = 1)
    (u : H1Compl g) :
    weightedL2Form g ρ (weightedCenter g ρ u) (weightedCenter g ρ u) =
      weightedL2Form g ρ u u - (weightedMean g ρ u)^2 := by
  change weightedL2Form g ρ (u - weightedMean g ρ u • oneH1 g)
    (u - weightedMean g ρ u • oneH1 g) = _
  simp only [map_sub, map_smul, sub_apply, smul_apply,
    smul_eq_mul, weightedL2Form_one_right, weightedL2Form_symm g ρ (oneH1 g) u,
    weightedMean_oneH1, hmass]
  ring

/-- A positive density and weighted Poincaré control the normalized form on
the whole fixed H1 space, including constants. -/
theorem weightedPoissonForm_coercive (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (hmass : (∫ x, ρ x ∂riemannianVolumeMeasure I M g) = 1)
    {m C : ℝ} (hm : 0 < m) (hρ : ∀ x, m ≤ ρ x) (hC : 0 ≤ C)
    (hP : ∀ u : H1Compl g, weightedMean g ρ u = 0 →
      weightedL2Form g ρ u u ≤ C * weightedDirichletForm g ρ u u) :
    IsCoercive (weightedPoissonForm g ρ) := by
  refine ⟨m / (C+1), div_pos hm (by linarith), ?_⟩
  intro u
  have hp := hP (weightedCenter g ρ u) (weightedMean_center g ρ hmass u)
  rw [weightedL2Form_center_self g ρ hmass, weightedDirichletForm_center_right,
    weightedDirichletForm_symm g ρ (weightedCenter g ρ u) u,
    weightedDirichletForm_center_right] at hp
  have hb := weightedForms_control_H1 g ρ m hρ u
  rw [weightedPoissonForm_apply]
  have hcmean : 0 ≤ C * (weightedMean g ρ u)^2 := mul_nonneg hC (sq_nonneg _)
  calc
    _ = (m * ‖u‖ ^ 2) / (C+1) := by ring
    _ ≤ _ := (div_le_iff₀ (by linarith : 0 < C+1)).mpr (by nlinarith)

/-- The weak operator of the normalized weighted Poisson problem is a bounded
isomorphism from the fixed H1 space onto its continuous dual. -/
def weightedPoissonFormEquiv (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (hmass : (∫ x, ρ x ∂riemannianVolumeMeasure I M g) = 1)
    {m C : ℝ} (hm : 0 < m) (hρ : ∀ x, m ≤ ρ x) (hC : 0 ≤ C)
    (hP : ∀ u : H1Compl g, weightedMean g ρ u = 0 →
      weightedL2Form g ρ u u ≤ C * weightedDirichletForm g ρ u u) :
    H1Compl g ≃L[ℝ] StrongDual ℝ (H1Compl g) :=
  (weightedPoissonForm_coercive g ρ hmass hm hρ hC hP).continuousLinearEquivOfBilin.trans
    (InnerProductSpace.toDual ℝ (H1Compl g)).toContinuousLinearEquiv

/-- The constructed isomorphism is exactly the original normalized weak form. -/
theorem weightedPoissonFormEquiv_apply (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (hmass : (∫ x, ρ x ∂riemannianVolumeMeasure I M g) = 1)
    {m C : ℝ} (hm : 0 < m) (hρ : ∀ x, m ≤ ρ x) (hC : 0 ≤ C)
    (hP : ∀ u : H1Compl g, weightedMean g ρ u = 0 →
      weightedL2Form g ρ u u ≤ C * weightedDirichletForm g ρ u u)
    (u v : H1Compl g) :
    weightedPoissonFormEquiv g ρ hmass hm hρ hC hP u v = weightedPoissonForm g ρ u v := by
  exact (weightedPoissonForm_coercive g ρ hmass hm hρ hC hP).continuousLinearEquivOfBilin_apply u v

end RicciFlow.Analysis
