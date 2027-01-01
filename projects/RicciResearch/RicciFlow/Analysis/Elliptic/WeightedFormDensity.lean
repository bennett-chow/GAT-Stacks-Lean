/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.WeightedFormBounds

/-! # Linear dependence of Sobolev forms on the density -/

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
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

private theorem form_ext (g : SmoothRiemannianMetric I M)
    (B C : H1Compl g →L[ℝ] H1Compl g →L[ℝ] ℝ)
    (he : ∀ u v : SmoothScalar g, B (smoothToH1Compl g u) (smoothToH1Compl g v) =
      C (smoothToH1Compl g u) (smoothToH1Compl g v)) : B = C := by
  ext u v
  refine UniformSpace.Completion.induction_on₂
    (p := fun u v : H1Compl g => B u v = C u v) u v ?_ he
  exact isClosed_eq (B.continuous.comp continuous_fst |>.clm_apply continuous_snd)
    (C.continuous.comp continuous_fst |>.clm_apply continuous_snd)

/-- Sending a smooth density to its bounded Dirichlet form is linear on the
same fixed H1 completion. Positivity is unnecessary for this construction. -/
def weightedDirichletFormDensity (g : SmoothRiemannianMetric I M) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] (H1Compl g →L[ℝ] H1Compl g →L[ℝ] ℝ) where
  toFun := weightedDirichletForm g
  map_add' := by
    intro ρ σ
    apply form_ext g
    intro u v
    change weightedDirichletForm g (ρ+σ) _ _ =
      weightedDirichletForm g ρ _ _ + weightedDirichletForm g σ _ _
    rw [weightedDirichletForm_smooth, weightedDirichletForm_smooth, weightedDirichletForm_smooth]
    simp only [ContMDiffMap.coe_add, Pi.add_apply, add_mul]
    apply integral_add
    · exact (ρ.contMDiff.continuous.mul (u.continuous_inner_grad v)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact (σ.contMDiff.continuous.mul (u.continuous_inner_grad v)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  map_smul' := by
    intro c ρ
    apply form_ext g
    intro u v
    change weightedDirichletForm g (c • ρ) _ _ = c * weightedDirichletForm g ρ _ _
    rw [weightedDirichletForm_smooth, weightedDirichletForm_smooth]
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact integral_const_mul _ _

/-- Evaluation gives the original weighted Dirichlet form. -/
theorem weightedDirichletFormDensity_apply (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) : weightedDirichletFormDensity g ρ = weightedDirichletForm g ρ := rfl

/-- Density dependence of the scalar H1 pairing is linear as well. -/
def weightedL2FormDensity (g : SmoothRiemannianMetric I M) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] (H1Compl g →L[ℝ] H1Compl g →L[ℝ] ℝ) where
  toFun := weightedL2Form g
  map_add' := by
    intro ρ σ
    apply form_ext g
    intro u v
    change weightedL2Form g (ρ+σ) _ _ = weightedL2Form g ρ _ _ + weightedL2Form g σ _ _
    rw [weightedL2Form_smooth, weightedL2Form_smooth, weightedL2Form_smooth]
    simp only [ContMDiffMap.coe_add, Pi.add_apply, add_mul]
    apply integral_add
    · exact (ρ.contMDiff.continuous.mul (u.continuous_mul v)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact (σ.contMDiff.continuous.mul (u.continuous_mul v)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  map_smul' := by
    intro c ρ
    apply form_ext g
    intro u v
    change weightedL2Form g (c • ρ) _ _ = c * weightedL2Form g ρ _ _
    rw [weightedL2Form_smooth, weightedL2Form_smooth]
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact integral_const_mul _ _

/-- Evaluation gives the original weighted scalar pairing. -/
theorem weightedL2FormDensity_apply (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) : weightedL2FormDensity g ρ = weightedL2Form g ρ := rfl

/-- A uniform perturbation of a smooth density controls the operator-norm
perturbation of the Dirichlet form on the fixed H1 space. -/
theorem norm_weightedDirichletForm_sub_le (g : SmoothRiemannianMetric I M)
    (ρ σ : C^∞⟮I, M; ℝ⟯) :
    ‖weightedDirichletForm g ρ - weightedDirichletForm g σ‖ ≤
      ‖((ρ-σ : C^∞⟮I, M; ℝ⟯) : C(M, ℝ))‖ := by
  rw [← weightedDirichletFormDensity_apply, ← weightedDirichletFormDensity_apply, ← map_sub]
  exact norm_weightedDirichletForm_le g (ρ-σ)

/-- The scalar pairing obeys the same uniform-density perturbation estimate. -/
theorem norm_weightedL2Form_sub_le (g : SmoothRiemannianMetric I M)
    (ρ σ : C^∞⟮I, M; ℝ⟯) :
    ‖weightedL2Form g ρ - weightedL2Form g σ‖ ≤
      ‖((ρ-σ : C^∞⟮I, M; ℝ⟯) : C(M, ℝ))‖ := by
  rw [← weightedL2FormDensity_apply, ← weightedL2FormDensity_apply, ← map_sub]
  exact norm_weightedL2Form_le g (ρ-σ)

end RicciFlow.Analysis
