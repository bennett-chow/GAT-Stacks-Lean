/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.WeightedSobolev

/-!
# The normalized weighted Poisson weak problem

Existence takes place in the canonical Sobolev completion. Both normalization
and the equation against every Sobolev test are part of the conclusion.
The Poincaré hypothesis is discharged for heat-kernel densities in the application.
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

/-- Constants contribute no weighted Dirichlet energy, for arbitrary Sobolev data. -/
theorem weightedDirichletForm_one_right (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (u : H1Compl g) :
    weightedDirichletForm g ρ u (oneH1 g) = 0 := by
  refine UniformSpace.Completion.induction_on
    (p := fun u : H1Compl g => weightedDirichletForm g ρ u (oneH1 g) = 0) u ?_ ?_
  · exact isClosed_eq
      ((weightedDirichletForm g ρ).continuous.clm_apply continuous_const) continuous_const
  · intro w
    change weightedDirichletForm g ρ (smoothToH1Compl g w)
      (smoothToH1Compl g ⟨fun _ => 1, contMDiff_const⟩) = 0
    rw [weightedDirichletForm_smooth]
    simp only [gradFun_const, map_zero, mul_zero, integral_zero]

/-- Pairing a Sobolev function with one gives its actual weighted mean. -/
theorem weightedL2Form_one_right (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (u : H1Compl g) :
    weightedL2Form g ρ u (oneH1 g) = weightedMean g ρ u := by
  refine UniformSpace.Completion.induction_on
    (p := fun u : H1Compl g => weightedL2Form g ρ u (oneH1 g) = weightedMean g ρ u)
    u ?_ ?_
  · exact isClosed_eq
      ((weightedL2Form g ρ).continuous.clm_apply continuous_const) (weightedMean g ρ).continuous
  · intro w
    change weightedL2Form g ρ (smoothToH1Compl g w)
      (smoothToH1Compl g ⟨fun _ => 1, contMDiff_const⟩) =
        weightedMean g ρ (smoothToH1Compl g w)
    rw [weightedL2Form_smooth, weightedMean_smooth]
    simp only [mul_one]

/-- Subtracting a test function's mean does not change its Dirichlet pairing. -/
theorem weightedDirichletForm_center_right (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (u v : H1Compl g) :
    weightedDirichletForm g ρ u (weightedCenter g ρ v) = weightedDirichletForm g ρ u v := by
  change weightedDirichletForm g ρ u (v - weightedMean g ρ v • oneH1 g) = _
  rw [map_sub, map_smul, weightedDirichletForm_one_right, smul_zero, sub_zero]

/-- Mean-zero data pair identically with a test function and its centered version. -/
theorem weightedL2Form_center_right (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (u v : H1Compl g) (hu : weightedMean g ρ u = 0) :
    weightedL2Form g ρ u (weightedCenter g ρ v) = weightedL2Form g ρ u v := by
  change weightedL2Form g ρ u (v - weightedMean g ρ v • oneH1 g) = _
  rw [map_sub, map_smul, weightedL2Form_one_right, hu, smul_zero, sub_zero]

/-- Existence and uniqueness of the mean-zero weak solution with all Sobolev tests.
The right-hand side is the weighted integral pairing with the specified data `h`. -/
theorem existsUnique_weightedPoissonWeak_of_poincare (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (hmass : (∫ x, ρ x ∂riemannianVolumeMeasure I M g) = 1)
    {m C : ℝ} (hm : 0 < m) (hρ : ∀ x, m ≤ ρ x) (hC : 0 ≤ C)
    (hP : ∀ u : H1Compl g, weightedMean g ρ u = 0 →
      weightedL2Form g ρ u u ≤ C * weightedDirichletForm g ρ u u)
    (h : H1Compl g) (hh : weightedMean g ρ h = 0) :
    ∃! u : H1Compl g, weightedMean g ρ u = 0 ∧
      ∀ v : H1Compl g, weightedDirichletForm g ρ u v = weightedL2Form g ρ h v := by
  let ℓ : StrongDual ℝ (weightedMeanZero g ρ) :=
    (weightedL2Form g ρ h).comp (weightedMeanZero g ρ).subtypeL
  obtain ⟨u, hu, huniq⟩ := existsUnique_weightedWeakSolution g ρ hm hρ hC hP ℓ
  have hfull : ∀ v : H1Compl g,
      weightedDirichletForm g ρ u v = weightedL2Form g ρ h v := by
    intro v
    let v₀ : weightedMeanZero g ρ :=
      ⟨weightedCenter g ρ v, weightedMean_center g ρ hmass v⟩
    have he := hu v₀
    change weightedDirichletForm g ρ u (weightedCenter g ρ v) =
      weightedL2Form g ρ h (weightedCenter g ρ v) at he
    simpa only [weightedDirichletForm_center_right, weightedL2Form_center_right g ρ h v hh]
      using he
  refine ⟨u, ⟨u.property, hfull⟩, ?_⟩
  intro w hw
  have he : (⟨w, hw.1⟩ : weightedMeanZero g ρ) = u :=
    huniq ⟨w, hw.1⟩ (fun v => hw.2 v)
  exact congrArg Subtype.val he

end RicciFlow.Analysis
