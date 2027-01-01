/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.WeightedFormDensity
import RicciFlow.Analysis.Elliptic.WeightedPoisson
import RicciFlow.Analysis.Manifold.SmoothUniformDensity
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Bounded linear density maps for the fixed Sobolev forms

Uniform density of smooth functions and the supremum estimates extend the
actual forms to continuous weights. The defining agreement is exposed so that
smooth parameter families can use these bounded maps directly.
-/

noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian
open scoped Manifold ContDiff

namespace RicciFlow.Analysis

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- The Dirichlet form depends bounded-linearly on the continuous density. -/
def continuousWeightDirichletForm (g : SmoothRiemannianMetric I M) :
    C(M, ℝ) →L[ℝ] (H1Compl g →L[ℝ] H1Compl g →L[ℝ] ℝ) :=
  (weightedDirichletFormDensity g).extendOfNorm ContMDiffMap.toContinuousMapLinear

/-- On smooth densities this is exactly the previously constructed geometric form. -/
theorem continuousWeightDirichletForm_smooth (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) :
    continuousWeightDirichletForm g (ρ : C(M, ℝ)) = weightedDirichletForm g ρ := by
  apply LinearMap.extendOfNorm_eq ContMDiffMap.denseRange_toContinuousMapLinear
  refine ⟨1, fun σ => ?_⟩
  simpa only [one_mul, weightedDirichletFormDensity_apply,
    ContMDiffMap.toContinuousMapLinear, LinearMap.coe_mk, AddHom.coe_mk] using
      norm_weightedDirichletForm_le g σ

/-- The continuous-density Dirichlet map has operator norm at most one. -/
theorem norm_continuousWeightDirichletForm_le (g : SmoothRiemannianMetric I M) :
    ‖continuousWeightDirichletForm g‖ ≤ 1 := by
  apply LinearMap.opNorm_extendOfNorm_le ContMDiffMap.denseRange_toContinuousMapLinear zero_le_one
  intro ρ
  simpa only [one_mul, weightedDirichletFormDensity_apply,
    ContMDiffMap.toContinuousMapLinear, LinearMap.coe_mk, AddHom.coe_mk] using
      norm_weightedDirichletForm_le g ρ

/-- The scalar Sobolev pairing depends bounded-linearly on the continuous density. -/
def continuousWeightL2Form (g : SmoothRiemannianMetric I M) :
    C(M, ℝ) →L[ℝ] (H1Compl g →L[ℝ] H1Compl g →L[ℝ] ℝ) :=
  (weightedL2FormDensity g).extendOfNorm ContMDiffMap.toContinuousMapLinear

/-- The continuous-density scalar form agrees with the original form on smooth weights. -/
theorem continuousWeightL2Form_smooth (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) :
    continuousWeightL2Form g (ρ : C(M, ℝ)) = weightedL2Form g ρ := by
  apply LinearMap.extendOfNorm_eq ContMDiffMap.denseRange_toContinuousMapLinear
  refine ⟨1, fun σ => ?_⟩
  simpa only [one_mul, weightedL2FormDensity_apply,
    ContMDiffMap.toContinuousMapLinear, LinearMap.coe_mk, AddHom.coe_mk] using
      norm_weightedL2Form_le g σ

/-- The continuous-density scalar form map has operator norm at most one. -/
theorem norm_continuousWeightL2Form_le (g : SmoothRiemannianMetric I M) :
    ‖continuousWeightL2Form g‖ ≤ 1 := by
  apply LinearMap.opNorm_extendOfNorm_le ContMDiffMap.denseRange_toContinuousMapLinear zero_le_one
  intro ρ
  simpa only [one_mul, weightedL2FormDensity_apply,
    ContMDiffMap.toContinuousMapLinear, LinearMap.coe_mk, AddHom.coe_mk] using
      norm_weightedL2Form_le g ρ

/-- The weighted mean, as a bounded linear map of the continuous density. -/
def continuousWeightMean (g : SmoothRiemannianMetric I M) :
    C(M, ℝ) →L[ℝ] StrongDual ℝ (H1Compl g) :=
  (ContinuousLinearMap.apply ℝ (StrongDual ℝ (H1Compl g)) (oneH1 g)).comp
    ((ContinuousLinearMap.flipₗᵢ ℝ (H1Compl g) (H1Compl g) ℝ).toContinuousLinearEquiv
      |>.toContinuousLinearMap.comp (continuousWeightL2Form g))

/-- The extended mean is the actual weighted integral on every Sobolev function. -/
theorem continuousWeightMean_smooth (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) :
    continuousWeightMean g (ρ : C(M, ℝ)) = weightedMean g ρ := by
  ext u
  change continuousWeightL2Form g (ρ : C(M, ℝ)) u (oneH1 g) = weightedMean g ρ u
  rw [continuousWeightL2Form_smooth, weightedL2Form_one_right]

end RicciFlow.Analysis
