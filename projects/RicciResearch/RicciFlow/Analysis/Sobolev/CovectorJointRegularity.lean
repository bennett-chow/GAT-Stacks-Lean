/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.SpectralJointRegularity
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ScalarEvaluation
import DifferentialGeometry.Bundle.ContinuousLinearMapSection.ParametricSmoothness
import DifferentialGeometry.Tensor.Exterior.Cotangent

/-! Joint smoothness of actual covector fields from parameter regularity
in every covariant Sobolev norm. Smooth test vector fields recover the local
fiber coordinates without choosing a global frame. -/

noncomputable section
open Set Bundle DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- Evaluating smooth covectors on a fixed smooth vector field gives a
jointly smooth scalar family when all their Sobolev realizations are smooth
in the parameter. The parameter set may have a boundary. -/
theorem contMDiffOn_covector_evaluation_of_ccTensorToHs
    (g : SmoothRiemannianMetric I M) (S : Set ℝ)
    (F : ℝ → SmoothCcTensor g 0 1)
    (hF : ∀ k : ℕ, ContDiffOn ℝ ∞ (fun t => ccTensorToHs g 1 (k : ℝ) (F t)) S)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => Tensor0SSpace.eval
        ((F z.1).toSection z.2 (unitZeroSec (I := I) z.2)) (fun _ => X z.2))
      (S ×ˢ univ) := by
  let A : ℝ → SmoothCcTensor g 0 0 := fun t =>
    operatorFieldApply g 1 0 (covectorEvaluationCcTensor g X) (F t)
  let u : ℝ → C^∞⟮I, M; ℝ⟯ := fun t =>
    ⟨TensorRSField.scalar0 (A t).toSection, TensorRSField.scalar0_smooth (A t).toSection⟩
  have hu (k : ℕ) : ContDiffOn ℝ ∞ (fun t => smoothScalarToHs g (k : ℝ) (u t)) S := by
    apply ((appHs g 1 0 k (covectorEvaluationCcTensor g X)).contDiff.comp_contDiffOn
      (hF k)).congr
    intro t _
    dsimp only [Function.comp_apply]
    rw [smoothScalarToHs_apply, appHs_apply_ccTensorToHs]
    congr 1
    exact SmoothCcTensor.ext_scalar0 (scalar0_scalarCc g (u t))
  apply (contMDiffOn_uncurry_of_smoothScalarToHs g S u hu).congr
  intro z _
  exact (scalar0_covectorEvaluationCcTensor_apply g X (F z.1) z.2).symm

/-- The actual continuous-linear covector family is jointly smooth if its
canonical realizations are smooth in every integer Sobolev norm. This gives
all mixed derivatives and works relative to an arbitrary time set. -/
theorem contMDiffOn_covector_of_ccTensorToHs
    (g : SmoothRiemannianMetric I M) (S : Set ℝ)
    (F : ℝ → SmoothCcTensor g 0 1)
    (hF : ∀ k : ℕ, ContDiffOn ℝ ∞ (fun t => ccTensorToHs g 1 (k : ℝ) (F t)) S) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] ℝ) z.1
        (cotangentToCLM ((F z.2).toSection z.1 (unitZeroSec (I := I) z.1))))
      (univ ×ˢ S) := by
  apply contMDiffOn_clm_section_of_apply
    (F₁ := E) (V₁ := TangentSpace I) (F₂ := ℝ) (V₂ := fun _ : M => ℝ)
  intro X
  have hswap : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) ∞
      (fun z : M × ℝ => (z.2, z.1)) (univ ×ˢ S) :=
    contMDiffOn_snd.prodMk contMDiffOn_fst
  have hX := (contMDiffOn_covector_evaluation_of_ccTensorToHs g S F hF X).comp
    hswap (fun _ hz => ⟨hz.2, hz.1⟩)
  intro z hz
  rw [Bundle.contMDiffWithinAt_totalSpace]
  exact ⟨contMDiffWithinAt_fst, hX z hz⟩

end RicciFlow.Analysis
