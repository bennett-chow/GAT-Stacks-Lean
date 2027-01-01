/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.SpectralScalarRealization
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.ScalarContinuous

/-! Passing Sobolev parameter regularity to the actual continuous scalar
representative and to joint continuity on the manifold. -/

noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- Sobolev embedding returns the same smooth scalar function, viewed in the
supremum-norm continuous-function space. -/
theorem scalarHsToContinuous_smoothScalarToHs (g : SmoothRiemannianMetric I M)
    (u : C^∞⟮I, M; ℝ⟯) :
    scalarHsToContinuous g
      (smoothScalarToHs g ((Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ) u) = (u : C(M, ℝ)) := by
  ext x
  rw [smoothScalarToHs_apply, scalarHsToContinuous_apply_ccTensorToHs]
  exact congrFun (scalar0_scalarCc g u) x

/-- Parameter smoothness in a Sobolev norm above half the dimension implies
smoothness of the same family in the supremum norm. -/
theorem contDiffOn_toContinuousMap_of_smoothScalarToHs
    (g : SmoothRiemannianMetric I M)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Set V) (f : V → C^∞⟮I, M; ℝ⟯)
    (hf : ContDiffOn ℝ ∞
      (fun p => smoothScalarToHs g ((Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ) (f p)) U) :
    ContDiffOn ℝ ∞ (fun p => (f p : C(M, ℝ))) U := by
  apply ((scalarHsToContinuous g).contDiff.comp_contDiffOn hf).congr
  intro p _
  exact (scalarHsToContinuous_smoothScalarToHs g (f p)).symm

/-- A family continuous in the indicated Sobolev norm is jointly continuous
in its parameter and the manifold point. The parameter set may be arbitrary. -/
theorem continuousOn_uncurry_of_smoothScalarToHs
    (g : SmoothRiemannianMetric I M)
    {P : Type*} [TopologicalSpace P] (U : Set P) (f : P → C^∞⟮I, M; ℝ⟯)
    (hf : ContinuousOn
      (fun p => smoothScalarToHs g ((Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ) (f p)) U) :
    ContinuousOn (fun z : P × M => f z.1 z.2) (U ×ˢ univ) := by
  have hF : ContinuousOn (fun p => (f p : C(M, ℝ))) U := by
    apply ((scalarHsToContinuous g).continuous.comp_continuousOn hf).congr
    intro p _
    exact (scalarHsToContinuous_smoothScalarToHs g (f p)).symm
  exact continuous_eval.comp_continuousOn
    ((hF.comp continuousOn_fst (fun _ hz => hz.1)).prodMk continuousOn_snd)

end RicciFlow.Analysis
