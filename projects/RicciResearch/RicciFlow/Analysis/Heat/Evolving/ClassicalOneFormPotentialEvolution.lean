/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.SmoothSobolevCovariantHeatEvolution
import RicciFlow.Analysis.Heat.Evolving.OneFormPotentialSolution

/-! Classical one-form connection heat evolution with arbitrary smooth
potential and arbitrary smooth metric path. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Sobolev RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- Every smooth one-form admits a jointly smooth classical solution of
Delta_g^nabla + V over the whole prescribed compact positive-dimensional
interval. Neither a flow equation, an evolution, nor a kernel is assumed. -/
theorem exists_oneForm_potential_heat_solution_from_zero
    (g : ℝ → SmoothRiemannianMetric I M)
    (V : ℝ → TensorRSField (I := I) (M := M) ∞ 1 1) {b : ℝ} (hb : 0 < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hV : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel 1 1 ℝ E)) ∞
      (fun z : M × ℝ => (⟨z.1, V z.2 z.1⟩ : TotalSpace (TensorRSModel 1 1 ℝ E)
        (fun x => TensorRSSpace 1 1 I x))) (univ ×ˢ Icc 0 b))
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ∃ alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1,
      alpha 0 = η ∧ IsOneFormPotentialHeatSolution g V 0 b alpha := by
  let q := g 0
  obtain ⟨F, hF0, hs, hd⟩ := exists_smooth_sobolev_covariant_heat_evolution
    g 1 V hb hg hV q (compactCovariantTensor q η)
  refine ⟨fun r => compactTensorToCovariant q (F r), ?_,
    isOneFormPotentialHeatSolution_of_sobolev g V q F hs hd⟩
  change compactTensorToCovariant q (F 0) = η
  rw [hF0, compactTensorToCovariant_compactCovariantTensor]

end RicciFlow.Analysis.Heat.Evolving
