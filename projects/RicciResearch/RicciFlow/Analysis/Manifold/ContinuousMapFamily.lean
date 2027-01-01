/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ContinuousMapSmoothFamily
import RicciFlow.Geometry.Manifold.ParameterDerivatives

/-! # Smooth compact manifold families in the supremum norm -/

noncomputable section
open Set
open scoped ContDiff Manifold

namespace ContinuousMap

variable {V E H M F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A jointly smooth family with compact manifold sample space is smooth as
a map to the actual continuous-function space with its supremum norm. -/
theorem contDiffOn_of_joint_contMDiff {U : Set V} (hU : IsOpen U) (f : V → C(M, F))
    (hf : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, F) ∞
      (fun p : V × M => f p.1 p.2) (U ×ˢ univ)) : ContDiffOn ℝ ∞ f U := by
  apply contDiffOn_infty_of_continuous_jets_apply hU f
  · intro y
    exact (hf.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ hx => ⟨hx, mem_univ _⟩)).contDiffOn
  · intro m
    exact (hf.iteratedFDeriv_fst hU m).continuousOn

end ContinuousMap
