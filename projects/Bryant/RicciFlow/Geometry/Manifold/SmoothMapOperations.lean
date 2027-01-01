/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothMapSeminorms
import RicciFlow.Analysis.Calculus.SmoothProductJetContinuity

/-!
# Scalar operations in the smooth function topology

Fixed smooth postcomposition and joint multiplication are continuous on the
existing bundled smooth scalar functions, with every spatial jet controlled.
-/

noncomputable section
open Set
open scoped Manifold ContDiff

namespace SmoothMapTopology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]

/-- Fixed globally smooth scalar postcomposition is continuous in the smooth topology. -/
theorem continuous_postcomp (F : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯) :
    Continuous (fun u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ => F.comp u) := by
  apply (continuous_iff_joint_chartJet _).mpr
  intro e n
  exact continuous_iteratedFDerivWithin_comp_left e.val.open_target isOpen_univ
    F.contMDiff.contDiff.contDiffOn (fun u => contDiffOn_chart e u)
    (fun _ _ _ => mem_univ _)
    (fun j => (continuous_iff_joint_chartJet id).mp continuous_id e j) n

/-- Joint multiplication of actual smooth scalar functions is continuous. -/
theorem continuous_mul :
    Continuous (fun q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ × C^∞⟮𝓘(ℝ, E), M; ℝ⟯ => q.1 * q.2) := by
  apply (continuous_iff_joint_chartJet _).mpr
  intro e n
  exact continuous_iteratedFDerivWithin_mul e.val.open_target
    (fun q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ × C^∞⟮𝓘(ℝ, E), M; ℝ⟯ =>
      contDiffOn_chart e q.1)
    (fun q => contDiffOn_chart e q.2)
    (fun j => (continuous_iff_joint_chartJet Prod.fst).mp continuous_fst e j)
    (fun j => (continuous_iff_joint_chartJet Prod.snd).mp continuous_snd e j) n

/-- The existing pointwise multiplication is continuous for the installed topology. -/
instance instContinuousMul : ContinuousMul C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨continuous_mul⟩

/-- Fixed smooth postcomposition preserves continuity for every topological parameter space. -/
theorem continuous_postcomp_of_continuous {P : Type*} [TopologicalSpace P]
    {u : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hu : Continuous u)
    (F : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯) : Continuous (fun p => F.comp (u p)) :=
  (continuous_postcomp F).comp hu

end SmoothMapTopology
