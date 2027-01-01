/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ManifoldDerivative

/-! # Upgrading an actual C1 diffeomorphism with a smooth forward map

The inverse function theorem upgrades the actual inverse. Smoothness of the
forward map alone would not suffice without the existing C1 diffeomorphism.
-/

noncomputable section
open Set Manifold
open scoped Manifold ContDiff
variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

/-- A C1 diffeomorphism with smooth forward map is the same actual map as a
smooth diffeomorphism. The inverse regularity is derived, not assumed. -/
theorem Diffeomorph.exists_smooth_of_contMDiff
    (f : M ≃ₘ^1⟮I, J⟯ N) (hf : ContMDiff I J ∞ f) :
    ∃ d : M ≃ₘ⟮I, J⟯ N, (d : M → N) = f := by
  have hlocal : IsLocalDiffeomorph I J ∞ f := fun x =>
    hf.contMDiffOn.isLocalDiffeomorphOn_of_isInvertible_mfderiv isOpen_univ
      (by simp) (fun y _ => f.isInvertible_mfderiv (by simp) (x := y)) ⟨x, mem_univ x⟩
  exact ⟨hlocal.diffeomorphOfBijective f.bijective, rfl⟩
