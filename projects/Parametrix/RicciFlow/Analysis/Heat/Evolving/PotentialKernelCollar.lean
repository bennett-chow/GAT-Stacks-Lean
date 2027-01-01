/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelRestriction

/-!
# Actual metric and potential collar kernels

Both coefficients and the larger-slab kernel are constructed outputs.
Restriction and uniqueness give equality on the entire original domain.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian RicciFlow.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [NeZero (Module.finrank ℝ E)]

/-- One actual larger-slab classical kernel agrees with the original kernel
at every original positive gap. Both the coefficient extension and the larger
kernel are constructed outputs, not additional assumptions. -/
theorem IsClassicalPotentialKernelCore.exists_collar
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalPotentialKernelCore g Q a b K) (hab : a ≤ b)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : PotentialLocallySmoothOn (I := I) Q a b) :
    ∃ ε > 0, ∃ G : ℝ → SmoothRiemannianMetric I M, ∃ Qext : ℝ → M → ℝ,
      ∃ L : KernelFunction M,
      EqOn G g (Icc a b) ∧ EqOn Qext Q (Icc a b) ∧
      PotentialLocallySmoothOn (I := I) Qext (a - ε) (b + ε) ∧
      MetricFamilyLocallySmoothOn G (a - ε) (b + ε) ∧
      IsClassicalPotentialKernelCore G Qext (a - ε) (b + ε) L ∧
      EqOn (kernelUncurry L) (kernelUncurry K) (kernelDomain M a b) := by
  obtain ⟨Qext, hQext, heQ⟩ := exists_contMDiff_potential_extension hQ
  obtain ⟨δ, hδ, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a b hab g hg
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hsub : Icc (a - ε) (b + ε) ⊆ Ioo (a - δ) (b + δ) := by
    intro t ht
    dsimp only [ε] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hlocal : MetricFamilyLocallySmoothOn G (a - ε) (b + ε) := by
    intro p hp
    exact ⟨Ioo (a - δ) (b + δ) ×ˢ univ,
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hsub hp.1, hp.2⟩,
      fun q => (G q.1).inner q.2, hG, fun _ _ _ => rfl⟩
  obtain ⟨L, hL, _⟩ := exists_unique_classical_potential_kernel (a - ε) (b + ε)
    (by linarith) G hlocal Qext
      (potentialLocallySmoothOn_of_contMDiff hQext _ _)
  have hLa : IsClassicalPotentialKernelCore g Q a b L :=
    (hL.restrict hQext.continuous.continuousOn (by linarith)
      (by linarith)).congr_coefficients (fun t ht => (he t ht).symm)
        (fun t ht => (heQ ht).symm)
  exact ⟨ε, hε, G, Qext, L, he, heQ,
    potentialLocallySmoothOn_of_contMDiff hQext _ _, hlocal, hL, hK.unique hLa⟩

end RicciFlow.Analysis.Heat.Evolving
