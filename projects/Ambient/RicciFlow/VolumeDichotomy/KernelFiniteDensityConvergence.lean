/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.KernelDirichletConvergence

/-! # From compactified density convergence to ordinary uniform convergence

Actual kernel densities are finite and nonnegative. The topological embedding
NNReal → ENNReal induces an embedding of continuous function spaces with their
compact-open topologies. Thus the proved ENNReal convergence also yields the
ordinary compact-open convergence of the real densities. On compact sets this
is ordinary uniform convergence, not merely weak measure convergence.
-/
noncomputable section
open Filter Topology
open scoped Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {X : Type*} [TopologicalSpace X]

/-- The compact-open topology detects convergence of finite densities through
the canonical ENNReal embedding. No uniform finite bound is required as an
extra premise. -/
theorem finite_kernel_density_tendsto_iff_ennreal
    (r : ℕ → C(X, ℝ≥0)) (rmin : C(X, ℝ≥0)) :
    Tendsto r atTop (𝓝 rmin) ↔
      Tendsto (fun j => (⟨((↑) : ℝ≥0 → ℝ≥0∞), ENNReal.continuous_coe⟩ :
        C(ℝ≥0, ℝ≥0∞)).comp (r j)) atTop
        (𝓝 ((⟨((↑) : ℝ≥0 → ℝ≥0∞), ENNReal.continuous_coe⟩ :
          C(ℝ≥0, ℝ≥0∞)).comp rmin)) := by
  exact (ContinuousMap.isEmbedding_postcomp
    (⟨((↑) : ℝ≥0 → ℝ≥0∞), ENNReal.continuous_coe⟩ : C(ℝ≥0, ℝ≥0∞))
    ENNReal.isEmbedding_coe).tendsto_nhds_iff

/-- In particular the actual finite densities converge in the real
compact-open topology, which is uniform convergence on every compact set. -/
theorem real_kernel_density_tendsto_of_ennreal
    (r : ℕ → C(X, ℝ≥0)) (rmin : C(X, ℝ≥0))
    (h : Tendsto (fun j => (⟨((↑) : ℝ≥0 → ℝ≥0∞), ENNReal.continuous_coe⟩ :
        C(ℝ≥0, ℝ≥0∞)).comp (r j)) atTop
        (𝓝 ((⟨((↑) : ℝ≥0 → ℝ≥0∞), ENNReal.continuous_coe⟩ :
          C(ℝ≥0, ℝ≥0∞)).comp rmin))) :
    Tendsto (fun j => (⟨((↑) : ℝ≥0 → ℝ), NNReal.continuous_coe⟩ :
      C(ℝ≥0, ℝ)).comp (r j)) atTop
      (𝓝 ((⟨((↑) : ℝ≥0 → ℝ), NNReal.continuous_coe⟩ :
        C(ℝ≥0, ℝ)).comp rmin)) := by
  exact (ContinuousMap.continuous_postcomp
    (⟨((↑) : ℝ≥0 → ℝ), NNReal.continuous_coe⟩ : C(ℝ≥0, ℝ))).tendsto rmin |>.comp
      ((finite_kernel_density_tendsto_iff_ennreal r rmin).mpr h)

end RicciFlow.VolumeDichotomy
