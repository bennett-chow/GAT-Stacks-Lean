/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.OpenCoverAtlas
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # The actual identity between an original atlas and a realization atlas -/

noncomputable section
open Set Manifold
open scoped ContDiff Manifold
namespace DifferentialGeometry.Topology.Manifold
variable {P Q H M ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [TopologicalSpace H] {I : ModelWithCorners ℝ P H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- A covering family of actual partial diffeomorphisms induces an atlas
whose identity with the original atlas is a genuine diffeomorphism of the
same regularity. Both underlying maps are exactly the identity. -/
theorem exists_identity_diffeomorph_of_partialDiffeomorph_cover {n : ℕ∞ω}
    (f : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q n)
    (hcover : ∀ x : M, ∃ i, x ∈ (f i).source) :
    let _ := chartedSpaceOfOpenCover (fun i => (f i).toOpenPartialHomeomorph) hcover
    ∃ e : Diffeomorph I 𝓘(ℝ, Q) M M n,
      (e : M → M) = id ∧ (e.symm : M → M) = id := by
  let _ := chartedSpaceOfOpenCover (fun i => (f i).toOpenPartialHomeomorph) hcover
  have hf (x : M) : ContMDiffAt I 𝓘(ℝ, Q) n (id : M → M) x := by
    rw [contMDiffAt_iff_target]
    refine ⟨continuousAt_id, ?_⟩
    change ContMDiffAt I 𝓘(ℝ, Q) n (f (hcover x).choose) x
    exact (f (hcover x).choose).contMDiffOn.contMDiffAt
      ((f (hcover x).choose).open_source.mem_nhds (hcover x).choose_spec)
  have hi (x : M) : ContMDiffAt 𝓘(ℝ, Q) I n (id : M → M) x := by
    rw [contMDiffAt_iff_source]
    change ContMDiffWithinAt 𝓘(ℝ, Q) I n (f (hcover x).choose).symm
      (range (𝓘(ℝ, Q))) (f (hcover x).choose x)
    exact ((f (hcover x).choose).symm.contMDiffOn.contMDiffAt
      ((f (hcover x).choose).open_target.mem_nhds
        ((f (hcover x).choose).toPartialEquiv.map_source
          (hcover x).choose_spec))).contMDiffWithinAt
  exact ⟨{ toEquiv := Equiv.refl M, contMDiff_toFun := hf, contMDiff_invFun := hi }, rfl, rfl⟩

end DifferentialGeometry.Topology.Manifold
