/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceWhitneyCoordinates
import DifferentialGeometry.Topology.Manifold.OpenSubtypeDifferential

/-! # Finite-dimensional comparison coordinates near a compact set of a regular slice

The smooth inverse comparison maps in Bamler II, arXiv:2008.09298v2
(proof of `Thm_smooth_convergence`), take values in a common limit
manifold. Every compact part of that manifold admits a single Euclidean
embedding on a neighborhood, even when the whole slice is noncompact.
-/
noncomputable section
open Set Filter Function Manifold TopologicalSpace Module
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- A neighborhood of every compact set embeds smoothly and immersively
in one finite-dimensional real vector space. The same coordinates can
therefore be used for all inverse charts meeting this compact set. -/
theorem closedRegularSlice_exists_compact_embedding (K : Set M) (hK : IsCompact K) :
    ∃ (U : Opens M) (n : ℕ) (e : U → EuclideanSpace ℝ (Fin n)), K ⊆ U ∧
      ContMDiff (𝓡 d) (𝓡 n) ∞ e ∧ _root_.Topology.IsEmbedding e ∧
        ∀ x, Injective (mfderiv (𝓡 d) (𝓡 n) e x) := by
  obtain ⟨U, n, e, inc, smooth, embedding, immersion⟩ :=
    closedRegularSlice_exists_ambient_embedding_coordinates (d := d) K hK
  refine ⟨U, n, e ∘ Subtype.val, inc, smooth.comp contMDiff_subtype_val, embedding, ?_⟩
  intro x
  rw [DifferentialGeometry.Topology.Manifold.mfderiv_restrict_open (𝓡 d) (𝓡 n) U e smooth x]
  exact immersion x

end RicciFlow.VolumeDichotomy
