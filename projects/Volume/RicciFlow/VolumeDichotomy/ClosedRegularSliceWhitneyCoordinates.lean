/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
module

public import Mathlib.Geometry.Manifold.WhitneyEmbedding
import all Mathlib.Geometry.Manifold.WhitneyEmbedding
public import Mathlib.Geometry.Manifold.Instances.Real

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
public theorem closedRegularSlice_exists_ambient_embedding_coordinates
    (K : Set M) (hK : IsCompact K) :
    ∃ (U : Opens M) (n : ℕ) (e : M → EuclideanSpace ℝ (Fin n)), K ⊆ U ∧
      ContMDiff (𝓡 d) (𝓡 n) ∞ e ∧ _root_.Topology.IsEmbedding (fun x : U => e x.val) ∧
        ∀ x : U, Injective (mfderiv (𝓡 d) (𝓡 n) e x.val) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨L, hL, hKU, _⟩ := exists_compact_between hK isOpen_univ (subset_univ _)
  let U : Opens M := ⟨interior L, isOpen_interior⟩
  obtain ⟨ι, f, _⟩ := SmoothBumpCovering.exists_isSubordinate (𝓡 d) hL.isClosed
    (U := fun _ => (univ : Set M)) (fun _ _ => univ_mem)
  have finite := f.locallyFinite.finite_nonempty_inter_compact hL
  let : Finite ι := Finite.of_finite_univ (finite.subset (fun i _ =>
    ⟨f.c i, (f i).c_mem_support, f.c_mem' i⟩))
  let : Fintype ι := Fintype.ofFinite ι
  let V := ι → E × ℝ
  let n := finrank ℝ V
  let A : V ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let e : M → EuclideanSpace ℝ (Fin n) := A ∘ f.embeddingPiTangent
  have smooth : ContMDiff (𝓡 d) (𝓡 n) ∞ e :=
    A.toDiffeomorph.contMDiff.comp f.embeddingPiTangent.contMDiff
  have inj : InjOn e L := fun _ hx _ hy he =>
    f.embeddingPiTangent_injOn hx hy (A.injective he)
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have emb : _root_.Topology.IsEmbedding (fun x : L => e x.val) :=
    ((smooth.continuous.comp continuous_subtype_val).isClosedEmbedding
      (fun x y he => Subtype.ext (inj x.property y.property he))).isEmbedding
  refine ⟨U, n, e, hKU, smooth,
    emb.comp (_root_.Topology.IsEmbedding.inclusion (interior_subset (s := L))), ?_⟩
  intro x
  dsimp only [e]
  rw [mfderiv_comp _ A.differentiableAt.mdifferentiableAt
    (f.embeddingPiTangent.contMDiff.mdifferentiableAt (by simp)), A.mfderiv_eq]
  exact A.injective.comp (f.embeddingPiTangent_injective_mfderiv _ (interior_subset x.property))

end RicciFlow.VolumeDichotomy
