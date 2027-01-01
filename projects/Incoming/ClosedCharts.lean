/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted audit of the projective topology in the Chow–Lu incoming proof.
-/
import DifferentialGeometry.Topology.ProjectiveSpace.Topology
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.LocalAtTarget

/-! # Gluing the normalized affine embeddings -/

open TopologicalSpace Topology Metric

namespace MMPCheck.Projective

/-- Check the embedding on each ambient chart. We need only that the
preimages of these charts are open. Global continuity is a conclusion. -/
theorem closed_embedding_of_charts {X Y E ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
    (f : X → Y) (U : ι → Opens Y) (cover : IsOpenCover U)
    (coord : ∀ i, U i → E) (chart : ∀ i, IsEmbedding (coord i))
    (ho : ∀ i, IsOpen (f ⁻¹' (U i : Set Y)))
    (he : ∀ i, IsClosedEmbedding (coord i ∘ (U i).1.restrictPreimage f)) :
    IsClosedEmbedding f := by
  have localEmb (i : ι) : IsClosedEmbedding ((U i).1.restrictPreimage f) :=
    IsClosedEmbedding.of_comp (chart i) (he i)
  let V : ι → Opens X := fun i => ⟨f ⁻¹' (U i : Set Y), ho i⟩
  have hV : IsOpenCover V := by
    apply IsOpenCover.of_sets (v := fun i => f ⁻¹' (U i : Set Y)) ho
    rw [← Set.preimage_iUnion, cover.iSup_set_eq_univ, Set.preimage_univ]
  have hf : Continuous f := by
    apply continuous_def.mpr
    intro s hs
    apply hV.isOpen_iff_coe_preimage.mpr
    intro i
    exact hs.preimage (continuous_subtype_val.comp (localEmb i).continuous)
  exact (cover.isClosedEmbedding_iff_restrictPreimage hf).mpr localEmb

/-- Compactness for the quotient topology used by the application.
The unit sphere already maps onto every complex line. -/
theorem compact_complex_lines (n : ℕ) :
    CompactSpace (Projectivization ℂ (Fin (n + 1) → ℂ)) := by
  let V := Fin (n + 1) → ℂ
  have nz (x : sphere (0 : V) 1) : x.val ≠ 0 := by
    intro hx
    have h := mem_sphere_zero_iff_norm.mp x.property
    simp [hx] at h
  let f : sphere (0 : V) 1 → Projectivization ℂ V :=
    fun x => Projectivization.mk ℂ x.val (nz x)
  have hf : Continuous f :=
    (DifferentialGeometry.ProjectiveSpace.continuous_mk' ℂ V).comp
      (continuous_subtype_val.subtype_mk nz)
  have hs : Function.Surjective f := by
    intro y
    let x : sphere (0 : V) 1 :=
      ⟨NormedSpace.normalize y.rep,
        mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize y.rep_nonzero)⟩
    refine ⟨x, Eq.trans ?_ y.mk_rep⟩
    change Projectivization.mk ℂ x.val (nz x) =
      Projectivization.mk ℂ y.rep y.rep_nonzero
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    exact ⟨(↑(‖y.rep‖⁻¹) : ℂ),
      (RCLike.real_smul_eq_coe_smul (K := ℂ) ‖y.rep‖⁻¹ y.rep).symm⟩
  exact hs.compactSpace hf

end MMPCheck.Projective
