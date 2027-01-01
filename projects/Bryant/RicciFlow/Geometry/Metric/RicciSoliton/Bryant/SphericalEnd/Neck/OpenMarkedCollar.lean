/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Chart.BoundedAxis
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Constructions.SumProd

/-!
# Extending a finite marked cylinder slab to a whole-line collar

A bounded strictly increasing smooth axial reparametrization is an open
embedding. A partial coordinate map whose source contains its full range
therefore gives an open collar on the entire product while agreeing with
the given coordinate map on a prescribed closed slab.
-/

open Set Function Topology
open scoped Topology Manifold ContDiff
noncomputable section
namespace BryantBlueprint.SphericalEnd

/-- Every partial chart defined on the larger slab supplies an open embedding
of the whole product agreeing with the marked chart on the smaller slab. -/
theorem exists_open_collar_agree_on_slab {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ B : ℝ, A < B ∧ ∀ F : OpenPartialHomeomorph (S × ℝ) X,
      univ ×ˢ Icc (-B) B ⊆ F.source → ∃ e : S × ℝ → X, IsOpenEmbedding e ∧
        EqOn e F (univ ×ˢ Icc (-A) A) := by
  obtain ⟨B, β, hB, hβ, hm, hfix, hbound⟩ := exists_strictMono_bounded_axial_reparametrization A hA
  have hopen : IsOpenEmbedding β := hβ.isLocalHomeomorph.isOpenEmbedding_of_injective hm.injective
  let axis : S × ℝ → S × ℝ := Prod.map id β
  have haxis : IsOpenEmbedding axis := IsOpenEmbedding.id.prodMap hopen
  refine ⟨B, hB, fun F hF => ⟨F ∘ axis, ?_, ?_⟩⟩
  · have hdom (p : S × ℝ) : axis p ∈ F.source := hF ⟨mem_univ _, abs_le.mp (hbound p.2).le⟩
    apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    refine ⟨?_, fun x y h => haxis.injective (F.injOn (hdom x) (hdom y) h), ?_⟩
    · apply continuous_iff_continuousAt.mpr
      intro z
      exact (F.continuousOn.continuousAt (F.open_source.mem_nhds (hdom z))).comp
        haxis.continuous.continuousAt
    · intro U hU
      rw [Set.image_comp]
      exact F.isOpen_image_of_subset_source (haxis.isOpenMap U hU) (by
        rintro _ ⟨p, _, rfl⟩
        exact hdom p)
  · intro p hp
    change F (p.1, β p.2) = F p
    rw [hfix hp.2]
    rfl

end BryantBlueprint.SphericalEnd
