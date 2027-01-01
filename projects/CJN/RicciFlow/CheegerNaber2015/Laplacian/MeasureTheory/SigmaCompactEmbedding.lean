/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Compactness.SigmaCompact

/-! Measurable embeddings from sigma-compact spaces. -/
open Set Function MeasureTheory

/-- A sigma-compact set in a Hausdorff space with its Borel measurable sets is measurable. -/
theorem IsSigmaCompact.measurableSet {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {s : Set X} (hs : IsSigmaCompact s) :
    MeasurableSet s := by
  obtain ⟨K, hK, rfl⟩ := hs
  exact MeasurableSet.iUnion (fun n => (hK n).measurableSet)

/-- A continuous injection from a sigma-compact Borel space into a Hausdorff
Borel space is a measurable embedding. -/
theorem Continuous.measurableEmbedding_of_sigmaCompact
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y}
    (hf : Continuous f) (hinj : Injective f) : MeasurableEmbedding f := by
  let e : X ≃ range f := Equiv.ofInjective f hinj
  have he : Measurable e.symm := by
    apply measurable_of_isClosed
    intro s hs
    have hsc : IsSigmaCompact s :=
      isSigmaCompact_univ.of_isClosed_subset hs (subset_univ s)
    have himg : MeasurableSet (f '' s) :=
      (hsc.image_of_continuousOn hf.continuousOn).measurableSet
    have heq : e.symm ⁻¹' s = Subtype.val ⁻¹' (f '' s) := by
      ext y
      constructor
      · intro hy
        exact ⟨e.symm y, hy, congrArg Subtype.val (e.apply_symm_apply y)⟩
      · rintro ⟨x, hx, hxy⟩
        have h : e x = y := Subtype.ext hxy
        change e.symm y ∈ s
        rw [← h, e.symm_apply_apply]
        exact hx
    rw [heq]
    exact himg.preimage measurable_subtype_coe
  exact MeasurableEmbedding.of_measurable_inverse_on_range hf.measurable
    (isSigmaCompact_range hf).measurableSet he e.symm_apply_apply
