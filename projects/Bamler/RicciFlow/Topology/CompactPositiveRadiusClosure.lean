/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Compactness.Compact
/-! # Compact closure inside a positive-radius locus

A continuous extended radius bounded away from zero on a relatively compact
set keeps its closure inside any locus containing all positive-radius points.
The same set is then relatively compact in that locus's subtype topology.
-/
set_option autoImplicit false
noncomputable section
open Set Topology
open scoped ENNReal

/-- A positive uniform radius bound keeps compact closure inside its positive locus. -/
theorem IsCompact.closure_subtype_of_continuous_positive_lowerBound
    {X : Type*} [TopologicalSpace X] {S U : Set X} {R : X → ℝ≥0∞} {r : ℝ≥0∞}
    (hcompact : IsCompact (closure S)) (hR : Continuous R) (hr : 0 < r)
    (hsupport : ∀ x ∈ S, r ≤ R x) (hpositive : ∀ x, 0 < R x → x ∈ U) :
    (∀ x ∈ closure S, r ≤ R x) ∧ closure S ⊆ U ∧
      IsCompact (closure ((Subtype.val : U → X) ⁻¹' S)) := by
  have hcl : ∀ x ∈ closure S, r ≤ R x :=
    closure_minimal hsupport (isClosed_le continuous_const hR)
  have hU : closure S ⊆ U := fun x hx => hpositive x (hr.trans_le (hcl x hx))
  refine ⟨hcl, hU, ?_⟩
  have himage : (Subtype.val : U → X) '' (Subtype.val ⁻¹' S) = S :=
    image_preimage_eq_of_subset (fun x hx => ⟨⟨x, hU (subset_closure hx)⟩, rfl⟩)
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, himage]
  exact IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hcompact
    (fun x hx => ⟨⟨x, hU hx⟩, rfl⟩)
