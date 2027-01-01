/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCompact

/-! # Positive-locus restriction of projection coordinates -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The coordinate equation is only imposed over the open
sheet. A ball in the positive locus is in the target of the
restricted chart, with the same inverse in the ambient space. -/
def nativeDiscRestrictionContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (O : TopologicalSpace.Opens X) (q : X → ℝ) (y : X → E) (x : O)
    (T : OpenPartialHomeomorph X E) (U : Set E) (s : E → ℂ) (b : E → E) (a : ℝ),
    (∀ p, p ∈ O ↔ 0 < q p) → (x : X) ∈ T.source → 0 < q x →
    U ⊆ T.target →
    (∀ z ∈ U, 0 < q (T.symm z) → s z • y (T.symm z) = b z) →
    (∀ z ∈ ball (T x) (a * q x), z ∈ U ∧ q x / 2 ≤ q (T.symm z)) →
    let S := T.subtypeRestr (s := O) ⟨x⟩
    x ∈ S.source ∧ ball (T x) (a * q x) ⊆ S.target ∧
      ∀ z ∈ U, 0 < q (T.symm z) → s z • y (S.symm z) = b z

/-- Restriction retains exactly the original point whenever the
ambient inverse has positive height, including on the full ball. -/
theorem native_disc_restriction : nativeDiscRestrictionContract := by
  intro X E _ _ _ O q y x T U s b a ho hx hp hu he hh S
  have hmem (z : E) (hz : z ∈ U) (hpos : 0 < q (T.symm z)) : z ∈ S.target := by
    let w : O := ⟨T.symm z, (ho _).mpr hpos⟩
    have hw : (w : X) ∈ T.source := T.map_target (hu hz)
    have h := T.map_subtype_source (s := O) ⟨x⟩ (x := w) hw
    change T (T.symm z) ∈ S.target at h
    rwa [T.right_inv (hu hz)] at h
  refine ⟨?_, ?_, ?_⟩
  · rw [show S.source = Subtype.val ⁻¹' T.source from T.subtypeRestr_source _]
    exact hx
  · exact fun z hz => hmem z (hh z hz).1 ((half_pos hp).trans_le (hh z hz).2)
  · intro z hz hpos
    have hi : (S.symm z : X) = T.symm z :=
      T.subtypeRestr_symm_apply (U := O) ⟨x⟩ (hmem z hz hpos)
    rw [hi]
    exact he z hz hpos

end DifferentialGeometry.PDE.RicciFlow
end
