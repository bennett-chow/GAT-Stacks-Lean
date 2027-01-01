/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLiftSections
import OriginalDiscBarrierGermSources

/-! # Disc tests directly from compact ambient data -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The section data on a compact ambient space determine
a finite chart selection, one lift family and all its center
differentials before the choice of any flow representatives. -/
def nativeDiscOriginalSheetContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    (O : TopologicalSpace.Opens X) (q : X → ℝ) (y : X → E)
    (T : X → OpenPartialHomeomorph X E) (U : X → Set E)
    (w : X → E → ℝ) (s : X → E → ℂ) (B : X → E → E),
    (∀ p, p ∈ O ↔ 0 < q p) → (∀ p, q p ≤ 1) → nativeDiscAmbientData q y T U w s B →
    let Y := fun x : O => y x
    let Q := fun x : O => q x
    ∃ (M r : ℝ) (j : O → X) (I : O → E → O) (J : O → E ≃L[ℂ] E),
      0 < M ∧ r ∈ Ioc (0 : ℝ) 1 ∧ (range j).Finite ∧
      let S := fun x : O => (T (j x)).subtypeRestr (s := O) ⟨x⟩
      let V := fun x => U (j x) ∩ (S x).target
      (∀ x, x ∈ (S x).source ∧ S x x ∈ V x ∧ I x (Y x) = x ∧
        HasFDerivAt (Y ∘ (S x).symm) (J x : E →L[ℂ] E) (S x x) ∧
        HasFDerivAt (S x ∘ I x) ((J x).symm : E →L[ℂ] E) (Y x)) ∧
      ∀ (u : ℝ → O → ℝ) (f : O → ℝ → E → ℝ) (b F c A N d κ : ℝ),
        0 < c → 0 ≤ A → 0 ≤ N → 0 < κ →
        ContinuousOn (Function.uncurry u) (Ioc 0 b ×ˢ univ) →
        (∀ t ∈ Ioc 0 b, ∀ x, 1 - κ * Real.log (Q x) ≤ u t x) →
        nativeDiscAtlasFlow S V f u b F c A N d →
        nativeDiscSheetData Q u Y I (fun x l => f x l ∘ (S x ∘ I x)) 4 b
          (N * A * M ^ 2) (1 / c) (d + 2 / κ) κ r F

/-- Select the ambient cores and assemble the sheet on O.
Restrict every target to its genuine open chart image. -/
theorem native_disc_original_sheet : nativeDiscOriginalSheetContract := by
  intro X E _ _ _ _ _ _ _ O q y T U w s B ho hq h Y Q
  obtain ⟨hc, _, hsup, M, r, j, hm, hr, hj, hcov, I, hl, hi⟩ :=
    native_disc_ambient O q y T U w s B ho hq h
  let S := fun x : O => (T (j x)).subtypeRestr (s := O) ⟨x⟩
  let V := fun x => U (j x) ∩ (S x).target
  let R := fun x => r * Q x ^ 4
  have hsrc (x a : O) (ha : (a : X) ∈ (T (j x)).source) : a ∈ (S x).source := by
    rw [show (S x).source = Subtype.val ⁻¹' (T (j x)).source from
      (T (j x)).subtypeRestr_source _]
    exact ha
  choose J hJ using fun x => (hi x).2.2
  refine ⟨M, r, j, I, J, hm, hr, hj, ?_, ?_⟩
  · intro x
    have hx := hsrc x x (hcov x).1
    exact ⟨hx, ⟨(hcov x).2, (S x).map_source hx⟩, (hl.2.2.2 x).2.2.self_of_nhds,
      (hJ x).1, (hJ x).2.1⟩
  intro u f b F c A N d κ hcp ha hn hk hu hlow hf
  refine native_disc_sheet_assembly Q u Y I S V f 4 b F c A N d M κ r hcp ha hn hk
    (hc.comp continuous_subtype_val) (fun x => ⟨(ho x).mp x.property, hq x⟩)
    hsup hu hlow hf hl ?_
  intro x
  let W := ball (Y x) (2 * R x)
  refine ⟨?_, ⟨s (j x), B (j x), ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨ht, hv, _⟩ := (hi x).1 z hz
    have hs := hsrc x (I x z) ht
    exact ⟨hs, hv, (S x).map_source hs⟩
  · obtain ⟨_, _, hpatch, he⟩ := h (j x)
    refine native_disc_lift_sections q y (T (j x)) _ _ _ _ _ W (fun z => (I x z : X))
      hpatch he isOpen_ball (hi x).2.1 ?_
    intro z hz
    obtain ⟨ht, hv, hp⟩ := (hi x).1 z hz
    exact ⟨ht, hv, (half_pos ((ho x).mp x.property)).trans_le hp, (hl.2.2.2 x).2.1 z hz⟩
  · rw [(hJ x).2.1.fderiv]
    exact (hJ x).2.2

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_original_sheet))

end DifferentialGeometry.PDE.RicciFlow
end
