import IndexTheory.DeRham.DeRhamMayerVietoris

/-! # Extension by zero of compactly supported forms on an open submanifold -/
noncomputable section
open Classical Bundle Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Topology Manifold ContDiff Bundle

namespace IndexTheory.DeRham
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {k : ℕ} (U : Opens M) (α : DifferentialForm I U k)
  (hα : IsCompact (closure {x | α x ≠ 0}))

omit [T2Space M] in
private theorem zeroExtension_eq_zero_outside_image {x : M}
    (hx : x ∉ (Subtype.val : U → M) '' closure {x | α x ≠ 0}) :
    extendByZero I α x = 0 := by
  by_cases hxU : x ∈ U
  · rw [extendByZero_of_mem I α hxU]
    by_contra hn
    exact hx ⟨⟨x, hxU⟩, subset_closure hn, rfl⟩
  · exact dite_eq_right hxU

/-- A compactly supported smooth form on an open submanifold, smoothly extended by zero. -/
def extendFormOfCompactSupport : DifferentialForm I M k :=
  formOfCoord I (extendByZero I α) fun x => by
    by_cases hx : x ∈ U
    · exact contMDiffAt_formCoord_extendByZero I α hx
    · have hF := hα.image (continuous_subtype_val : Continuous (Subtype.val : U → M))
      have hxF : x ∉ (Subtype.val : U → M) '' closure {x | α x ≠ 0} := by
        rintro ⟨y, _, rfl⟩
        exact hx y.property
      apply (contMDiffAt_const (c := (0 : E [⋀^Fin k]→L[ℝ] ℝ))).congr_of_eventuallyEq
      filter_upwards [hF.isClosed.isOpen_compl.mem_nhds hxF] with y hy
      change (extendByZero I α y).compContinuousLinearMap _ = 0
      rw [zeroExtension_eq_zero_outside_image I U α hy]
      rfl

/-- The extension is the original form at interior points and zero elsewhere. -/
theorem extendFormOfCompactSupport_apply (x : M) :
    extendFormOfCompactSupport I U α hα x = extendByZero I α x := rfl

/-- Restriction of the compactly supported extension recovers the supplied form. -/
theorem pullback_extendFormOfCompactSupport :
    pullback (Subtype.val : U → M) contMDiff_subtype_val
      (extendFormOfCompactSupport I U α hα) = α := by
  apply ContMDiffSection.ext
  intro x
  rw [pullback_subtype_val_apply, extendFormOfCompactSupport_apply, extendByZero_val]

/-- The closed support of the extension is contained in the image of the original closed
support, so extension does not introduce any boundary support. -/
theorem closure_support_extendFormOfCompactSupport_subset :
    closure {x | extendFormOfCompactSupport I U α hα x ≠ 0} ⊆
      (Subtype.val : U → M) '' closure {x | α x ≠ 0} := by
  apply closure_minimal
  · intro x hx
    by_contra hn
    exact hx (zeroExtension_eq_zero_outside_image I U α hn)
  · exact (hα.image (continuous_subtype_val : Continuous (Subtype.val : U → M))).isClosed

end IndexTheory.DeRham

end
