import IndexTheory.Hodge.CollarGluingMinus
import IndexTheory.DeRham.DeRhamCompactExtension
import IndexTheory.Geometry.SignatureDiracCompactTests

/-! # Extending compactly supported signature test tuples -/
noncomputable section
open Classical Set Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff Topology
namespace IndexTheory
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]

/-- A compactly supported smooth signature test on an open submanifold extends smoothly
by zero, preserving both the restriction and the exact supporting set. -/
theorem exists_tupleExtension_of_compactSupport (U : Opens M)
    (Ψ : DifferentialForm (𝓡 4) U 0 × DifferentialForm (𝓡 4) U 1 ×
      DifferentialForm (𝓡 4) U 2 × DifferentialForm (𝓡 4) U 3 × DifferentialForm (𝓡 4) U 4)
    {F : Set U} (hF : IsCompact F) (hΨ : TupleVanishesOn Ψ Fᶜ) :
    ∃ ψ : DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
      DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4,
      pullbackT (Subtype.val : U → M) contMDiff_subtype_val ψ = Ψ ∧
      TupleVanishesOn ψ ((Subtype.val : U → M) '' F)ᶜ := by
  have hs {k : ℕ} (α : DifferentialForm (𝓡 4) U k)
      (hα : ∀ x ∉ F, α x = 0) : IsCompact (closure {x | α x ≠ 0}) := by
    exact hF.of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx => by by_contra hn; exact hx (hα x hn)) hF.isClosed)
  let e {k : ℕ} (α : DifferentialForm (𝓡 4) U k) (hα : ∀ x ∉ F, α x = 0) :=
    DeRham.extendFormOfCompactSupport (𝓡 4) U α (hs α hα)
  have hz {k : ℕ} (α : DifferentialForm (𝓡 4) U k) (hα : ∀ x ∉ F, α x = 0)
      {x : M} (hx : x ∉ (Subtype.val : U → M) '' F) : e α hα x = 0 := by
    change DeRham.extendByZero (𝓡 4) α x = 0
    by_cases hxU : x ∈ U
    · rw [DeRham.extendByZero_of_mem (𝓡 4) α hxU]
      exact hα ⟨x, hxU⟩ (fun hxF => hx ⟨⟨x, hxU⟩, hxF, rfl⟩)
    · exact dite_eq_right hxU
  let e0 := e Ψ.1 (fun x hx => (hΨ x hx).1)
  let e1 := e Ψ.2.1 (fun x hx => (hΨ x hx).2.1)
  let e2 := e Ψ.2.2.1 (fun x hx => (hΨ x hx).2.2.1)
  let e3 := e Ψ.2.2.2.1 (fun x hx => (hΨ x hx).2.2.2.1)
  let e4 := e Ψ.2.2.2.2 (fun x hx => (hΨ x hx).2.2.2.2)
  refine ⟨(e0,e1,e2,e3,e4), ?_, ?_⟩
  · change (DifferentialForm.pullback _ _ e0, DifferentialForm.pullback _ _ e1,
      DifferentialForm.pullback _ _ e2, DifferentialForm.pullback _ _ e3,
      DifferentialForm.pullback _ _ e4) = Ψ
    simp only [e0,e1,e2,e3,e4,e,DeRham.pullback_extendFormOfCompactSupport]
  · intro x hx
    exact ⟨hz _ (fun y hy => (hΨ y hy).1) hx,
      hz _ (fun y hy => (hΨ y hy).2.1) hx, hz _ (fun y hy => (hΨ y hy).2.2.1) hx,
      hz _ (fun y hy => (hΨ y hy).2.2.2.1) hx, hz _ (fun y hy => (hΨ y hy).2.2.2.2) hx⟩

end IndexTheory

end
