import Continuation.KirbySiebenmannActionGroupoid.All

/-! Lifting an arbitrary genuine parameter-dependent edge label starting at a prescribed coset. -/
noncomputable section
open CategoryTheory Opposite Smoothability.TopologicalHomeomorphismFamily
open scoped Simplicial

example {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : Smoothability.TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj ⦋1⦌) F)
    (q : topPLCosets F ⦋1⦌) :
    ∃ u : (topPLActionBar F) _⦋1⦌,
      (actionBarProjection F).app _ u =
        ComposableArrows.mk₁ (X₀ := SingleObj.star
          (Smoothability.TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj ⦋1⦌) F))
          (X₁ := SingleObj.star _) e ∧
        (u.obj 0).back = q ∧ (u.obj 1).back = e • q := by
  let G := Smoothability.TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj ⦋1⦌) F
  let b : (topBar F) _⦋1⦌ := ComposableArrows.mk₁ (X₀ := SingleObj.star G)
    (X₁ := SingleObj.star G) e
  let h := actionBarDegreeEquiv F ⦋1⦌
  let u := h.symm (b, q)
  have he := h.apply_symm_apply (b, q)
  exact ⟨u, congrArg Prod.fst he, congrArg Prod.snd he,
    actionBarDegreeEquiv_symm_vertex F ⦋1⦌ b q 1⟩
