/- Selected original source.
Provenance: work/determinant-curvature-port/Forms/source-provenance.json. -/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap

/-! # The original alternating-map bundle abbreviation -/

@[expose] public section

noncomputable section

section defs

variable (𝕜 : Type*) [CommSemiring 𝕜] (ι : Type*) [Fintype ι]
variable {B : Type*}

protected abbrev Bundle.continuousAlternatingMap (_F₁ : Type*) (E₁ : B → Type*)
    [∀ x, AddCommMonoid (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
    (_F₂ : Type*) (E₂ : B → Type*) [∀ x, AddCommMonoid (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
    [∀ x, TopologicalSpace (E₂ x)] (x : B) : Type _ :=
  E₁ x [⋀^ι]→L[𝕜] E₂ x

notation3 "⋀^" ι "⟮" 𝕜 "; " F₁ ", " E₁ "; " F₂ ", " E₂ "⟯" =>
  Bundle.continuousAlternatingMap 𝕜 ι F₁ E₁ F₂ E₂

end defs
