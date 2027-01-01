/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ComplexTwoFormGluing
public import Smoothability.Topology.OpenGluingSmooth
public import Smoothability.Topology.OpenSubsetLocalDiffeomorph

/-! # Gluing actual holomorphic two-forms along the original open overlap -/

public section
noncomputable section

open Set Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Smoothability.OpenGluing

universe u
local notation "I" => 𝓘(ℂ, ℂ × ℂ)

@[expose] def formDomain (X Y : Type u) : Bool → Type u
  | false => X
  | true => Y

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (ℂ × ℂ) X] [ChartedSpace (ℂ × ℂ) Y]
  {U : Opens X} {V : Opens Y}

instance formDomain_topologicalSpace (b : Bool) : TopologicalSpace (formDomain X Y b) := by
  cases b <;> dsimp [formDomain] <;> infer_instance

instance formDomain_chartedSpace (b : Bool) : ChartedSpace (ℂ × ℂ) (formDomain X Y b) := by
  cases b <;> dsimp [formDomain] <;> infer_instance

instance formDomain_isManifold [IsManifold I 1 X] [IsManifold I 1 Y] (b : Bool) :
    IsManifold I 1 (formDomain X Y b) := by
  cases b <;> dsimp [formDomain] <;> infer_instance

@[expose] def formParam (e : U ≃ₜ V) : ∀ b, formDomain X Y b → OpenGluing e
  | false => left e
  | true => right e

@[expose] def formLocal (η : ComplexTwoForm X) (θ : ComplexTwoForm Y) :
    ∀ b, ComplexTwoForm (formDomain X Y b)
  | false => η
  | true => θ

variable [IsManifold I ∞ X] [IsManifold I ∞ Y]

variable (e : U ≃ₜ V) (he : ContMDiff I I ∞ e) (he' : ContMDiff I I ∞ e.symm)

include he he' in
theorem formParam_localDiffeomorph (b : Bool) :
    IsLocalDiffeomorph I I ∞ (formParam e b) := by
  cases b
  · exact isLocalDiffeomorph_left e he he'
  · exact isLocalDiffeomorph_right e he he'

omit [ChartedSpace (ℂ × ℂ) X] [ChartedSpace (ℂ × ℂ) Y]
  [IsManifold I ∞ X] [IsManifold I ∞ Y] in
theorem formParam_cover (z : OpenGluing e) : ∃ b x, formParam e b x = z := by
  have h : z ∈ range (left e) ∪ range (right e) :=
    (range_left_union_range_right e).symm ▸ mem_univ z
  rcases h with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact ⟨false, x, hx⟩
  · exact ⟨true, x, hx⟩

open ComplexTwoForm

private theorem eq_transport_symm {Z : Type*} {A : Z → Type*} {a b : Z}
    (h : a = b) (p : A a) (q : A b) (he : h.symm ▸ q = p) : h ▸ p = q := by
  cases h
  exact he.symm

/-- Equality of the actual pullbacks on the overlap is exactly the compatibility needed
for the existing two-piece topological and smooth gluing. -/
theorem formLocal_compatible (η : ComplexTwoForm X) (θ : ComplexTwoForm Y)
    (hc : pullback (Subtype.val : U → X) η =
      pullback ((Subtype.val : V → Y) ∘ e) θ) :
    FamilyCompatible (formParam e) (formParam_localDiffeomorph e he he') (formLocal η θ) := by
  have hcros (z : U) (h : left e z = right e (e z)) :
      h ▸ pushAt (left e) (isLocalDiffeomorph_left e he he') η z =
        pushAt (right e) (isLocalDiffeomorph_right e he he') θ (e z) := by
    apply pushAt_eq_of_common_param (left e) (isLocalDiffeomorph_left e he he')
      (right e) (isLocalDiffeomorph_right e he he') η θ
      (Subtype.val : U → X) ((Subtype.val : V → Y) ∘ e) z
      (isLocalDiffeomorph_subtypeVal U z)
      ((contMDiff_subtype_val.comp he).mdifferentiableAt (by simp))
      (Eventually.of_forall fun y => (left_overlap e y).symm) (congrFun hc z) h
  intro b c x y h
  cases b <;> cases c
  · have hxy := (isOpenEmbedding_left e).injective h
    subst y
    rfl
  · obtain ⟨z, rfl, rfl⟩ := (left_eq_right_iff e x y).mp h
    exact hcros z h
  · obtain ⟨z, rfl, rfl⟩ := (left_eq_right_iff e y x).mp h.symm
    exact eq_transport_symm
      (A := fun z : OpenGluing e => TangentSpace I z [⋀^Fin 2]→L[ℂ] ℂ)
      h _ _ (hcros z h.symm)
  · have hxy := (isOpenEmbedding_right e).injective h
    subst y
    rfl

/-- The actual section on the existing glued carrier. -/
@[expose] def complexForm (η : ComplexTwoForm X) (θ : ComplexTwoForm Y) :
    ComplexTwoForm (OpenGluing e) :=
  glue (formParam e) (formParam_localDiffeomorph e he he') (formParam_cover e) (formLocal η θ)

theorem complexForm_pullback_left (η : ComplexTwoForm X) (θ : ComplexTwoForm Y)
    (hc : pullback (Subtype.val : U → X) η =
      pullback ((Subtype.val : V → Y) ∘ e) θ) :
    pullback (left e) (complexForm e he he' η θ) = η :=
  pullback_glue _ _ _ _ (formLocal_compatible e he he' η θ hc) false

theorem complexForm_pullback_right (η : ComplexTwoForm X) (θ : ComplexTwoForm Y)
    (hc : pullback (Subtype.val : U → X) η =
      pullback ((Subtype.val : V → Y) ∘ e) θ) :
    pullback (right e) (complexForm e he he' η θ) = θ :=
  pullback_glue _ _ _ _ (formLocal_compatible e he he' η θ hc) true

theorem complexForm_isHolomorphic [IsManifold I 1 (OpenGluing e)]
    (η : ComplexTwoForm X) (θ : ComplexTwoForm Y)
    (hc : pullback (Subtype.val : U → X) η =
      pullback ((Subtype.val : V → Y) ∘ e) θ)
    (hη : η.IsHolomorphic) (hθ : θ.IsHolomorphic) :
    (complexForm e he he' η θ).IsHolomorphic := by
  apply isHolomorphic_glue _ _ _ _ (formLocal_compatible e he he' η θ hc)
  intro b
  cases b
  · exact hη
  · exact hθ

theorem complexForm_ne_zero (η : ComplexTwoForm X) (θ : ComplexTwoForm Y)
    (hc : pullback (Subtype.val : U → X) η =
      pullback ((Subtype.val : V → Y) ∘ e) θ)
    (hη : ∀ x, η x ≠ 0) (hθ : ∀ y, θ y ≠ 0) (z : OpenGluing e) :
    complexForm e he he' η θ z ≠ 0 := by
  apply glue_ne_zero _ _ _ _ (formLocal_compatible e he he' η θ hc) _ z
  intro b
  cases b
  · exact hη
  · exact hθ

end Smoothability.OpenGluing
