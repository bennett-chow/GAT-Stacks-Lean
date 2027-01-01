/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Data.Bundle

/-! # Dependent lifts of actual total-space maps

Base equality is transported in the genuine dependent fiber.
-/
noncomputable section
open Set

namespace Bundle.TotalSpace

/-- A total-space map over a prescribed base map on a set can be represented
there by an actual dependent section along that base map. Outside the set
the section is merely totalized; no regularity there is asserted. -/
theorem exists_lift_eqOn_of_proj_eqOn
    {B X F : Type*} {V : B → Type*} [∀ b, Zero (V b)]
    (f : X → B) (s : X → TotalSpace F V) {W : Set X}
    (hproj : EqOn (fun x => (s x).proj) f W) :
    ∃ v : (x : X) → V (f x),
      EqOn (fun x => (⟨f x, v x⟩ : TotalSpace F V)) s W := by
  classical
  let v : (x : X) → V (f x) := fun x =>
    if h : (s x).proj = f x then cast (congrArg V h) (s x).snd else 0
  refine ⟨v, ?_⟩
  intro x hx
  have h : (s x).proj = f x := hproj hx
  dsimp only [v]
  rw [dite_eq_left h]
  exact (TotalSpace.mk_cast (F := F) h (s x).snd).trans (TotalSpace.eta (s x))

end Bundle.TotalSpace

end
