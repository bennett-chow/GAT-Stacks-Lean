/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SimplyConnectedDeckPaths
public import TauCeti.Topology.Homotopy.Covering

/-! # Triviality of induced loop classes from actual covering lifts -/

public section
noncomputable section

open Set Topology CategoryTheory

namespace Smoothability

variable {E B Y : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace Y]
  [SimplyConnectedSpace E]

/-- If every path between two points of one covering fibre becomes trivial after
mapping to `Y`, then the induced fundamental-group map to `Y` is trivial. -/
theorem fundamentalGroup_map_range_eq_bot_of_covering_pathClass
    (p : C(E, B)) (hp : IsCoveringMap p) (f : C(B, Y))
    (h : ∀ z w : E, p z = p w → (f.comp p).pathClass z w ≍
      𝟙 (FundamentalGroupoid.mk (f (p z)))) (z : E) :
    (FundamentalGroup.map f (p z)).range = ⊥ := by
  rw [MonoidHom.range_eq_bot_iff]
  ext γ : 1
  apply CategoryTheory.End.ext
  change γ.toPath.map f = 𝟙 (FundamentalGroupoid.mk (f (p z)))
  let e : ↥(p ⁻¹' {p z}) := ⟨z, rfl⟩
  let w := hp.monodromy γ.toPath e
  let Γ := hp.liftPathQuotient γ.toPath e
  have hpc := h z w.1 w.property.symm
  rw [pathClass_eq_map_quotient (f.comp p) Γ, Path.Homotopic.Quotient.map_comp] at hpc
  have he : p e.1 = p z := e.property
  have hw : p w.1 = p z := w.property
  have hl : Γ.map p = γ.toPath.cast he hw :=
    hp.map_liftPathQuotient γ.toPath e
  rw [hl, Path.Homotopic.Quotient.map_cast] at hpc
  exact eq_of_heq ((Path.Homotopic.Quotient.cast_heq _ _).symm.trans hpc)

end Smoothability
