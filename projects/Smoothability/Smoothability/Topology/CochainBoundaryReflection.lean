/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-! # Injectivity on cohomology from reflection of actual coboundaries -/

public section
noncomputable section
open CategoryTheory

namespace Smoothability

/-- A cochain map is injective on positive-degree cohomology when every source cocycle whose
image has an actual primitive already has a primitive in the original source complex. -/
theorem cochain_homologyMap_injective_of_reflects_boundaries
    {R : Type*} [Ring R] {K L : CochainComplex (ModuleCat R) ℕ} (φ : K ⟶ L) (n : ℕ)
    (h : ∀ z : K.X (n + 1), K.d (n + 1) (n + 2) z = 0 →
      ∀ b : L.X n, L.d n (n + 1) b = φ.f (n + 1) z →
        ∃ a : K.X n, K.d n (n + 1) a = z) :
    Function.Injective (HomologicalComplex.homologyMap φ (n + 1)) := by
  apply (injective_iff_map_eq_zero (HomologicalComplex.homologyMap φ (n + 1)).hom).mpr
  intro c hc
  obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective (n + 1) c
  have hz : L.homologyπ (n + 1) (HomologicalComplex.cyclesMap φ (n + 1) z) = 0 := by
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyπ_naturality,
      ModuleCat.comp_apply]
    exact hc
  obtain ⟨b, hb⟩ := (L.moduleCat_homologyπ_eq_zero_iff
    (CochainComplex.prev_nat_succ n) _).mp hz
  have hb' : L.d n (n + 1) b = φ.f (n + 1) (K.iCycles (n + 1) z) := by
    have he := congrArg (fun t => L.iCycles (n + 1) t) hb
    simpa only [← ModuleCat.comp_apply, HomologicalComplex.toCycles_i,
      HomologicalComplex.cyclesMap_i] using he
  have hd : K.d (n + 1) (n + 2) (K.iCycles (n + 1) z) = 0 := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
    rfl
  obtain ⟨a, ha⟩ := h (K.iCycles (n + 1) z) hd b hb'
  apply (K.moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev_nat_succ n) z).mpr
  refine ⟨a, ?_⟩
  apply K.moduleCat_iCycles_injective (n + 1)
  simpa only [← ModuleCat.comp_apply, HomologicalComplex.toCycles_i] using ha

end Smoothability
