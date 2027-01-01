/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntegralFirstCohomology
public import Smoothability.Topology.HomologyTransfer

/-! # Integral first cohomology vanishes under torsion homology and finite-cover transfer -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology

namespace Smoothability

/-- A nonzero common annihilator of first integral homology forces first integral cohomology
 to vanish. The argument uses the actual Kronecker equivalence, without a rationalization. -/
theorem integralFirstCohomology_subsingleton_of_annihilator (X : Type) [TopologicalSpace X]
    (d : ℕ) (hd : d ≠ 0)
    (h : ∀ a : singularModuleHomology ℤ 1 X, d • a = 0) :
    Subsingleton (singularModuleCohomology ℤ 1 X) := by
  have hz (φ : singularModuleHomology ℤ 1 X →ₗ[ℤ] ℤ) : φ = 0 := by
    ext a
    have ha := congrArg φ (h a)
    rw [map_nsmul, map_zero, nsmul_eq_mul] at ha
    exact (mul_eq_zero.mp ha).resolve_left (Nat.cast_ne_zero.mpr hd)
  have : Subsingleton (singularModuleHomology ℤ 1 X →ₗ[ℤ] ℤ) :=
    ⟨fun φ ψ => (hz φ).trans (hz ψ).symm⟩
  exact (integralFirstEvaluationEquiv X).injective.subsingleton

/-- If first homology vanishes upstairs, the degree of an actual finite covering annihilates
first integral homology downstairs. -/
theorem singularFirstHomology_nsmul_eq_zero_of_covering {E B : TopCat} {p : E ⟶ B}
    (hp : IsCoveringMap p) (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) {d : ℕ}
    (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d)
    [Subsingleton (singularModuleHomology ℤ 1 E)] (a : singularModuleHomology ℤ 1 B) :
    d • a = 0 := by
  have h := ConcreteCategory.congr_hom
    (singularHomologyTransfer_comp_map (k := ℤ) hp hfin hd 1) a
  change ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map p
    (singularHomologyTransfer hp hfin 1 a) = d • a at h
  rw [Subsingleton.elim (singularHomologyTransfer hp hfin 1 a) 0, map_zero] at h
  exact h.symm

/-- A nonzero-degree finite cover with vanishing first integral homology forces vanishing
first integral cohomology downstairs, even when first homology downstairs has torsion. -/
theorem integralFirstCohomology_subsingleton_of_covering {E B : TopCat} {p : E ⟶ B}
    (hp : IsCoveringMap p) (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) {d : ℕ}
    (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d) (hd0 : d ≠ 0)
    [Subsingleton (singularModuleHomology ℤ 1 E)] :
    Subsingleton (singularModuleCohomology ℤ 1 B) :=
  integralFirstCohomology_subsingleton_of_annihilator B d hd0
    (singularFirstHomology_nsmul_eq_zero_of_covering hp hfin hd)

end Smoothability
