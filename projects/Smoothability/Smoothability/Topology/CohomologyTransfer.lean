/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Transfer.Degree
public import TauCeti.AlgebraicTopology.Cohomology.Basic

/-! # Finite-cover transfer on the actual singular cochains and cohomology

The maps are obtained by applying the contravariant linear Yoneda functor to
Tau Ceti's simplex-lifting chain transfer. No interchange of an infinite cochain
product with scalar extension is used.
-/

public section
noncomputable section

open CategoryTheory Limits Opposite

namespace Smoothability

variable {k : Type} [CommRing k] {E B : TopCat} {p : E ⟶ B}

/-- Precomposition with the actual chain transfer, on the usual singular cochains. -/
@[expose] def singularCochainTransfer (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) :
    E.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k) ⟶
      B.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k) :=
  (TauCeti.ChainComplex.linearYonedaFunctor k (ModuleCat.of k k)).map
    (hp.singularTransfer hfin (ModuleCat.of k k)).op

/-- Pullback followed by transfer multiplies cochains by the covering degree. -/
theorem singularCochainMap_comp_transfer (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) {d : ℕ} (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d) :
    TopCat.singularCochainComplexMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) p ≫
      singularCochainTransfer hp hfin = d • 𝟙 _ := by
  let F := TauCeti.ChainComplex.linearYonedaFunctor
    (C := ModuleCat.{0} k) (α := ℕ) k (ModuleCat.of k k)
  have h := congrArg (fun f => F.map f.op)
    (hp.singularTransfer_comp_chainComplexMap hfin (ModuleCat.of k k) hd)
  have hn : (d • 𝟙 ((TopCat.toSSet.obj B).chainComplex (ModuleCat.of k k))).op =
      d • 𝟙 (op ((TopCat.toSSet.obj B).chainComplex (ModuleCat.of k k))) := rfl
  rw [hn, Functor.map_nsmul, CategoryTheory.Functor.map_id] at h
  simp only [op_comp, Functor.map_comp] at h
  convert h using 1 <;> rfl

/-- The actual transfer induced on ordinary singular cohomology. -/
@[expose] def singularCohomologyTransfer (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (n : ℕ) :
    E.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n ⟶
      B.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n :=
  HomologicalComplex.homologyMap (singularCochainTransfer hp hfin) n

/-- Pullback followed by the actual cohomology transfer is multiplication by the degree. -/
theorem singularCohomologyMap_comp_transfer (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) {d : ℕ} (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d) (n : ℕ) :
    TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) p n ≫
      singularCohomologyTransfer hp hfin n = d • 𝟙 _ := by
  rw [singularCohomologyTransfer, TopCat.singularCohomologyMap,
    ← HomologicalComplex.homologyMap_comp, singularCochainMap_comp_transfer hp hfin hd]
  exact (HomologicalComplex.homologyFunctor (ModuleCat k) _ n).map_nsmul.trans
    (congrArg (d • ·) ((HomologicalComplex.homologyFunctor (ModuleCat k) _ n).map_id _))

variable {G : Type*} [Group G] [Fintype G] [MulAction G E]

/-- Transfer followed by pullback is the sum of the actual deck pullbacks on cochains. -/
theorem singularCochainTransfer_comp_map (hG : IsQuotientCoveringMap p G) :
    singularCochainTransfer (k := k) hG.isCoveringMap hG.finite_fiber ≫
      TopCat.singularCochainComplexMap p =
        ∑ g : G, TopCat.singularCochainComplexMap
          (TopCat.ofHom ⟨(g • ·), hG.continuous_const_smul g⟩) := by
  let F := TauCeti.ChainComplex.linearYonedaFunctor
    (C := ModuleCat.{0} k) (α := ℕ) k (ModuleCat.of k k)
  have h := congrArg (fun f => F.map f.op) (hG.chainComplexMap_comp_singularTransfer
    (ModuleCat.of k k))
  simp only [op_comp, Functor.map_comp, op_sum, Functor.map_sum] at h
  convert h using 1 <;> rfl

/-- The deck-sum formula holds for the actual cohomology transfer in every degree. -/
theorem singularCohomologyTransfer_comp_map (hG : IsQuotientCoveringMap p G) (n : ℕ) :
    singularCohomologyTransfer (k := k) hG.isCoveringMap hG.finite_fiber n ≫
      TopCat.singularCohomologyMap p n =
        ∑ g : G, TopCat.singularCohomologyMap
          (TopCat.ofHom ⟨(g • ·), hG.continuous_const_smul g⟩) n := by
  rw [singularCohomologyTransfer, TopCat.singularCohomologyMap,
    ← HomologicalComplex.homologyMap_comp, singularCochainTransfer_comp_map hG]
  exact (HomologicalComplex.homologyFunctor (ModuleCat k) _ n).map_sum _ _

end Smoothability
