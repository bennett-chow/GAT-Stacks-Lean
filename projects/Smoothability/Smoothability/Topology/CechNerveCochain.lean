/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechContinuousCochain
public import TauCeti.Topology.Category.TopCat.Cech.Nerve
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Category.TopCat.Limits.Basic

/-! # Evaluating continuous Čech cochains on the actual topological nerve -/

public section
noncomputable section
open CategoryTheory Limits TopologicalSpace Opposite
open scoped Simplicial

universe u

namespace Smoothability
variable {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)

/-- The original topological Čech nerve space in degree `n`. -/
abbrev CechNerveSpace (n : ℕ) := (TauCeti.TopCat.openCoverArrow U).cechNerve.obj (op ⦋n⦌)

/-- The ambient point underlying a point of the actual Čech nerve. -/
@[expose] def cechNerveBase (n : ℕ) : CechNerveSpace U n ⟶ X :=
  WidePullback.base (fun _ : Fin (n + 1) => TauCeti.TopCat.openCoverMap U)

/-- A component of the actual Čech nerve point, with its original cover index. -/
@[expose] def cechNerveComponent (n : ℕ) (i : Fin (n + 1)) :
    CechNerveSpace U n ⟶ TopCat.of (Σ a, U a) :=
  WidePullback.π (fun _ : Fin (n + 1) => TauCeti.TopCat.openCoverMap U) i

/-- Every component of a nerve point lies over its actual ambient point. -/
theorem cechNerveComponent_base (n : ℕ) (i : Fin (n + 1)) (x : CechNerveSpace U n) :
    (cechNerveComponent U n i x).2.1 = cechNerveBase U n x := by
  have h := ConcreteCategory.congr_hom
    (WidePullback.π_arrow (fun _ : Fin (n + 1) => TauCeti.TopCat.openCoverMap U) i) x
  calc
    _ = TauCeti.TopCat.openCoverMap U (cechNerveComponent U n i x) :=
      (TauCeti.TopCat.openCoverMap_apply U _).symm
    _ = cechNerveBase U n x := h

/-- The ambient point lies in each cover member selected by its nerve components. -/
theorem cechNerveBase_mem (n : ℕ) (i : Fin (n + 1)) (x : CechNerveSpace U n) :
    cechNerveBase U n x ∈ U (cechNerveComponent U n i x).1 := by
  rw [← cechNerveComponent_base U n i x]
  exact (cechNerveComponent U n i x).2.2

variable {A : Type*} [TopologicalSpace A]

/-- Evaluate a continuous intersection cochain on a point of the original topological nerve. -/
@[expose] def cechNerveCochainValue (n : ℕ)
    (c : CechContinuousCochain (fun i => (U i : Set X)) A n) (x : CechNerveSpace U n) : A :=
  c (fun i => (cechNerveComponent U n i x).1)
    ⟨cechNerveBase U n x, fun i => cechNerveBase_mem U n i x⟩

/-- On a connected parameter space, nerve components choose fixed cover indices. -/
theorem cechNerveComponent_index_constant {Z : Type*} [TopologicalSpace Z] [ConnectedSpace Z]
    (n : ℕ) (f : C(Z, CechNerveSpace U n)) (i : Fin (n + 1)) :
    ∃ a : ι, ∀ z, (cechNerveComponent U n i (f z)).1 = a := by
  obtain ⟨a, l, _, hl⟩ :=
    ((cechNerveComponent U n i).hom.continuous.comp f.continuous).exists_lift_sigma
  refine ⟨a, fun z => ?_⟩
  exact congrArg Sigma.fst (congrFun hl z)

/-- A continuous Čech cochain with discrete coefficients is constant along every connected
parameterization of the actual nerve space. This gives its singular degree-zero cocycle equation. -/
theorem cechNerveCochainValue_constant [DiscreteTopology A]
    {Z : Type*} [TopologicalSpace Z] [ConnectedSpace Z] (n : ℕ)
    (c : CechContinuousCochain (fun i => (U i : Set X)) A n)
    (f : C(Z, CechNerveSpace U n)) (z w : Z) :
    cechNerveCochainValue U n c (f z) = cechNerveCochainValue U n c (f w) := by
  choose a ha using cechNerveComponent_index_constant U n f
  have hm (y : Z) : cechNerveBase U n (f y) ∈ cechOverlap (fun i => (U i : Set X)) a := by
    intro i
    rw [← ha i y]
    exact cechNerveBase_mem U n i (f y)
  let f' : C(Z, cechOverlap (fun i => (U i : Set X)) a) :=
    ⟨fun y => ⟨cechNerveBase U n (f y), hm y⟩,
      ((cechNerveBase U n).hom.continuous.comp f.continuous).subtype_mk hm⟩
  have he (y : Z) : cechNerveCochainValue U n c (f y) = c a (f' y) := by
    have hi : (fun i => (cechNerveComponent U n i (f y)).1) = a := funext fun i => ha i y
    cases hi
    rfl
  rw [he, he]
  exact PreconnectedSpace.constant (inferInstance : PreconnectedSpace Z)
    ((c a).continuous.comp f'.continuous)

end Smoothability
