/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.CoveringRefinement
public import Smoothability.Topology.ContractibleChartNeighborhood
public import Smoothability.Topology.CechCoveredPullback
public import Mathlib.Tactic.FinCases
/-! # Contractible refinements with actual lifts of the original Čech transitions. -/
public section
noncomputable section
open Set TopologicalSpace
namespace Smoothability

/-- Every degree-one continuous Čech cochain on a compact real manifold admits
continuous lifts through a surjective covering after a contractible open refinement.
The resulting cochain projects to the actual covered pullback of the original one. -/
theorem exists_contractible_refinement_cechCoveringLifts
    {V X ι E Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] [T2Space X] [CompactSpace X]
    [TopologicalSpace E] [TopologicalSpace Y]
    (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = univ)
    (f : E → Y) (hf : IsCoveringMap f) (hs : Function.Surjective f)
    (g : CechContinuousCochain (fun i => (U i : Set X)) Y 1) :
    ∃ (W : X → Opens X) (r : X → ι),
      (⋃ x, (W x : Set X) = univ) ∧ (∀ x, ContractibleSpace (W x)) ∧
        ∃ hWU : ∀ x, (W x : Set X) ⊆ U (r x),
          ∃ l : CechContinuousCochain (fun x => (W x : Set X)) E 1,
            ∀ (a : Fin 2 → X) (w : cechOverlap (fun x => (W x : Set X)) a),
              f (l a w) = cechCoveredPullback (fun x => (W x : Set X))
                (fun i => (U i : Set X)) (ContinuousMap.id X) r hWU 1 g a w := by
  classical
  let pairMap (i j : ι) : C((U i ⊓ U j : Opens X), Y) :=
    (g ![i, j]).comp ⟨fun w => ⟨w.val, by
      intro k
      fin_cases k
      · exact w.property.1
      · exact w.property.2⟩, by fun_prop⟩
  obtain ⟨W, r, hxW, hWU, hWc, hWl⟩ :=
    exists_basis_refinement_covering_lifts_of_compact U hU
      (fun O => ContractibleSpace O) (exists_contractible_open_subset (E := V))
      f hf hs pairMap
  choose lift hlift using hWl
  let q (a : Fin 2 → X) :
      C(cechOverlap (fun x => (W x : Set X)) a, (W (a 0) ⊓ W (a 1) : Opens X)) :=
    ⟨fun w => ⟨w.val, w.property 0, w.property 1⟩, by fun_prop⟩
  refine ⟨W, r, eq_univ_of_forall (fun x => mem_iUnion.mpr ⟨x, hxW x⟩),
    hWc, hWU, fun a => (lift (a 0) (a 1)).comp (q a), ?_⟩
  intro a w
  have ha : ![r (a 0), r (a 1)] = r ∘ a := by
    ext k
    fin_cases k <;> rfl
  have heval (b c : Fin 2 → ι) (hbc : b = c)
      (u : cechOverlap (fun i => (U i : Set X)) b)
      (v : cechOverlap (fun i => (U i : Set X)) c) (huv : u.val = v.val) :
      g b u = g c v := by
    subst c
    exact congrArg (g b) (Subtype.ext huv)
  exact (hlift (a 0) (a 1) (q a w)).trans (heval _ _ ha _ _ rfl)

end Smoothability
