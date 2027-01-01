/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SimplyConnectedUnion
public import TauCeti.Topology.ComplexProjectiveSpace.Charts
public import Mathlib.Analysis.Convex.Contractible

/-! # Simple connectivity of actual complex projective space -/

public section

noncomputable section

open Set Topology

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-- Each standard affine domain is simply connected. -/
theorem isSimplyConnected_affineOpen (k : Fin (n + 1)) :
    IsSimplyConnected (affineOpen k) := by
  have : SimplyConnectedSpace (affineChart k).target := by
    rw [affineChart_target]
    exact (Homeomorph.Set.univ (Fin n → ℂ)).toHomotopyEquiv.simplyConnectedSpace
  change SimplyConnectedSpace (affineOpen k)
  rw [← affineChart_source k]
  exact (affineChart k).toHomeomorphSourceTarget.toHomotopyEquiv.simplyConnectedSpace

private theorem isPathConnected_coordinate_ne_zero (j : Fin n) :
    IsPathConnected {z : Fin n → ℂ | z j ≠ 0} := by
  classical
  have hc : IsPathConnected ({0}ᶜ : Set ℂ) :=
    isPathConnected_compl_singleton_of_one_lt_rank (by simp) 0
  have hp : ∀ i : Fin n, IsPathConnected (if i = j then ({0}ᶜ : Set ℂ) else univ) := by
    intro i
    split_ifs
    · exact hc
    · exact isPathConnected_univ
  convert IsPathConnected.pi hp using 1
  ext z
  simp only [mem_univ_pi, mem_ofPred_eq]
  constructor
  · intro hz i
    split_ifs with h
    · subst i
      exact hz
    · exact mem_univ _
  · intro hz
    simpa using hz j

/-- Standard affine domains have path-connected pairwise intersections. -/
theorem isPathConnected_affineOpen_inter (k l : Fin (n + 1)) :
    IsPathConnected (affineOpen k ∩ affineOpen l) := by
  have hc : IsPathConnected {z : Fin n → ℂ | Fin.insertNth (α := fun _ => ℂ) k 1 z l ≠ 0} := by
    induction l using k.succAboveCases with
    | x => simpa only [Fin.insertNth_apply_same, ne_eq, one_ne_zero, not_false_eq_true,
        ofPred_true] using (isPathConnected_univ : IsPathConnected (univ : Set (Fin n → ℂ)))
    | p j => simpa only [Fin.insertNth_apply_succAbove] using isPathConnected_coordinate_ne_zero j
  have himage : affineParam k '' {z : Fin n → ℂ |
      Fin.insertNth (α := fun _ => ℂ) k 1 z l ≠ 0} =
      affineOpen k ∩ affineOpen l := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨by simp, (affineParam_mem_affineOpen_iff k l z).mpr hz⟩
    · rintro ⟨hpk, hpl⟩
      have hkp : affineParam k (affineChart k p) = p := by
        simpa only [affineChart_symm_apply] using
          (affineChart k).left_inv (by simpa only [affineChart_source] using hpk)
      refine ⟨affineChart k p, ?_, hkp⟩
      exact (affineParam_mem_affineOpen_iff k l _).mp (hkp.symm ▸ hpl)
  rw [← himage]
  exact hc.image (continuous_affineParam k)

/-- Complex projective space is simply connected in every dimension, including dimension zero. -/
instance instSimplyConnectedSpace (n : ℕ) : SimplyConnectedSpace (ComplexProjectiveSpace n) := by
  let p := affineParam (0 : Fin (n + 1)) (fun _ => 1)
  have hp (k : Fin (n + 1)) : p ∈ affineOpen k := by
    simp only [p, affineParam_mem_affineOpen_iff]
    induction k using (0 : Fin (n + 1)).succAboveCases with
    | x => simp
    | p j => simp
  have h := isSimplyConnected_biUnion_finset_of_common_point Finset.univ
    Finset.univ_nonempty affineOpen p (fun k _ => hp k)
    (fun k _ => isOpen_affineOpen k) (fun k _ => isSimplyConnected_affineOpen k)
    (fun k _ l _ => isPathConnected_affineOpen_inter k l)
  have hcover : (⋃ k ∈ (Finset.univ : Finset (Fin (n + 1))), affineOpen k) = univ := by
    ext x
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_univ, iff_true]
    exact exists_mem_affineOpen x
  rw [hcover] at h
  let : SimplyConnectedSpace (univ : Set (ComplexProjectiveSpace n)) := h
  exact (Homeomorph.Set.univ _).symm.toHomotopyEquiv.simplyConnectedSpace

end TauCeti.ComplexProjectiveSpace
