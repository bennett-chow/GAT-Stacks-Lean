/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Diameter from a finite ball cover of a connected space

Connectedness gives a chain of overlapping balls. Removing repeated vertices
bounds its length by the number of centers. Extended distances are allowed,
so finiteness of the resulting diameter is a conclusion when the radius is
finite. This supplies the metric part of finite-cover diameter control.
-/

noncomputable section
open Set
open scoped ENNReal
namespace Metric
variable {X : Type*} [PseudoEMetricSpace X] [PreconnectedSpace X]
  {ι : Type*} [Fintype ι]

/-- A finite radius-r ball cover of a connected space bounds every distance
by twice the radius times the number of centers. -/
theorem edist_le_two_mul_card_mul_of_eball_cover
    (c : ι → X) {r : ℝ≥0∞} (hcover : ∀ x : X, ∃ i, x ∈ eball (c i) r)
    (x y : X) : edist x y ≤ (2 * Fintype.card ι : ℝ≥0∞) * r := by
  classical
  let U : ι → Set X := fun i => eball (c i) r
  have hU : (⋃ i, U i) = univ := iUnion_eq_univ_iff.mpr hcover
  obtain ⟨i, hi⟩ := hcover x
  obtain ⟨j, hj⟩ := hcover y
  have hchain := (hU ▸ isPreconnected_univ).transGen_of_iUnion
    (fun _ => isOpen_eball) i j ⟨x, hi⟩ ⟨y, hj⟩
  let G : SimpleGraph ι := {
    Adj := fun i j => i ≠ j ∧ (U i ∩ U j).Nonempty
    symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa only [inter_comm] using h.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hstep {i j : ι} (h : (U i ∩ U j).Nonempty) : G.Reachable i j := by
    by_cases hij : i = j
    · subst j
      exact SimpleGraph.Reachable.rfl
    · exact (show G.Adj i j from ⟨hij, h⟩).reachable
  have hreach : G.Reachable i j := by
    clear hj
    induction hchain with
    | single h => exact hstep h
    | tail _ h ih => exact ih.trans (hstep h)
  obtain ⟨w, hw⟩ := hreach.exists_isPath
  have hedge {i j : ι} (h : G.Adj i j) : edist (c i) (c j) ≤ 2 * r := by
    obtain ⟨z, hz, hz'⟩ := h.2
    calc
      _ ≤ edist (c i) z + edist z (c j) := edist_triangle _ _ _
      _ ≤ r + r := add_le_add (by simpa only [edist_comm] using hz.le) hz'.le
      _ = _ := (two_mul r).symm
  have hwalk {i j : ι} (w : G.Walk i j) :
      edist (c i) (c j) ≤ (w.length : ℝ≥0∞) * (2 * r) := by
    induction w with
    | nil => simp
    | @cons i j k h w ih =>
      calc
        _ ≤ edist (c i) (c j) + edist (c j) (c k) := edist_triangle _ _ _
        _ ≤ 2 * r + (w.length : ℝ≥0∞) * (2 * r) := add_le_add (hedge h) ih
        _ = _ := by simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]; ring
  calc
    edist x y ≤ edist x (c i) + edist (c i) (c j) + edist (c j) y := edist_triangle4 _ _ _ _
    _ ≤ r + (w.length : ℝ≥0∞) * (2 * r) + r :=
      add_le_add (add_le_add hi.le (hwalk w)) (by simpa only [edist_comm] using hj.le)
    _ = ((w.length + 1 : ℕ) : ℝ≥0∞) * (2 * r) := by push_cast; ring
    _ ≤ (Fintype.card ι : ℝ≥0∞) * (2 * r) := by
      gcongr
      exact_mod_cast hw.length_lt
    _ = _ := by ring

end Metric
