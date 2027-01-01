/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Topology.Order.Lattice

/-! # Compact preimages and finite fibers under monic coordinate equations -/

open Set Topology
open scoped NNReal

namespace MMPCheck

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A uniform bound on all roots as the parameter ranges over a compact set. -/
theorem roots_bounded_on_compact (p : Y → Polynomial ℂ)
    (hm : ∀ y, (p y).Monic) {n : ℕ} (hd : ∀ y, (p y).natDegree = n)
    (hcont : ∀ i, Continuous (fun y => (p y).coeff i))
    (K : Set Y) (hk : IsCompact K) :
    ∃ C : ℝ, ∀ y ∈ K, ∀ z : ℂ, (p y).IsRoot z → ‖z‖ ≤ C := by
  have cont : Continuous (fun y => (p y).cauchyBound) := by
    have hl : ∀ y, (p y).leadingCoeff = 1 := fun y => (hm y).leadingCoeff
    simp only [Polynomial.cauchyBound, hd, hl, nnnorm_one, div_one]
    exact (Continuous.finset_sup_apply (s := Finset.range n)
      (f := fun i y => ‖(p y).coeff i‖₊) fun i _ => (hcont i).nnnorm).add continuous_const
  obtain ⟨C, hC⟩ := hk.bddAbove_image cont.continuousOn
  refine ⟨C, ?_⟩
  intro y hy z hz
  have h : ‖z‖₊ ≤ C :=
    (Polynomial.IsRoot.norm_lt_cauchyBound (hm y).ne_zero hz).le.trans (hC ⟨y, hy, rfl⟩)
  exact NNReal.coe_le_coe.mpr h

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- Finite fibers are needed to distinguish all points over two selected
values of the normalization coordinates by a single primitive element. -/
theorem finite_fibers_of_monic [Finite ι]
    (t : X → Y) (e : X → ι → ℂ) (he : Function.Injective e)
    (p : ι → Y → Polynomial ℂ) (hm : ∀ i y, (p i y).Monic)
    (root : ∀ x i, (p i (t x)).IsRoot (e x i)) (y : Y) :
    (t ⁻¹' {y}).Finite := by
  classical
  let s : ι → Set ℂ := fun i => ((p i y).roots.toFinset : Set ℂ)
  have hf : {f : ι → ℂ | ∀ i, f i ∈ s i}.Finite :=
    Set.Finite.pi' (t := s) fun i => Finset.finite_toSet _
  refine (hf.preimage he.injOn).subset ?_
  intro x hx i
  have hxy : t x = y := hx
  have h := root x i
  rw [hxy] at h
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hm i y).ne_zero).mpr h)

/-- On a closed coordinate embedding, monic equations over a compact
parameter set bound the preimage inside a product of compact disks. -/
theorem compact_preimage_of_monic [T2Space Y]
    (t : X → Y) (ht : Continuous t)
    (e : X → ι → ℂ) (he : IsClosedEmbedding e)
    (p : ι → Y → Polynomial ℂ) (hm : ∀ i y, (p i y).Monic)
    (n : ι → ℕ) (hd : ∀ i y, (p i y).natDegree = n i)
    (hcont : ∀ i k, Continuous (fun y => (p i y).coeff k))
    (root : ∀ x i, (p i (t x)).IsRoot (e x i)) (K : Set Y) (hk : IsCompact K) :
    IsCompact (t ⁻¹' K) := by
  choose C hC using fun i => roots_bounded_on_compact (p i) (hm i) (hd i) (hcont i) K hk
  have hprod : IsCompact (Set.pi univ (fun i => Metric.closedBall (0 : ℂ) (C i))) :=
    isCompact_univ_pi fun i => isCompact_closedBall _ _
  apply (he.isCompact_preimage hprod).of_isClosed_subset (hk.isClosed.preimage ht)
  intro x hx i _
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hC i _ hx _ (root x i)

end MMPCheck
