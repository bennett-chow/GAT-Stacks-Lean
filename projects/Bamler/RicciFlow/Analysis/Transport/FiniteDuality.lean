/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Convex.FiniteCostDuality

/-!
# Finite transport duality

Actual feasible probability matrices and real transport potentials satisfy
strong duality in cost-bound form. No duality result is an input hypothesis.
-/

namespace FiniteTransport
open Set
open scoped BigOperators
/-- For finite probability weights, every strict lower bound on all coupling costs is
exceeded by the objective of actual feasible transport potentials. -/
theorem exists_dual_potentials_of_forall_cost_gt
    {A B : Type*} [Fintype A] [Fintype B]
    (p : A → ℝ) (q : B → ℝ) (c : A → B → ℝ) (z : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1)
    (hcost : ∀ γ : A → B → ℝ, (∀ i j, 0 ≤ γ i j) →
      (∀ i, ∑ j, γ i j = p i) → (∀ j, ∑ i, γ i j = q j) →
      z < ∑ i, ∑ j, γ i j * c i j) :
    ∃ (α : A → ℝ) (β : B → ℝ),
      (∀ i j, α i + β j ≤ c i j) ∧ z < (∑ i, p i * α i) + ∑ j, q j * β j := by
  classical
  let x : A × B → (A → ℝ) × (B → ℝ) :=
    fun ij => (Pi.single ij.1 1, Pi.single ij.2 1)
  have hrow (w : A × B → ℝ) (i : A) :
      (∑ ij, w ij • x ij).1 i = ∑ j, w (i,j) := by
    simp [x, Fintype.sum_prod_type, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  have hcol (w : A × B → ℝ) (j : B) :
      (∑ ij, w ij • x ij).2 j = ∑ i, w (i,j) := by
    simp [x, Fintype.sum_prod_type, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  obtain ⟨f,a,hbound,hstrict⟩ := Convex.exists_affine_minorant_of_finite_cost_gt
    x (fun ij => c ij.1 ij.2)
    (p,q) z (by
      refine ⟨fun ij => p ij.1 * q ij.2,fun ij => mul_nonneg (hp _) (hq _),?_,?_⟩
      · simp [Fintype.sum_prod_type, ← Finset.mul_sum, hp1, hq1]
      · ext i
        · rw [hrow]
          simp [← Finset.mul_sum,hq1]
        · rw [hcol]
          simp [← Finset.sum_mul,hp1]) (by
      intro w hw _ hwb
      have hr (i : A) : ∑ j, w (i,j) = p i := by
        simpa only [hrow] using congrArg (fun v : (A → ℝ) × (B → ℝ) => v.1 i) hwb
      have hc (j : B) : ∑ i, w (i,j) = q j := by
        simpa only [hcol] using congrArg (fun v : (A → ℝ) × (B → ℝ) => v.2 j) hwb
      simpa only [Fintype.sum_prod_type] using
        hcost (fun i j => w (i,j)) (fun i j => hw (i,j)) hr hc)
  let α : A → ℝ := fun i => f (Pi.single i 1,0) + a
  let β : B → ℝ := fun j => f (0,Pi.single j 1)
  have hdecomp (r : A → ℝ) (s : B → ℝ) :
      f (r,s) = (∑ i, r i * f (Pi.single i 1,0)) +
        ∑ j, s j * f (0,Pi.single j 1) := by
    have heq : (r,s) = (∑ i, r i • (Pi.single i 1,(0 : B → ℝ))) +
        ∑ j, s j • ((0 : A → ℝ),Pi.single j 1) := by
      ext i <;> simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
    calc
      f (r,s) = f ((∑ i, r i • (Pi.single i 1,(0 : B → ℝ))) +
        ∑ j, s j • ((0 : A → ℝ),Pi.single j 1)) := congrArg f heq
      _ = _ := by simp only [map_add,map_sum,map_smul,smul_eq_mul]
  refine ⟨α,β,?_,?_⟩
  · intro i j
    have heq : x (i,j) = (Pi.single i 1,(0 : B → ℝ)) +
        ((0 : A → ℝ),Pi.single j 1) := by simp [x]
    have hh := hbound (i,j)
    rw [heq,map_add] at hh
    dsimp [α,β]
    linarith
  · rw [hdecomp] at hstrict
    simpa [α,β,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hp1,add_assoc,
      add_left_comm,add_comm] using hstrict

open scoped BigOperators
/-- Weak transport duality for actual finite coupling matrices. -/
theorem dual_objective_le_cost {A B : Type*} [Fintype A] [Fintype B]
    (p : A → ℝ) (q : B → ℝ) (c : A → B → ℝ)
    (γ : A → B → ℝ) (hγ : ∀ i j, 0 ≤ γ i j)
    (hrow : ∀ i, ∑ j, γ i j = p i) (hcol : ∀ j, ∑ i, γ i j = q j)
    (α : A → ℝ) (β : B → ℝ) (hdual : ∀ i j, α i + β j ≤ c i j) :
    (∑ i, p i * α i) + ∑ j, q j * β j ≤ ∑ i, ∑ j, γ i j * c i j := by
  calc
    _ = (∑ i, (∑ j, γ i j) * α i) + ∑ j, (∑ i, γ i j) * β j := by
      simp only [hrow,hcol]
    _ = ∑ i, ∑ j, γ i j * (α i + β j) := by
      simp_rw [Finset.sum_mul,mul_add,Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun j i => γ i j * β j)]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (hdual i j) (hγ i j)))

/-- A finite transport cost bound is attained by a coupling matrix if and only if it bounds
every feasible dual objective. -/
theorem exists_coupling_matrix_cost_le_iff
    {A B : Type*} [Fintype A] [Fintype B]
    (p : A → ℝ) (q : B → ℝ) (c : A → B → ℝ) (C : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1) :
    (∃ γ : A → B → ℝ, (∀ i j, 0 ≤ γ i j) ∧
      (∀ i, ∑ j, γ i j = p i) ∧ (∀ j, ∑ i, γ i j = q j) ∧
      (∑ i, ∑ j, γ i j * c i j) ≤ C) ↔
    (∀ (α : A → ℝ) (β : B → ℝ), (∀ i j, α i + β j ≤ c i j) →
      (∑ i, p i * α i) + ∑ j, q j * β j ≤ C) := by
  constructor
  · rintro ⟨γ,hγ,hr,hc,hC⟩ α β hab
    exact (dual_objective_le_cost p q c γ hγ hr hc α β hab).trans hC
  · intro hdual
    by_contra! hnone
    have hc : ∀ γ : A → B → ℝ, (∀ i j, 0 ≤ γ i j) →
        (∀ i, ∑ j, γ i j = p i) → (∀ j, ∑ i, γ i j = q j) →
        C < ∑ i, ∑ j, γ i j * c i j := by
      intro γ hγ hr hc
      exact hnone γ hγ hr hc
    obtain ⟨α,β,hfeas,hgt⟩ := exists_dual_potentials_of_forall_cost_gt p q c C hp hq hp1 hq1 hc
    exact (not_lt_of_ge (hdual α β hfeas)) hgt
end FiniteTransport
