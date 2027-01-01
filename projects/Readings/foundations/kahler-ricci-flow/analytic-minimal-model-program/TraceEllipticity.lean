/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.TraceOnCore
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Card

/-! # Two-sided bounds from the trace and determinant

Use the eigenvalues of the solution metric relative to the fixed
metric. Their reciprocals are the squared singular values used in
the trace estimate.
-/

namespace Real

variable {ι : Type*} [Fintype ι] {g t : ι → ℝ} {M J : ℝ}

/-- Bound a single eigenvalue from above by multiplying the determinant
by the other reciprocal eigenvalues. The omitted product is one in
complex dimension one. -/
theorem eigenvalue_of_trace_det (ht : ∀ i, 0 < t i) (hg : ∀ i, 0 < g i)
    (inv : ∀ i, g i * t i = 1) (tr : ∑ i, t i ≤ M) (det : ∏ i, g i ≤ J) (i : ι) :
    1 / M ≤ g i ∧ g i ≤ J * M ^ (Fintype.card ι - 1) := by
  classical
  have each (j : ι) : t j ≤ M :=
    (Finset.single_le_sum (f := t) (fun k _ => (ht k).le) (Finset.mem_univ j)).trans tr
  constructor
  · rw [div_le_iff₀ ((ht i).trans_le (each i)), ← inv i]
    exact mul_le_mul_of_nonneg_left (each i) (hg i).le
  · let s := Finset.univ.erase i
    have hprod : (∏ j ∈ s, g j) * ∏ j ∈ s, t j = 1 := by
      rw [← Finset.prod_mul_distrib]
      simp [inv]
    have bound : ∏ j ∈ s, t j ≤ M ^ (Fintype.card ι - 1) := by
      have le : ∏ j ∈ s, t j ≤ ∏ _j ∈ s, M :=
        Finset.prod_le_prod₀ (fun k _ => (ht k).le) (fun k _ => each k)
      simpa [s, Finset.card_erase_of_mem] using le
    calc
      g i = (∏ j, g j) * ∏ j ∈ s, t j := by
        rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i), mul_assoc]
        change g i = g i * ((∏ j ∈ s, g j) * ∏ j ∈ s, t j)
        rw [hprod, mul_one]
      _ ≤ _ := mul_le_mul det bound (Finset.prod_nonneg fun j _ => (ht j).le)
        ((Finset.prod_nonneg fun j _ => (hg j).le).trans det)

/-- The explicit trace bound used in the core estimate. -/
noncomputable def coreTraceBound (L K N V D F U : ℝ) : ℝ :=
  (L + K * N) * exp (V + D + K * (F + 2 * U))

variable {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {w : X → H} {P ℓ u : X → ℝ} {L C B K c N U V D F : ℝ}

open Filter

/-- Two-sided eigenvalue control at any regular point with the stated
lower bounds on the logarithms and an upper determinant bound. -/
theorem ellipticity_on_core (hK : 0 < K) (margin : C + B + 1 ≤ K * c)
    (hw : ∀ y, w y ≠ 0) (hs : Continuous (fun y => ‖w y‖ ^ 2))
    (finite : BddAbove (Set.range fun y => ‖w y‖ ^ 2))
    (cp : Continuous P) (cl : Continuous ℓ) (cu : Continuous u)
    (pole : Tendsto ℓ (cocompact X) atBot)
    (upper : ∀ y, P y ≤ V) (nonpos : ∀ y, ℓ y ≤ 0) (bound : ∀ y, |u y| ≤ U)
    (frame : ∀ y, HasTraceFrame ι w (fun z => P z + K * (ℓ z - u z)) L C B K c N y)
    (x : X) (lp : -D ≤ P x) (ll : -F ≤ ℓ x)
    (hg : ∀ i, 0 < g i) (inv : ∀ i, g i * (frame x).weight i ^ 2 = 1)
    (det : ∏ i, g i ≤ J) (i : ι) :
    1 / coreTraceBound L K N V D F U ≤ g i ∧
      g i ≤ J * coreTraceBound L K N V D F U ^ (Fintype.card ι - 1) := by
  have tr := trace_on_core hK margin hw hs finite cp cl cu pole upper nonpos bound frame x lp ll
  exact eigenvalue_of_trace_det (t := fun k => (frame x).weight k ^ 2)
    (fun k => (sq_nonneg _).lt_of_ne fun e => by
      have z := inv k
      rw [← e, mul_zero] at z
      exact zero_ne_one z)
    hg inv ((frame x).total.le.trans tr) det i

end Real
