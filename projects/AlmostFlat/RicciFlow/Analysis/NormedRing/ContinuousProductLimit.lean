/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.NormedRing.OrderedProductLimit
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Actual uniformly invertible limits of continuous ordered products

Small factors are proved invertible by the Banach algebra geometric series.
The initial continuous function need only be invertible pointwise; continuity
of its inverse and invertibility of every subsequent product are constructed.
The limiting unit is in the ring of continuous functions, so both its value
and its actual inverse are globally continuous. Empty compact domains and
normed rings whose identity is not normalized are included.
-/

noncomputable section
open Filter
open scoped Topology
namespace ContinuousMap
variable {X R : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedRing R] [CompleteSpace R]

/-- Pointwise summable bounds on the actual left changes of continuous
products produce a continuous invertible limit and uniform convergence of
the products and their actual inverses. No inverse functions are input. -/
theorem exists_unit_limit_of_summable_left_changes
    (u F : ℕ → C(X, R)) (hF : ∀ n, F (n + 1) = u n * F n)
    (hzero : ∀ x, IsUnit (F 0 x)) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 ≤ δ n) (hsmall : ∀ n, δ n ≤ 1 / 2)
    (hbound : ∀ n x, ‖u n x - 1‖ ≤ δ n) (hsum : Summable δ) :
    ∃ z : C(X, R)ˣ,
      TendstoUniformly (fun n x => F n x) (z : C(X, R)) atTop ∧
      TendstoUniformly (fun n x => Ring.inverse (F n x)) (↑z⁻¹ : C(X, R)) atTop ∧
      ∀ n, ‖F n - z‖ ≤
        (Real.exp (∑' i, δ i) * ‖F 0‖) * ∑' k, δ (n + k) := by
  have hub (n) : ‖u n - 1‖ ≤ δ n :=
    ((u n - 1).norm_le (hδ n)).mpr (hbound n)
  have hu (n) : IsUnit (u n) := by
    have hn : ‖1 - u n‖ < 1 := by
      rw [norm_sub_rev]
      exact (hub n).trans_lt ((hsmall n).trans_lt (by norm_num))
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hn
  have hFu (n) : IsUnit (F n) := by
    induction n with
    | zero => exact (F 0).isUnit_iff_forall_isUnit.mpr hzero
    | succ n ih => rw [hF]; exact (hu n).mul ih
  let U (n) : C(X, R)ˣ := (hu n).unit
  let A (n) : C(X, R)ˣ := (hFu n).unit
  have hU (n) : (U n : C(X, R)) = u n := (hu n).unit_spec
  have hA (n) : (A n : C(X, R)) = F n := (hFu n).unit_spec
  have hprod (n) : A (n + 1) = U n * A n := by
    apply Units.ext
    simpa only [Units.val_mul, hU, hA] using hF n
  have huSum : Summable fun n => ‖(U n : C(X, R)) - 1‖ := by
    simp only [hU]
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hub hsum
  obtain ⟨z, hz, hzi, _, _, htail⟩ :=
    Units.exists_unit_limit_of_summable_left_changes U A hprod
      (fun n => by rw [hU]; exact (hub n).trans (hsmall n)) huSum
  have hinv (n) (x : X) : Ring.inverse (F n x) = (↑(A n)⁻¹ : C(X, R)) x := by
    let a : Rˣ := ContinuousMap.unitsLift.symm (A n) x
    have ha : (a : R) = F n x := congrArg (fun f : C(X, R) => f x) (hA n)
    rw [← ha, Ring.inverse_unit]
    rfl
  refine ⟨z, ?_, ?_, ?_⟩
  · exact tendsto_iff_tendstoUniformly.mp (by simpa only [hA] using hz)
  · simpa only [hinv] using tendsto_iff_tendstoUniformly.mp hzi
  · intro n
    have htotal : (∑' i, ‖(U i : C(X, R)) - 1‖) ≤ ∑' i, δ i :=
      huSum.tsum_le_tsum (fun i => by rw [hU]; exact hub i) hsum
    have htailSum : (∑' k, ‖(U (n + k) : C(X, R)) - 1‖) ≤ ∑' k, δ (n + k) := by
      apply Summable.tsum_le_tsum
      · intro k; rw [hU]; exact hub _
      · simpa only [Nat.add_comm] using (summable_nat_add_iff n).mpr huSum
      · simpa only [Nat.add_comm] using (summable_nat_add_iff n).mpr hsum
    have hb := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htotal) (norm_nonneg (F 0))
    have ht := htail n
    simp only [hA] at ht
    exact ht.trans (mul_le_mul hb htailSum
      (tsum_nonneg fun _ => norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))

end ContinuousMap
