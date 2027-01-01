import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Spectral cutoff bounds for subspaces with a weighted coefficient estimate -/
noncomputable section
open scoped RealInnerProductSpace

namespace HilbertBasis
variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem eq_zero_of_weighted_bound (b : HilbertBasis ι ℝ V)
    (w : ι → ℝ) (C T : ℝ) (hC : 0 ≤ C) (hCT : C < T) (u : V)
    (hs : Summable (fun i => (w i) ^ 2 * (b.repr u i) ^ 2))
    (hb : (∑' i, (w i) ^ 2 * (b.repr u i) ^ 2) ≤ C ^ 2 * ‖u‖ ^ 2)
    (hz : ∀ i, w i < T → b.repr u i = 0) : u = 0 := by
  have hs0 : Summable (fun i => (b.repr u i) ^ 2) := by
    simpa only [b.repr_apply_apply, pow_two, real_inner_comm] using
      b.summable_inner_mul_inner u u
  have hn : (∑' i, (b.repr u i) ^ 2) = ‖u‖ ^ 2 := by
    simpa only [b.repr_apply_apply, pow_two, real_inner_comm,
      real_inner_self_eq_norm_sq] using b.tsum_inner_mul_inner u u
  have ht : 0 ≤ T := hC.trans hCT.le
  have hlower : T ^ 2 * ‖u‖ ^ 2 ≤ ∑' i, (w i) ^ 2 * (b.repr u i) ^ 2 := by
    rw [← hn, ← tsum_mul_left]
    apply Summable.tsum_le_tsum _ (hs0.mul_left (T ^ 2)) hs
    intro i
    by_cases hi : w i < T
    · simp only [hz i hi, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht (not_lt.mp hi) 2) (sq_nonneg _)
  have hsq : C ^ 2 < T ^ 2 := (sq_lt_sq₀ hC ht).mpr hCT
  have hzero : ‖u‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖u‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)

/-- A cutoff above a uniform weighted norm bound separates every vector in the
subspace. The bound is required on all vectors, not only a chosen family. -/
theorem restrict_repr_injective_of_weighted_bound (b : HilbertBasis ι ℝ V)
    (S : Submodule ℝ V) (w : ι → ℝ) (C T : ℝ) (hC : 0 ≤ C) (hCT : C < T)
    (hs : ∀ u : S, Summable (fun i => (w i) ^ 2 * (b.repr (u : V) i) ^ 2))
    (hb : ∀ u : S, (∑' i, (w i) ^ 2 * (b.repr (u : V) i) ^ 2) ≤
      C ^ 2 * ‖(u : V)‖ ^ 2) :
    Function.Injective (fun u : S => fun i : {i // w i < T} => b.repr (u : V) i) := by
  intro u v huv
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply eq_zero_of_weighted_bound b w C T hC hCT ((u - v : S) : V) (hs _) (hb _)
  intro i hi
  have he := congrFun huv ⟨i, hi⟩
  change b.repr ((u : V) - (v : V)) i = 0
  simpa only [map_sub, lp.coeFn_sub, Pi.sub_apply] using sub_eq_zero.mpr he


private def restrictedRepr (b : HilbertBasis ι ℝ V) (S : Submodule ℝ V)
    (w : ι → ℝ) (T : ℝ) : S →ₗ[ℝ] ({i // w i < T} → ℝ) :=
    { toFun := fun u i => b.repr (u : V) i
      map_add' := by
        intro u v
        ext i
        change b.repr ((u : V) + (v : V)) i = b.repr (u : V) i + b.repr (v : V) i
        simp only [map_add, lp.coeFn_add, Pi.add_apply]
      map_smul' := by
        intro c u
        ext i
        change b.repr (c • (u : V)) i = c • b.repr (u : V) i
        simp only [map_smul, lp.coeFn_smul, Pi.smul_apply] }

/-- A finite spectral cutoff and uniform weighted estimate force the entire
subspace to be finite-dimensional. -/
theorem finiteDimensional_of_weighted_bound (b : HilbertBasis ι ℝ V)
    (S : Submodule ℝ V) (w : ι → ℝ) (C T : ℝ) (hC : 0 ≤ C) (hCT : C < T)
    (hfinite : {i | w i < T}.Finite)
    (hs : ∀ u : S, Summable (fun i => (w i) ^ 2 * (b.repr (u : V) i) ^ 2))
    (hb : ∀ u : S, (∑' i, (w i) ^ 2 * (b.repr (u : V) i) ^ 2) ≤
      C ^ 2 * ‖(u : V)‖ ^ 2) : FiniteDimensional ℝ S := by
  let : Fintype {i // w i < T} := hfinite.fintype
  exact FiniteDimensional.of_injective (restrictedRepr b S w T)
    (b.restrict_repr_injective_of_weighted_bound S w C T hC hCT hs hb)

/-- A uniform weighted coefficient estimate bounds the dimension by the number
of modes below any strictly larger cutoff. -/
theorem finrank_le_card_of_weighted_bound (b : HilbertBasis ι ℝ V)
    (S : Submodule ℝ V) (w : ι → ℝ) (C T : ℝ) (hC : 0 ≤ C) (hCT : C < T)
    (hfinite : {i | w i < T}.Finite)
    (hs : ∀ u : S, Summable (fun i => (w i) ^ 2 * (b.repr (u : V) i) ^ 2))
    (hb : ∀ u : S, (∑' i, (w i) ^ 2 * (b.repr (u : V) i) ^ 2) ≤
      C ^ 2 * ‖(u : V)‖ ^ 2) :
    Module.finrank ℝ S ≤ Nat.card {i // w i < T} := by
  let : Fintype {i // w i < T} := hfinite.fintype
  let L := restrictedRepr b S w T
  have hi : Function.Injective L :=
    b.restrict_repr_injective_of_weighted_bound S w C T hC hCT hs hb
  simpa only [Module.finrank_pi, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, Nat.card_eq_fintype_card] using
    LinearMap.finrank_le_finrank_of_injective hi

end HilbertBasis
