/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Closed convex relations and mixed Hilbert limits

A closed convex relation is preserved when its first component converges
strongly and its Hilbert-space second component converges against every inner
product test. Separation and Riesz representation prove this directly, with
no separability assumption. Squared norms obey the corresponding limit bound.
-/

noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace Convex
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem mem_of_strong_weak_limit {C : Set (E × F)} (hC : Convex ℝ C) (hc : IsClosed C)
    {u : ℕ → E} {v : ℕ → F} {x : E} {y : F}
    (hmem : ∀ n, (u n, v n) ∈ C) (hu : Tendsto u atTop (𝓝 x))
    (hv : ∀ z, Tendsto (fun n => inner ℝ (v n) z) atTop (𝓝 (inner ℝ y z))) :
    (x, y) ∈ C := by
  by_contra hnot
  obtain ⟨l, c, hl, hlt⟩ := geometric_hahn_banach_closed_point hC hc hnot
  let l₂ : F →L[ℝ] ℝ := l.comp (ContinuousLinearMap.inr ℝ E F)
  let z : F := (InnerProductSpace.toDual ℝ F).symm l₂
  have hright : Tendsto (fun n => l (0, v n)) atTop (𝓝 (l (0, y))) := by
    have he (w : F) : inner ℝ w z = l (0, w) := by
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    simpa only [he] using hv z
  have hleft : Tendsto (fun n => l (u n, 0)) atTop (𝓝 (l (x, 0))) :=
    (l.continuous.tendsto (x, 0)).comp (hu.prodMk_nhds tendsto_const_nhds)
  have he (a : E) (b : F) : l (a, 0) + l (0, b) = l (a, b) := by
    rw [← map_add]
    simp
  have hlim : Tendsto (fun n => l (u n, v n)) atTop (𝓝 (l (x, y))) := by
    simpa only [he] using hleft.add hright
  exact hlt.not_ge (le_of_tendsto hlim (Eventually.of_forall fun n => (hl _ (hmem n)).le))
end Convex

namespace InnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem norm_sq_le_of_weak_limit {v : ℕ → F} {y : F} {L : ℝ}
    (hv : ∀ z, Tendsto (fun n => inner ℝ (v n) z) atTop (𝓝 (inner ℝ y z)))
    (hL : Tendsto (fun n => ‖v n‖ ^ 2) atTop (𝓝 L)) : ‖y‖ ^ 2 ≤ L := by
  have hL0 : 0 ≤ L := ge_of_tendsto hL (Eventually.of_forall fun n => sq_nonneg ‖v n‖)
  have hleft := (hv y).pow 2
  have hright := hL.mul_const (‖y‖ ^ 2)
  have hineq (n : ℕ) : (inner ℝ (v n) y) ^ 2 ≤ ‖v n‖ ^ 2 * ‖y‖ ^ 2 := by
    simpa only [← pow_two, real_inner_self_eq_norm_sq] using
      real_inner_mul_inner_self_le (v n) y
  have h := le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall hineq)
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [sq_nonneg ‖y‖]
theorem tendsto_of_weak_of_norm_sq {v : ℕ → F} {y : F}
    (hv : ∀ z, Tendsto (fun n => inner ℝ (v n) z) atTop (𝓝 (inner ℝ y z)))
    (hn : Tendsto (fun n => ‖v n‖ ^ 2) atTop (𝓝 (‖y‖ ^ 2))) :
    Tendsto v atTop (𝓝 y) := by
  have hs : Tendsto (fun n => ‖v n - y‖ ^ 2) atTop (𝓝 0) := by
    have h := (hn.sub ((hv y).const_mul 2)).add
      (tendsto_const_nhds (x := ‖y‖ ^ 2))
    simp only [real_inner_self_eq_norm_sq] at h
    have he : ‖y‖ ^ 2 - 2 * ‖y‖ ^ 2 + ‖y‖ ^ 2 = 0 := by ring
    rw [he] at h
    convert h using 1
    funext n
    rw [norm_sub_sq_real]
  have hnorm := Real.continuous_sqrt.tendsto 0 |>.comp hs
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero,
    dist_eq_norm] using hnorm
end InnerProductSpace
