/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Three elementary tools for the time independence of slice transitions

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
journal Theorem 9.12, Claim 9.12.1. The last step of the claim shows that the slice transitions
`χ_t` of two regular charts do not depend on `t`. These general lemmas carry the elementary
parts of that step.

## Main results

- `eq_zero_of_norm_hasDerivAt_le_mul_norm`: **Grönwall with a continuous start.** A function on
  `[a, b)`, continuous there, differentiable on `(a, b)` with `‖f'‖ ≤ K ‖f‖`, and vanishing at
  `a`, vanishes on `[a, b)`. No derivative at `a` is needed. This replaces Bamler's computation
  of `∂_t χ_t`, whose existence is not known (the curve `t ↦ χ_t(x)` is only continuous).
- `eq_of_forall_right_locally_const`: **from one-sided local constancy to constancy.** A
  continuous map on an interval into a Hausdorff space that is constant on a right
  neighbourhood of every point is constant (real induction).
- `norm_sub_le_two_mul_norm_sum`: **a uniform lower Lipschitz bound.** If `n` real functions on a
  convex set of `ℝⁿ` have differentials within `1 / (2n)` of the coordinate functionals, then the
  map they form is `2`-anti-Lipschitz.
-/

open Set Filter Topology

noncomputable section

namespace RicciFlow.Analysis

section Gronwall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Grönwall with a continuous start.** Let `f` be continuous on `[a, b)`, differentiable on
`(a, b)` with `‖f' x‖ ≤ K ‖f x‖`, and `f a = 0`. Then `f = 0` on `[a, b)`. No derivative at `a`
is assumed: Grönwall's inequality is applied on `[a', x]` for `a < a' < x` and `a' → a`. -/
theorem eq_zero_of_norm_hasDerivAt_le_mul_norm {f f' : ℝ → E} {a b K : ℝ}
    (hf : ContinuousOn f (Ico a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Ioo a b, ‖f' x‖ ≤ K * ‖f x‖) (ha : f a = 0) :
    ∀ x ∈ Ico a b, f x = 0 := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hax | hax
  · rw [← hax, ha]
  -- for every `a' ∈ (a, x)`, `‖f x‖ ≤ ‖f a'‖ exp (K (x - a'))`
  have hgr : ∀ a' ∈ Ioo a x, ‖f x‖ ≤ ‖f a'‖ * Real.exp (K * (x - a')) := by
    intro a' ha'
    have hsub : Icc a' x ⊆ Ico a b := fun y hy => ⟨ha'.1.le.trans hy.1, hy.2.trans_lt hx.2⟩
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (δ := ‖f a'‖)
      (K := K) (ε := 0) (a := a') (b := x) (hf.mono hsub)
      (fun y hy => (hderiv y ⟨ha'.1.trans_le hy.1, hy.2.trans hx.2⟩).hasDerivWithinAt)
      le_rfl (fun y hy => by
        rw [add_zero]
        exact hbound y ⟨ha'.1.trans_le hy.1, hy.2.trans hx.2⟩) x ⟨ha'.2.le, le_rfl⟩
    rwa [gronwallBound_ε0] at h
  -- let `a' → a⁺`
  have hlim : Tendsto (fun a' => ‖f a'‖ * Real.exp (K * (x - a'))) (𝓝[>] a)
      (𝓝 (‖f a‖ * Real.exp (K * (x - a)))) := by
    have hc : ContinuousWithinAt f (Ico a b) a := hf a ⟨le_rfl, hx.1.trans_lt hx.2⟩
    have hc' : Tendsto f (𝓝[>] a) (𝓝 (f a)) := by
      exact hc.tendsto.mono_left (nhdsWithin_le_of_mem (Ico_mem_nhdsGT (hx.1.trans_lt hx.2)))
    refine (hc'.norm.mul ?_)
    exact ((continuous_const.mul (continuous_const.sub continuous_id)).rexp.tendsto a).mono_left
      nhdsWithin_le_nhds
  have hle : ‖f x‖ ≤ ‖f a‖ * Real.exp (K * (x - a)) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hax] with a' ha' using hgr a' ha'
  rw [ha, norm_zero, zero_mul] at hle
  exact norm_le_zero_iff.1 hle

end Gronwall

section Constancy

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **One-sided local constancy implies constancy** (real induction). Let `f` be continuous on
an interval `J` and constant on a right neighbourhood (within `J`) of every point of `J`. Then
`f` is constant on `J`. -/
theorem eq_of_forall_right_locally_const {J : Set ℝ} (hJ : J.OrdConnected) {f : ℝ → X}
    (hf : ContinuousOn f J)
    (hloc : ∀ s ∈ J, ∃ δ > 0, ∀ r ∈ J, s ≤ r → r < s + δ → f r = f s) :
    ∀ s ∈ J, ∀ r ∈ J, f r = f s := by
  -- the case `s ≤ r`
  have key : ∀ s ∈ J, ∀ r ∈ J, s ≤ r → f r = f s := by
    intro s hs r hr hsr
    set S : Set ℝ := {x | f x = f s} with hS
    have hIcc : Icc s r ⊆ J := hJ.out hs hr
    have hcl : IsClosed (S ∩ Icc s r) := by
      have h := (hf.mono hIcc).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_singleton (x := f s))
      rwa [inter_comm] at h
    have hsub := hcl.Icc_subset_of_forall_mem_nhdsWithin (show s ∈ S from rfl) ?_
    · exact hsub ⟨hsr, le_rfl⟩
    rintro x ⟨hxS, hxs, hxr⟩
    obtain ⟨δ, hδ, hδloc⟩ := hloc x (hIcc ⟨hxs, hxr.le⟩)
    have hmem : Ioo x (min (x + δ) r) ∈ 𝓝[>] x :=
      Ioo_mem_nhdsGT (lt_min (by linarith) hxr)
    refine mem_of_superset hmem fun y hy => ?_
    have hyJ : y ∈ J := hIcc ⟨hxs.trans hy.1.le, hy.2.le.trans (min_le_right _ _)⟩
    change f y = f s
    rw [hδloc y hyJ hy.1.le (hy.2.trans_le (min_le_left _ _))]
    exact hxS
  intro s hs r hr
  rcases le_total s r with hsr | hrs
  · exact key s hs r hr hsr
  · exact (key r hr s hs hrs).symm

end Constancy

section AntiLipschitz

variable {n : ℕ}

/-- **A uniform lower Lipschitz bound.** Let `w i` (`i < n`) be real functions on a convex set
`S ⊆ ℝⁿ` whose differentials `D i y` lie within `κ` of the coordinate functionals, with
`n κ ≤ 1/2`. Then the map `y ↦ (w i y)_i` is `2`-anti-Lipschitz on `S`. -/
theorem norm_sub_le_two_mul_norm_sum {w : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin n) → StrongDual ℝ (EuclideanSpace ℝ (Fin n))}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Convex ℝ S) {κ : ℝ}
    (hderiv : ∀ i, ∀ y ∈ S, HasFDerivAt (w i) (D i y) y)
    (hclose : ∀ i, ∀ y ∈ S, ‖D i y - EuclideanSpace.proj i‖ ≤ κ) (hκ : n * κ ≤ 1 / 2)
    {y y' : EuclideanSpace ℝ (Fin n)} (hy : y ∈ S) (hy' : y' ∈ S) :
    ‖y - y'‖ ≤ 2 * ‖∑ i, (w i y - w i y') • EuclideanSpace.single i (1 : ℝ)‖ := by
  -- each component is within `κ ‖y - y'‖` of the coordinate difference
  have hcomp : ∀ i, |w i y - w i y' - (y - y') i| ≤ κ * ‖y - y'‖ := by
    intro i
    have h := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := w i) (f' := D i)
      (φ := EuclideanSpace.proj i) (fun z hz => (hderiv i z hz).hasFDerivWithinAt)
      (hclose i) hy' hy
    simpa [Real.norm_eq_abs] using h
  have hexp : y - y' = ∑ i, (y - y') i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  set v := ∑ i, (w i y - w i y') • EuclideanSpace.single i (1 : ℝ) with hv
  have hdiff : ‖v - (y - y')‖ ≤ n * κ * ‖y - y'‖ := by
    have heq : v - (y - y') =
        ∑ i, (w i y - w i y' - (y - y') i) • EuclideanSpace.single i (1 : ℝ) := by
      conv_lhs => rw [hexp]
      rw [hv, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [sub_smul]
    rw [heq]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖(w i y - w i y' - (y - y') i) • EuclideanSpace.single i (1 : ℝ)‖
        ≤ ∑ _i : Fin n, κ * ‖y - y'‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
          exact hcomp i
      _ = n * κ * ‖y - y'‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have htri : ‖y - y'‖ ≤ ‖v‖ + ‖v - (y - y')‖ := by
    have := norm_sub_le v (v - (y - y'))
    rwa [sub_sub_cancel] at this
  nlinarith [norm_nonneg (y - y')]

end AntiLipschitz

end RicciFlow.Analysis

end
