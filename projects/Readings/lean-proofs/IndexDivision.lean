/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Piecewise

/-! # Dividing a field that vanishes at the start by a matrix of Jacobi fields

In the proof of the index lemma by a square (Riemannian Geometry, Foundations, lesson *The index
lemma and conjugate points*,
ricciflow.org/threetheorems/riemannian-geometry/foundations/index-form/;
compare Hicks, *Notes on Differential Geometry*, §10.2), a field `V` along a geodesic with
`V(a) = 0` is written as `V = Φ f`. Here, in a parallel frame, `Φ(t) : E → E` is the linear map
whose columns are the Jacobi fields `J_i` with `J_i(a) = 0`, `J_i'(a) = e_i`. Thus
`Φ(a) = 0`, `Φ'(a) = id`, and `Φ(t)` is invertible for `t ∈ (a,b]` when there is no point
conjugate to `a` on `(a,b]`. For `t > a` one must take `f(t) = Φ(t)⁻¹ V(t)`; the question is the
behavior at `t = a`, where `Φ(a) = 0` is not invertible.

**Result** (`exists_continuousOn_apply_eq`). Let `E` be a real Banach space (for example a finite
dimensional inner product space), let `Φ` be continuous on `[a,b]` with `Φ(a) = 0`, right
derivative `Φ'(a) = id`, and `Φ(t)` invertible for `a < t ≤ b`. Let `V` be continuous on `[a,b]`
with `V(a) = 0` and right derivative `v = V'(a)`. Then there is `f`, continuous on `[a,b]`, with
`f(a) = V'(a)` and `Φ(t) f(t) = V(t)` for all `t ∈ [a,b]`.

**Proof.** For `t > a` write `Φ(t) = (t - a) Q(t)` and `V(t) = (t - a) q(t)`, where
`Q(t) = (Φ(t) - Φ(a))/(t - a)` and `q(t) = (V(t) - V(a))/(t - a)` are difference quotients; this
uses `Φ(a) = 0` and `V(a) = 0`. The scalar `t - a` cancels, so `f(t) = Q(t)⁻¹ q(t)`
(`inverse_apply_eq_inverse_smul_apply`). As `t → a⁺`, `Q(t) → id` and `q(t) → V'(a)` by the two
derivative hypotheses. Inversion is continuous at the invertible map `id`, so `Q(t)⁻¹ → id` and
`f(t) → V'(a)`. At `t > a` continuity of `f = Φ⁻¹ V` follows from continuity of `Φ`, `V` and of
inversion at the invertible map `Φ(t)`.

The normalization `Φ'(a) = id` is what makes the limit exist: for `Φ(t) = (t - a)² id` and
`V(t) = t - a` the quotient is `1/(t - a)`, which is unbounded (see the checks file).

**Scope.** This file proves continuity of `f` up to `a`, not differentiability. The index lemma
needs `f` to be `C¹` on `[a,b]`; at `a` that requires more regularity (for example `Φ` and `V`
twice differentiable at `a`, which gives `f'(a) = (V''(a) - Φ''(a) V'(a))/2`), and is not proved
here.
-/

namespace RicciFlow.Geometry.Comparison.IndexDivision

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Rescaling the inverse.** If `L : E → E` is an invertible continuous linear map and
`c ≠ 0` is a real scalar, then `L⁻¹ w = (c L)⁻¹ (c w)`. Here `Ring.inverse` is the inverse in the
ring of continuous linear maps (it is `0` at non-invertible maps, a case excluded by `hL`). The
hypothesis `hc` makes `c L` invertible. Used with `c = (t - a)⁻¹` to pass from `Φ(t)⁻¹ V(t)` to a
quotient of difference quotients. -/
theorem inverse_apply_eq_inverse_smul_apply {L : E →L[ℝ] E} (hL : IsUnit L) {c : ℝ} (hc : c ≠ 0)
    (w : E) : Ring.inverse L w = Ring.inverse (c • L) (c • w) := by
  have hcL : IsUnit (c • L) := by
    have h1 : IsUnit (c • (1 : E →L[ℝ] E)) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (isUnit_iff_ne_zero.2 hc).map (algebraMap ℝ (E →L[ℝ] E))
    simpa [smul_one_mul] using h1.mul hL
  have hw : w = L (Ring.inverse L w) := by
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel L hL, one_apply_eq_self]
  conv_rhs => rw [hw, ← smul_apply, ← mul_apply_eq_comp,
    Ring.inverse_mul_cancel _ hcL, one_apply_eq_self]

/-- **Division by a Jacobi matrix that vanishes at the start.** Let `E` be a real Banach space,
`Φ : ℝ → (E →L[ℝ] E)` and `V : ℝ → E`. Assume

* `hΦa : Φ(a) = 0` and `hΦ`: `Φ` has derivative `id` at `a` within `[a,b]` (a right derivative);
* `hΦc`: `Φ` is continuous on `[a,b]`, and `hΦu`: `Φ(t)` is invertible for `a < t ≤ b`;
* `hVa : V(a) = 0`, `hV`: `V` has right derivative `v` at `a` within `[a,b]`, and
  `hVc`: `V` is continuous on `[a,b]`.

Then some `f : ℝ → E` is continuous on `[a,b]`, has `f(a) = v = V'(a)`, and satisfies
`Φ(t) (f(t)) = V(t)` on `[a,b]`. For `t > a` necessarily `f(t) = Φ(t)⁻¹ V(t)`, by `hΦu`.

`hΦa`, `hVa`, `hΦ` and `hV` give the limit `f(t) → v` as `t → a⁺`; `hΦc`, `hVc` and `hΦu` give
continuity at points `t > a`. If `b ≤ a` the statement is trivial. -/
theorem exists_continuousOn_apply_eq [CompleteSpace E] {a b : ℝ} {Φ : ℝ → E →L[ℝ] E}
    {V : ℝ → E} {v : E} (hΦa : Φ a = 0)
    (hΦ : HasDerivWithinAt Φ (ContinuousLinearMap.id ℝ E) (Icc a b) a)
    (hΦc : ContinuousOn Φ (Icc a b)) (hΦu : ∀ t ∈ Ioc a b, IsUnit (Φ t))
    (hVa : V a = 0) (hV : HasDerivWithinAt V v (Icc a b) a) (hVc : ContinuousOn V (Icc a b)) :
    ∃ f : ℝ → E, ContinuousOn f (Icc a b) ∧ f a = v ∧ ∀ t ∈ Icc a b, Φ t (f t) = V t := by
  classical
  set g : ℝ → E := fun t => Ring.inverse (Φ t) (V t) with hg
  refine ⟨Function.update g a v, ?_, by simp, ?_⟩
  · intro t ht
    rcases eq_or_ne t a with rfl | hta
    · rw [continuousWithinAt_update_same]
      have h1 := hasDerivWithinAt_iff_tendsto_slope.1 hΦ
      have h2 := hasDerivWithinAt_iff_tendsto_slope.1 hV
      have hid : ContinuousLinearMap.id ℝ E = ((1 : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) := rfl
      rw [hid] at h1
      have h3 := (NormedRing.inverse_continuousAt (1 : (E →L[ℝ] E)ˣ)).tendsto.comp h1
      rw [Ring.inverse_unit, inv_one] at h3
      have h4 := ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.tendsto
        (((1 : (E →L[ℝ] E)ˣ) : E →L[ℝ] E), v)).comp (h3.prodMk_nhds h2)
      simp only [Units.val_one, Function.comp_def] at h4
      refine h4.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hst : s ≠ t := hs.2
      have hu : IsUnit (Φ s) := hΦu s ⟨lt_of_le_of_ne hs.1.1 (Ne.symm hst), hs.1.2⟩
      simp only [slope_def_module, hΦa, hVa, sub_zero, hg]
      exact (inverse_apply_eq_inverse_smul_apply hu
        (inv_ne_zero (sub_ne_zero.2 hst)) (V s)).symm
    · have hlt : a < t := lt_of_le_of_ne ht.1 (Ne.symm hta)
      have hu := hΦu t ⟨hlt, ht.2⟩
      have hgc : ContinuousWithinAt g (Icc a b) t := by
        have hinv : ContinuousAt Ring.inverse (Φ t) := by
          simpa [hu.unit_spec] using NormedRing.inverse_continuousAt hu.unit
        exact (hinv.comp_continuousWithinAt (hΦc t ht)).clm_apply (hVc t ht)
      refine hgc.congr_of_eventuallyEq ?_ (Function.update_of_ne hta _ _)
      exact eventually_nhdsWithin_of_eventually_nhds
        ((eventually_ne_nhds hta).mono fun s hs => Function.update_of_ne hs _ _)
  · intro t ht
    rcases eq_or_ne t a with rfl | hta
    · simp [hΦa, hVa]
    · rw [Function.update_of_ne hta]
      have hu := hΦu t ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), ht.2⟩
      change (Φ t * Ring.inverse (Φ t)) (V t) = V t
      rw [Ring.mul_inverse_cancel _ hu, one_apply_eq_self]

end RicciFlow.Geometry.Comparison.IndexDivision
