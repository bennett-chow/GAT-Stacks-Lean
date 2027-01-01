/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Comparison.WronskianPairing
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The index lemma by a square

Along a geodesic, in a parallel orthonormal frame, a vector field becomes a curve in a fixed real
inner product space `E`. Put `C(t)U = R(U,T)T`; every `C(t)` is symmetric. The index form on
`[a,b]` is `I(V,W) = ∫_a^b (⟨V', W'⟩ - ⟨C V, W⟩) dt`
(`RicciFlow.Geometry.Comparison.WronskianPairing.indexForm`).

**Fundamental solution.** Let `Φ : ℝ → (E →L[ℝ] E)` solve the operator Jacobi equation
`Φ'' = -C Φ` on `[a,b]` with `Φ(a) = 0`. For each `x`, `t ↦ Φ(t)x` is a Jacobi field vanishing
at `a`. If also `Φ'(a) = id`, these are all such Jacobi fields, and the absence of conjugate points
to `a` on `(a,b]` says exactly that `Φ(t)` is injective for `t ∈ (a,b]`.

**The square.** Let `V = Φ f` with `f` a `C¹` curve and `V(b) = 0` (`V(a) = 0` is automatic).
Then `V' = Φ' f + Φ f'` and

  `|V'|² - ⟨C V, V⟩ = d/dt ⟨Φ' f, Φ f⟩ + |Φ f'|²`.

Differentiating `⟨Φ' f, Φ f⟩` gives `-⟨C Φ f, Φ f⟩ + ⟨Φ' f', Φ f⟩ + |Φ' f|² + ⟨Φ' f, Φ f'⟩`.
The term `⟨Φ' f', Φ f⟩` equals `⟨Φ f', Φ' f⟩` because the Wronskian of the two Jacobi fields
`Φ f'(t₀)`, `Φ f(t₀)` (frozen coefficients) vanishes at `a`, hence everywhere; this is the one
place where symmetry of `C` enters. The boundary term `⟨Φ' f, Φ f⟩` vanishes at both ends, so

  `I(V,V) = ∫_a^b |Φ f'|² dt ≥ 0`   (`indexForm_eq_integral_norm_sq`, `indexForm_nonneg`).

If `Φ(t)` is injective on `(a,b]` and `I(V,V) = 0`, then `f' = 0`, `f` is constant, and
`Φ(b) f(b) = 0` forces `f = 0`, so `V = 0` (`eq_zero_of_indexForm_eq_zero`).

**Jacobi fields minimize.** If `J` solves the Jacobi equation and `W = J + Φ f` with
`Φ(b) f(b) = 0`, then `W` and `J` agree at both ends, and the splitting
`I(W,W) = I(J,J) + I(W-J,W-J)` of `WronskianPairing.indexForm_eq_jacobi_add` gives
`I(J,J) ≤ I(W,W)` (`indexForm_jacobi_le`), with equality only
if `W = J` when `Φ` is injective on `(a,b]` (`eq_of_indexForm_eq_jacobi`).

**Scope.** Fields are taken in the form `V = Φ f` with `f` of class `C¹` on the closed interval
`[a,b]`. When `Φ(t)` is invertible on `(a,b]` every `C¹` field vanishing at `a` has this form on
`(a,b]`, with `f = Φ⁻¹ V`; whether `f` extends as a `C¹` curve to `t = a` (division by `Φ(t) ≈ t`
near `a`) is not addressed here. Fields vanishing near `a` are always of this form.

Source: Riemannian Geometry, Foundations, lesson *The index lemma and conjugate points*
("Index lemma", "Proof by a square"),
ricciflow.org/threetheorems/riemannian-geometry/foundations/index-form/. Compare Hicks, *Notes on
Differential Geometry*, §10.2, and do Carmo, *Riemannian Geometry*, Ch. 10, Lemma 2.9.
-/

namespace RicciFlow.Geometry.Comparison.IndexLemma

open Set
open scoped RealInnerProductSpace
open RicciFlow.Geometry.Comparison.WronskianPairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Wronskian symmetry of a fundamental solution.** Let every `C(t)` be symmetric on `[a,b]`
and let `Φ'' = -C Φ` there with `Φ(a) = 0`. Then `⟨Φ'(t)x, Φ(t)y⟩ = ⟨Φ(t)x, Φ'(t)y⟩` for all
`x, y` and `t ∈ [a,b]`, that is, `Φ'ᵀ Φ = Φᵀ Φ'`. The curves `Φ(·)x` and `Φ(·)y` are Jacobi fields
vanishing at `a`, so their Wronskian is zero (`WronskianPairing.inner_deriv_eq_of_eq_zero`). -/
theorem inner_deriv_apply_eq (C : ℝ → E →L[ℝ] E) {a b : ℝ} {Φ Φ' : ℝ → E →L[ℝ] E}
    (hC : ∀ t ∈ Icc a b, ∀ x y : E, ⟪C t x, y⟫ = ⟪x, C t y⟫)
    (hΦ : ∀ t ∈ Icc a b, HasDerivWithinAt Φ (Φ' t) (Icc a b) t)
    (hΦ' : ∀ t ∈ Icc a b, HasDerivWithinAt Φ' (-((C t).comp (Φ t))) (Icc a b) t)
    (hΦa : Φ a = 0) :
    ∀ t ∈ Icc a b, ∀ x y : E, ⟪Φ' t x, Φ t y⟫ = ⟪Φ t x, Φ' t y⟫ := by
  have hcol : ∀ x : E, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => Φ s x) (Φ' t x) (Icc a b) t := fun x t ht => by
    simpa using (hΦ t ht).clm_apply (hasDerivWithinAt_const t (Icc a b) x)
  have hcol' : ∀ x : E, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => Φ' s x) (-(C t (Φ t x))) (Icc a b) t := fun x t ht => by
    simpa using (hΦ' t ht).clm_apply (hasDerivWithinAt_const t (Icc a b) x)
  intro t ht x y
  exact inner_deriv_eq_of_eq_zero C hC (hcol x) (hcol' x) (hcol y) (hcol' y)
    (by simp [hΦa]) (by simp [hΦa]) t ht

/-- **The index form as an integral of a square.** Let `a ≤ b`, let `C` be continuous on `[a,b]`
with every `C(t)` symmetric, and let `Φ'' = -C Φ` on `[a,b]` with `Φ(a) = 0`. For a `C¹` curve `f`
with `Φ(b) f(b) = 0`, the field `V = Φ f`, with derivative `V' = Φ' f + Φ f'`, satisfies
`I(V,V) = ∫_a^b |Φ(t) f'(t)|² dt`.

Pointwise, `|V'|² - ⟨C V, V⟩ - |Φ f'|²` is the derivative of `⟨Φ' f, Φ f⟩`; symmetry of `C`
enters through `inner_deriv_apply_eq`. The boundary term vanishes at `a` because `Φ(a) = 0` and at
`b` because `Φ(b) f(b) = 0`. Continuity of `C` and `f'` makes the integrands integrable. -/
theorem indexForm_eq_integral_norm_sq (C : ℝ → E →L[ℝ] E) {a b : ℝ}
    {Φ Φ' : ℝ → E →L[ℝ] E} {f f' : ℝ → E} (hab : a ≤ b) (hCc : ContinuousOn C (Icc a b))
    (hC : ∀ t ∈ Icc a b, ∀ x y : E, ⟪C t x, y⟫ = ⟪x, C t y⟫)
    (hΦ : ∀ t ∈ Icc a b, HasDerivWithinAt Φ (Φ' t) (Icc a b) t)
    (hΦ' : ∀ t ∈ Icc a b, HasDerivWithinAt Φ' (-((C t).comp (Φ t))) (Icc a b) t)
    (hΦa : Φ a = 0) (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hf'c : ContinuousOn f' (Icc a b)) (hfb : Φ b (f b) = 0) :
    indexForm C a b
      (fun t => Φ t (f t)) (fun t => Φ' t (f t) + Φ t (f' t))
      (fun t => Φ t (f t)) (fun t => Φ' t (f t) + Φ t (f' t)) =
      ∫ t in a..b, ‖Φ t (f' t)‖ ^ 2 := by
  have hsymm := inner_deriv_apply_eq C hC hΦ hΦ' hΦa
  have hΦc : ContinuousOn Φ (Icc a b) := fun t ht => (hΦ t ht).continuousWithinAt
  have hΦ'c : ContinuousOn Φ' (Icc a b) := fun t ht => (hΦ' t ht).continuousWithinAt
  have hfc : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousWithinAt
  have hV : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => Φ s (f s))
      (Φ' t (f t) + Φ t (f' t)) (Icc a b) t := fun t ht => (hΦ t ht).clm_apply (hf t ht)
  have hU : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => Φ' s (f s))
      (-((C t).comp (Φ t)) (f t) + Φ' t (f' t)) (Icc a b) t :=
    fun t ht => (hΦ' t ht).clm_apply (hf t ht)
  set F : ℝ → ℝ := fun t => ⟪Φ' t (f t) + Φ t (f' t), Φ' t (f t) + Φ t (f' t)⟫ -
    ⟪C t (Φ t (f t)), Φ t (f t)⟫ with hF
  set S : ℝ → ℝ := fun t => ‖Φ t (f' t)‖ ^ 2 with hS
  set g : ℝ → ℝ := fun t => ⟪Φ' t (f t), Φ t (f t)⟫ with hg
  have hgd : ∀ t ∈ Icc a b, HasDerivWithinAt g (F t - S t) (Icc a b) t := by
    intro t ht
    convert (hU t ht).inner ℝ (hV t ht) using 1
    have h1 := hsymm t ht (f' t) (f t)
    simp only [hF, hS, ContinuousLinearMap.comp_apply, inner_add_left, inner_add_right,
      inner_neg_left, ← real_inner_self_eq_norm_sq]
    linear_combination -h1
  have hVc : ContinuousOn (fun t => Φ t (f t)) (Icc a b) := hΦc.clm_apply hfc
  have hV'c : ContinuousOn (fun t => Φ' t (f t) + Φ t (f' t)) (Icc a b) :=
    (hΦ'c.clm_apply hfc).add (hΦc.clm_apply hf'c)
  have hFi : IntervalIntegrable F MeasureTheory.volume a b :=
    intervalIntegrable_integrand C hab hCc hVc hV'c hVc hV'c
  have hSc : ContinuousOn S (Icc a b) := ((hΦc.clm_apply hf'c).norm).pow 2
  have hSi : IntervalIntegrable S MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hab]
  have hgc : ContinuousOn g (Icc a b) := fun t ht => (hgd t ht).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hgc
    (fun t ht => (hgd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (hFi.sub hSi)
  rw [intervalIntegral.integral_sub hFi hSi] at hftc
  have hgb : g b = 0 := by simp [hg, hfb]
  have hga : g a = 0 := by simp [hg, hΦa]
  rw [hgb, hga, sub_zero, sub_eq_zero] at hftc
  exact hftc

/-- **Index lemma, nonnegativity.** Under the hypotheses of `indexForm_eq_integral_norm_sq`
(`C` continuous and symmetric, `Φ'' = -C Φ`, `Φ(a) = 0`, `f` of class `C¹`, `Φ(b) f(b) = 0`),
the field `V = Φ f` has `I(V,V) ≥ 0`, since `I(V,V) = ∫_a^b |Φ f'|²`. No injectivity of `Φ` is
used: nonnegativity holds for every field of this form. -/
theorem indexForm_nonneg (C : ℝ → E →L[ℝ] E) {a b : ℝ}
    {Φ Φ' : ℝ → E →L[ℝ] E} {f f' : ℝ → E} (hab : a ≤ b) (hCc : ContinuousOn C (Icc a b))
    (hC : ∀ t ∈ Icc a b, ∀ x y : E, ⟪C t x, y⟫ = ⟪x, C t y⟫)
    (hΦ : ∀ t ∈ Icc a b, HasDerivWithinAt Φ (Φ' t) (Icc a b) t)
    (hΦ' : ∀ t ∈ Icc a b, HasDerivWithinAt Φ' (-((C t).comp (Φ t))) (Icc a b) t)
    (hΦa : Φ a = 0) (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hf'c : ContinuousOn f' (Icc a b)) (hfb : Φ b (f b) = 0) :
    0 ≤ indexForm C a b
      (fun t => Φ t (f t)) (fun t => Φ' t (f t) + Φ t (f' t))
      (fun t => Φ t (f t)) (fun t => Φ' t (f t) + Φ t (f' t)) := by
  rw [indexForm_eq_integral_norm_sq C hab hCc hC hΦ hΦ' hΦa hf hf'c hfb]
  exact intervalIntegral.integral_nonneg hab fun t _ => by positivity

/-- **Index lemma, equality case.** Assume in addition that there is no conjugate point to `a` on
`(a,b]`, in the form: `Φ(t)` is injective for every `t ∈ (a,b]`. If `I(V,V) = 0` for `V = Φ f`
then `V = 0` on `[a,b]`.

From `I(V,V) = ∫ |Φ f'|²` and continuity, `Φ(t) f'(t) = 0` on `(a,b]`, so `f' = 0` there by
injectivity, and at `a` by continuity of `f'`. Hence `f` is constant on `[a,b]`, and
`Φ(b) f(b) = 0` with `Φ(b)` injective gives `f = 0`. -/
theorem eq_zero_of_indexForm_eq_zero (C : ℝ → E →L[ℝ] E) {a b : ℝ}
    {Φ Φ' : ℝ → E →L[ℝ] E} {f f' : ℝ → E} (hab : a ≤ b) (hCc : ContinuousOn C (Icc a b))
    (hC : ∀ t ∈ Icc a b, ∀ x y : E, ⟪C t x, y⟫ = ⟪x, C t y⟫)
    (hΦ : ∀ t ∈ Icc a b, HasDerivWithinAt Φ (Φ' t) (Icc a b) t)
    (hΦ' : ∀ t ∈ Icc a b, HasDerivWithinAt Φ' (-((C t).comp (Φ t))) (Icc a b) t)
    (hΦa : Φ a = 0) (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hf'c : ContinuousOn f' (Icc a b)) (hfb : Φ b (f b) = 0)
    (hinj : ∀ t ∈ Ioc a b, Function.Injective (Φ t)) :
    indexForm C a b
      (fun t => Φ t (f t)) (fun t => Φ' t (f t) + Φ t (f' t))
      (fun t => Φ t (f t)) (fun t => Φ' t (f t) + Φ t (f' t)) = 0 →
    ∀ t ∈ Icc a b, Φ t (f t) = 0 := by
  intro h0
  rcases hab.eq_or_lt with rfl | hlt
  · intro t ht
    rw [show t = a from le_antisymm ht.2 ht.1, hΦa]
    rfl
  rw [indexForm_eq_integral_norm_sq C hab hCc hC hΦ hΦ' hΦa hf hf'c hfb] at h0
  have hΦc : ContinuousOn Φ (Icc a b) := fun t ht => (hΦ t ht).continuousWithinAt
  have hfc : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousWithinAt
  have hSc : ContinuousOn (fun t => ‖Φ t (f' t)‖ ^ 2) (Icc a b) :=
    ((hΦc.clm_apply hf'c).norm).pow 2
  have hSi : IntervalIntegrable (fun t => ‖Φ t (f' t)‖ ^ 2) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hab]
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab
    (Filter.Eventually.of_forall fun t => by positivity) hSi).1 h0
  have hzero : EqOn (fun t => ‖Φ t (f' t)‖ ^ 2) 0 (Ioc a b) :=
    MeasureTheory.Measure.eqOn_Ioc_of_ae_eq _ hae (hSc.mono Ioc_subset_Icc_self) continuousOn_const
  have hf'0 : EqOn f' 0 (Ioc a b) := by
    intro t ht
    have h := hzero ht
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
      norm_eq_zero] at h
    exact hinj t ht (by rw [h, Pi.zero_apply, map_zero])
  have hf'0' : EqOn f' 0 (Icc a b) :=
    hf'0.of_subset_closure hf'c continuousOn_const Ioc_subset_Icc_self
      (closure_Ioc hlt.ne).symm.subset
  have hconst := constant_of_has_deriv_right_zero hfc fun t ht => by
    have h := (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
    rwa [hf'0' (Ico_subset_Icc_self ht)] at h
  have hfa : f a = 0 := by
    apply hinj b ⟨hlt, le_rfl⟩
    rw [map_zero, ← hconst b ⟨hab, le_rfl⟩, hfb]
  intro t ht
  rw [hconst t ht, hfa, map_zero]

omit [InnerProductSpace ℝ E] in
private theorem add_sub_cancel_fun (J V : ℝ → E) : (fun t => J t + V t) - J = V := by
  funext t
  simp

/-- The splitting `I(W,W) = I(J,J) + I(Φ f, Φ f)` for `W = J + Φ f`, a restatement of
`WronskianPairing.indexForm_eq_jacobi_add` for this form of the remainder. -/
theorem indexForm_split (C : ℝ → E →L[ℝ] E) {a b : ℝ}
    {Φ Φ' : ℝ → E →L[ℝ] E} {f f' : ℝ → E} (hab : a ≤ b) (hCc : ContinuousOn C (Icc a b))
    (hC : ∀ t ∈ Icc a b, ∀ x y : E, ⟪C t x, y⟫ = ⟪x, C t y⟫)
    (hΦ : ∀ t ∈ Icc a b, HasDerivWithinAt Φ (Φ' t) (Icc a b) t)
    (hΦ' : ∀ t ∈ Icc a b, HasDerivWithinAt Φ' (-((C t).comp (Φ t))) (Icc a b) t)
    (hΦa : Φ a = 0) (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hf'c : ContinuousOn f' (Icc a b)) (hfb : Φ b (f b) = 0)
    {J J' : ℝ → E} (hJ : ∀ t ∈ Icc a b, HasDerivWithinAt J (J' t) (Icc a b) t)
    (hJ' : ∀ t ∈ Icc a b, HasDerivWithinAt J' (-(C t (J t))) (Icc a b) t) :
    indexForm C a b
        (fun t => J t + Φ t (f t)) (fun t => J' t + (Φ' t (f t) + Φ t (f' t)))
        (fun t => J t + Φ t (f t)) (fun t => J' t + (Φ' t (f t) + Φ t (f' t))) =
      indexForm C a b J J' J J' + indexForm C a b
        (fun t => Φ t (f t)) (fun t => Φ' t (f t) + Φ t (f' t))
        (fun t => Φ t (f t)) (fun t => Φ' t (f t) + Φ t (f' t)) := by
  have hΦc : ContinuousOn Φ (Icc a b) := fun t ht => (hΦ t ht).continuousWithinAt
  have hΦ'c : ContinuousOn Φ' (Icc a b) := fun t ht => (hΦ' t ht).continuousWithinAt
  have hfc : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousWithinAt
  have hJ'c : ContinuousOn J' (Icc a b) := fun t ht => (hJ' t ht).continuousWithinAt
  have hW : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => J s + Φ s (f s))
      (J' t + (Φ' t (f t) + Φ t (f' t))) (Icc a b) t :=
    fun t ht => (hJ t ht).add ((hΦ t ht).clm_apply (hf t ht))
  have hW'c : ContinuousOn (fun t => J' t + (Φ' t (f t) + Φ t (f' t))) (Icc a b) :=
    hJ'c.add ((hΦ'c.clm_apply hfc).add (hΦc.clm_apply hf'c))
  have h := indexForm_eq_jacobi_add C hab hCc hC hJ hJ' hW hW'c (by simp [hΦa]) (by simp [hfb])
  rwa [add_sub_cancel_fun, add_sub_cancel_fun] at h

/-- **Jacobi fields minimize the index form.** Let `a ≤ b`, let `C` be continuous on `[a,b]` with
every `C(t)` symmetric, let `J` solve `J'' = -C J` on `[a,b]`, and let `Φ'' = -C Φ`, `Φ(a) = 0`.
For a `C¹` curve `f` with `Φ(b) f(b) = 0`, the field `W = J + Φ f` has the same endpoint values as
`J`, and `I(J,J) ≤ I(W,W)`.

The splitting `WronskianPairing.indexForm_eq_jacobi_add` gives
`I(W,W) = I(J,J) + I(Φ f, Φ f)`, and the last term is nonnegative by `indexForm_nonneg`. -/
theorem indexForm_jacobi_le (C : ℝ → E →L[ℝ] E) {a b : ℝ}
    {Φ Φ' : ℝ → E →L[ℝ] E} {f f' : ℝ → E} (hab : a ≤ b) (hCc : ContinuousOn C (Icc a b))
    (hC : ∀ t ∈ Icc a b, ∀ x y : E, ⟪C t x, y⟫ = ⟪x, C t y⟫)
    (hΦ : ∀ t ∈ Icc a b, HasDerivWithinAt Φ (Φ' t) (Icc a b) t)
    (hΦ' : ∀ t ∈ Icc a b, HasDerivWithinAt Φ' (-((C t).comp (Φ t))) (Icc a b) t)
    (hΦa : Φ a = 0) (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hf'c : ContinuousOn f' (Icc a b)) (hfb : Φ b (f b) = 0)
    {J J' : ℝ → E} (hJ : ∀ t ∈ Icc a b, HasDerivWithinAt J (J' t) (Icc a b) t)
    (hJ' : ∀ t ∈ Icc a b, HasDerivWithinAt J' (-(C t (J t))) (Icc a b) t) :
    indexForm C a b J J' J J' ≤
      indexForm C a b
        (fun t => J t + Φ t (f t)) (fun t => J' t + (Φ' t (f t) + Φ t (f' t)))
        (fun t => J t + Φ t (f t)) (fun t => J' t + (Φ' t (f t) + Φ t (f' t))) := by
  rw [indexForm_split C hab hCc hC hΦ hΦ' hΦa hf hf'c hfb hJ hJ']
  linarith [indexForm_nonneg C hab hCc hC hΦ hΦ' hΦa hf hf'c hfb]

/-- **Equality in the minimizing property.** Under the hypotheses of `indexForm_jacobi_le` and
no conjugate point to `a` on `(a,b]` (`Φ(t)` injective for `t ∈ (a,b]`), equality
`I(W,W) = I(J,J)` for `W = J + Φ f` forces `W = J` on `[a,b]`, that is, `Φ f = 0` there. The
splitting reduces this to `I(Φ f, Φ f) = 0`, and `eq_zero_of_indexForm_eq_zero` applies. -/
theorem eq_of_indexForm_eq_jacobi (C : ℝ → E →L[ℝ] E) {a b : ℝ}
    {Φ Φ' : ℝ → E →L[ℝ] E} {f f' : ℝ → E} (hab : a ≤ b) (hCc : ContinuousOn C (Icc a b))
    (hC : ∀ t ∈ Icc a b, ∀ x y : E, ⟪C t x, y⟫ = ⟪x, C t y⟫)
    (hΦ : ∀ t ∈ Icc a b, HasDerivWithinAt Φ (Φ' t) (Icc a b) t)
    (hΦ' : ∀ t ∈ Icc a b, HasDerivWithinAt Φ' (-((C t).comp (Φ t))) (Icc a b) t)
    (hΦa : Φ a = 0) (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hf'c : ContinuousOn f' (Icc a b)) (hfb : Φ b (f b) = 0)
    {J J' : ℝ → E} (hJ : ∀ t ∈ Icc a b, HasDerivWithinAt J (J' t) (Icc a b) t)
    (hJ' : ∀ t ∈ Icc a b, HasDerivWithinAt J' (-(C t (J t))) (Icc a b) t)
    (hinj : ∀ t ∈ Ioc a b, Function.Injective (Φ t)) :
    indexForm C a b
        (fun t => J t + Φ t (f t)) (fun t => J' t + (Φ' t (f t) + Φ t (f' t)))
        (fun t => J t + Φ t (f t)) (fun t => J' t + (Φ' t (f t) + Φ t (f' t))) =
      indexForm C a b J J' J J' →
    ∀ t ∈ Icc a b, Φ t (f t) = 0 := by
  intro h
  rw [indexForm_split C hab hCc hC hΦ hΦ' hΦa hf hf'c hfb hJ hJ'] at h
  exact eq_zero_of_indexForm_eq_zero C hab hCc hC hΦ hΦ' hΦa hf hf'c hfb hinj (by linarith)

end RicciFlow.Geometry.Comparison.IndexLemma
