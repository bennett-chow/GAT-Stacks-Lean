/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Comparison.IndexLemma

/-! # Conjugate points and the sign of the index form

Along a geodesic, in a parallel orthonormal frame, a vector field is a curve in a fixed real inner
product space `E`. Put `C(t)U = R(U,T)T`; every `C(t)` is symmetric. The index form on `[a,b]` is
`I(V,W) = ∫_a^b (⟨V', W'⟩ - ⟨C V, W⟩) dt`
(`RicciFlow.Geometry.Comparison.WronskianPairing.indexForm`). A point `c` is *conjugate* to `a`
when a Jacobi field `J ≢ 0` (a solution of `J'' = -C J`) vanishes at `a` and at `c`.

**No conjugate point: the form is positive definite.** Let `Φ'' = -C Φ` with `Φ(a) = 0`, and
assume `Φ(t)` is injective for `t ∈ (a,b]` (no conjugate point to `a` on `(a,b]`). For a `C¹`
curve `f` with `Φ(b) f(b) = 0`, the field `V = Φ f` vanishes at both ends, and
`I(V,V) > 0` unless `V ≡ 0` (`indexForm_pos`). This combines `IndexLemma.indexForm_nonneg`
(`I(V,V) = ∫ |Φ f'|² ≥ 0`) with the equality case `IndexLemma.eq_zero_of_indexForm_eq_zero`.

**A conjugate point inside: a negative direction.** Let `a < c < b` and let `J` be a Jacobi field
on `[a,b]` with `J(a) = J(c) = 0` and `J'(c) ≠ 0`. (For a solution of the linear equation
`J'' = -C J`, `J'(c) ≠ 0` is equivalent to `J ≢ 0`, by uniqueness for the initial value problem
at `c`; we state the derivative condition, which is what the proof uses.) Then there is a
continuous field `V`, of class `C¹` away from `t = c`, with `V(a) = V(b) = 0` and `I(V,V) < 0`
(`exists_indexForm_neg`).

*Construction.* Let `Ṽ = J` on `[a,c]` and `Ṽ = 0` on `[c,b]`; this broken field has
`I(Ṽ,Ṽ) = ⟨J'(c), J(c)⟩ - ⟨J'(a), J(a)⟩ = 0` by the endpoint pairing
`WronskianPairing.indexForm_jacobi_eq` on `[a,c]`. Let `U(t) = p(t) w` with
`p(t) = (t-a)(b-t) / ((c-a)(b-c))` and `w = -J'(c)`, so `U(a) = U(b) = 0` and `U(c) = w`.
For `ε > 0` put `V = Ṽ + ε U`. Expanding the quadratic form (symmetry of `C` makes the two cross
terms equal),

  `I(V,V) = 2ε ∫_a^c (⟨J', U'⟩ - ⟨C J, U⟩) + ε² I(U,U) = 2ε ⟨J'(c), U(c)⟩ + ε² I(U,U)`
  `       = -2ε |J'(c)|² + ε² I(U,U)`,

again by the endpoint pairing on `[a,c]` and `U(a) = 0`. With `m = |J'(c)|² > 0`,
`Q = I(U,U)` and `ε = m / (|Q| + 1)` we get `ε |Q| < m`, hence `I(V,V) ≤ -2εm + εm < 0`.

The model case is the unit sphere: `C = id`, `J(t) = sin t · e`, `a = 0`, `c = π`; on any
`[0,b]` with `b > π` the index form takes a negative value.

Source: Riemannian Geometry, Foundations, lesson *The index lemma and conjugate points*,
ricciflow.org/threetheorems/riemannian-geometry/foundations/index-form/. Compare do Carmo,
*Riemannian Geometry*, Ch. 10, Prop. 2.7 and Cor. 2.9, and Hicks, *Notes on Differential
Geometry*, §10.2.
-/

namespace RicciFlow.Geometry.Comparison.ConjugatePointIndex

open Set Filter Topology
open scoped RealInnerProductSpace
open RicciFlow.Geometry.Comparison.WronskianPairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Positive definiteness without conjugate points.** Let `C` be continuous on `[a,b]` with
every `C(t)` symmetric, let `Φ'' = -C Φ` on `[a,b]` with `Φ(a) = 0`, and assume `Φ(t)` is
injective for every `t ∈ (a,b]` (no conjugate point to `a` on `(a,b]`). For a `C¹` curve `f`
with `Φ(b) f(b) = 0`, if the field `V = Φ f` is not identically zero on `[a,b]`, then
`I(V,V) > 0`.

Nonnegativity is `IndexLemma.indexForm_nonneg`; injectivity enters only through the equality
case `IndexLemma.eq_zero_of_indexForm_eq_zero`. The point where `V ≠ 0` lies in `[a,b]`, which
gives `a ≤ b`. -/
theorem indexForm_pos (C : ℝ → E →L[ℝ] E) {a b : ℝ}
    {Φ Φ' : ℝ → E →L[ℝ] E} {f f' : ℝ → E} (hCc : ContinuousOn C (Icc a b))
    (hC : ∀ t ∈ Icc a b, ∀ x y : E, ⟪C t x, y⟫ = ⟪x, C t y⟫)
    (hΦ : ∀ t ∈ Icc a b, HasDerivWithinAt Φ (Φ' t) (Icc a b) t)
    (hΦ' : ∀ t ∈ Icc a b, HasDerivWithinAt Φ' (-((C t).comp (Φ t))) (Icc a b) t)
    (hΦa : Φ a = 0) (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hf'c : ContinuousOn f' (Icc a b)) (hfb : Φ b (f b) = 0)
    (hinj : ∀ t ∈ Ioc a b, Function.Injective (Φ t)) :
    (∃ t ∈ Icc a b, Φ t (f t) ≠ 0) →
    0 < indexForm C a b
      (fun t => Φ t (f t)) (fun t => Φ' t (f t) + Φ t (f' t))
      (fun t => Φ t (f t)) (fun t => Φ' t (f t) + Φ t (f' t)) := by
  rintro ⟨t₀, ht₀, hne⟩
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  refine lt_of_le_of_ne
    (IndexLemma.indexForm_nonneg C hab hCc hC hΦ hΦ' hΦa hf hf'c hfb) fun h => hne ?_
  exact IndexLemma.eq_zero_of_indexForm_eq_zero C hab hCc hC hΦ hΦ' hΦa hf hf'c hfb hinj
    h.symm t₀ ht₀

/-- **Expansion of the index form along a line.** For continuous `C` with every `C(t)`
symmetric and continuous curves `J, J', U, U'` on `[a,b]`, `a ≤ b`,
`I(J + εU, J + εU) = I(J,J) + 2ε I(J,U) + ε² I(U,U)`. Symmetry of `C` makes the cross terms
`I(J,U)` and `I(U,J)` equal; continuity makes every integrand integrable. -/
theorem indexForm_add_smul (C : ℝ → E →L[ℝ] E) {a b : ℝ} (hab : a ≤ b)
    (hCc : ContinuousOn C (Icc a b)) (hC : ∀ t ∈ Icc a b, ∀ x y : E, ⟪C t x, y⟫ = ⟪x, C t y⟫)
    {J J' U U' : ℝ → E} (hJ : ContinuousOn J (Icc a b)) (hJ' : ContinuousOn J' (Icc a b))
    (hU : ContinuousOn U (Icc a b)) (hU' : ContinuousOn U' (Icc a b)) (ε : ℝ) :
    indexForm C a b (fun t => J t + ε • U t) (fun t => J' t + ε • U' t)
        (fun t => J t + ε • U t) (fun t => J' t + ε • U' t) =
      indexForm C a b J J' J J' + 2 * ε * indexForm C a b J J' U U' +
        ε ^ 2 * indexForm C a b U U' U U' := by
  have h1 := intervalIntegrable_integrand C hab hCc hJ hJ' hJ hJ'
  have h2 := intervalIntegrable_integrand C hab hCc hJ hJ' hU hU'
  have h3 := intervalIntegrable_integrand C hab hCc hU hU' hU hU'
  unfold indexForm
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add h1 (h2.const_mul _),
    ← intervalIntegral.integral_add (h1.add (h2.const_mul _)) (h3.const_mul _)]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hab] at ht
  have h4 : ⟪U' t, J' t⟫ = ⟪J' t, U' t⟫ := real_inner_comm _ _
  have h5 : ⟪C t (U t), J t⟫ = ⟪C t (J t), U t⟫ := by
    rw [hC t ht, real_inner_comm]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  linear_combination ε * h4 - ε * h5

/-- **A conjugate point inside gives a negative direction.** Let `a < c < b`, let `C` be
continuous on `[a,b]` with every `C(t)` symmetric, and let `J` solve `J'' = -C J` on `[a,b]`
with `J(a) = J(c) = 0` and `J'(c) ≠ 0`, so that `c` is conjugate to `a`. Then some continuous
field `V` on `[a,b]`, with derivative `V'` at every `t ≠ c`, vanishes at `a` and `b` and has
`I(V,V) < 0`.

The field is `V = Ṽ + ε U`, where `Ṽ = J` on `[a,c]` and `Ṽ = 0` on `(c,b]` (continuous since
`J(c) = 0`), `U(t) = p(t) w` with `p(t) = (t-a)(b-t)/((c-a)(b-c))`, `w = -J'(c)`, and
`ε = |J'(c)|² / (|I(U,U)| + 1)`. Splitting at `c`, `indexForm_add_smul` (symmetry of `C`) and the
endpoint pairing on `[a,c]` (where `J(a) = J(c) = 0`, `U(a) = 0`, `U(c) = w`) give
`I(V,V) = -2ε |J'(c)|² + ε² I(U,U)`, which is negative for this `ε` because `J'(c) ≠ 0`. -/
theorem exists_indexForm_neg (C : ℝ → E →L[ℝ] E) {a b c : ℝ} {J J' : ℝ → E} (hac : a < c)
    (hcb : c < b) (hCc : ContinuousOn C (Icc a b))
    (hC : ∀ t ∈ Icc a b, ∀ x y : E, ⟪C t x, y⟫ = ⟪x, C t y⟫)
    (hJ : ∀ t ∈ Icc a b, HasDerivWithinAt J (J' t) (Icc a b) t)
    (hJ' : ∀ t ∈ Icc a b, HasDerivWithinAt J' (-(C t (J t))) (Icc a b) t)
    (hJa : J a = 0) (hJc : J c = 0) (hJ'c : J' c ≠ 0) :
    ∃ V V' : ℝ → E, V a = 0 ∧ V b = 0 ∧ ContinuousOn V (Icc a b) ∧
      (∀ t ∈ Icc a b, t ≠ c → HasDerivWithinAt V (V' t) (Icc a b) t) ∧
      indexForm C a b V V' V V' < 0 := by
  have hab : a ≤ b := (hac.trans hcb).le
  have hsub1 : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hcb.le
  have hsub2 : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hac.le
  set K : ℝ := (c - a) * (b - c) with hKdef
  have hK : 0 < K := mul_pos (sub_pos.2 hac) (sub_pos.2 hcb)
  set w : E := -J' c with hw
  set U : ℝ → E := fun t => ((t - a) * (b - t) / K) • w with hUdef
  set U' : ℝ → E := fun t => ((a + b - 2 * t) / K) • w with hU'def
  have hUd : ∀ t, HasDerivAt U (U' t) t := by
    intro t
    have h := ((((hasDerivAt_id t).sub_const a).mul
      ((hasDerivAt_const t b).sub (hasDerivAt_id t))).div_const K).smul_const w
    convert h using 1
    · funext s
      simp only [hUdef, Pi.mul_apply, Pi.sub_apply, id]
    · simp only [hU'def, Pi.sub_apply, id]
      congr 1
      ring
  have hUc : Continuous U := continuous_iff_continuousAt.2 fun t => (hUd t).continuousAt
  have hU'c : Continuous U' := by
    simp only [hU'def]
    fun_prop
  have hJco := continuousOn_of_hasDerivWithinAt hJ
  have hJ'c' := continuousOn_of_hasDerivWithinAt hJ'
  have hUa : U a = 0 := by simp [hUdef]
  have hUb : U b = 0 := by simp [hUdef]
  have hUcw : U c = w := by
    simp only [hUdef, hKdef]
    rw [div_self hK.ne', one_smul]
  set Q := indexForm C a b U U' U U' with hQ
  set m : ℝ := ‖J' c‖ ^ 2 with hm
  have hm0 : 0 < m := pow_pos (norm_pos_iff.2 hJ'c) 2
  set ε : ℝ := m / (|Q| + 1) with hε
  have hε0 : 0 < ε := by positivity
  set V : ℝ → E := fun t => (if t ≤ c then J t else 0) + ε • U t with hVdef
  set V' : ℝ → E := fun t => (if t ≤ c then J' t else 0) + ε • U' t with hV'def
  refine ⟨V, V', ?_, ?_, ?_, ?_, ?_⟩
  · simp [hVdef, hac.le, hJa, hUa]
  · simp [hVdef, not_le.2 hcb, hUb]
  · refine ContinuousOn.add ?_ (hUc.const_smul ε).continuousOn
    refine ContinuousOn.if (p := fun t => t ≤ c) (f := J) (g := fun _ => 0) ?_
      (hJco.mono inter_subset_left) continuousOn_const
    intro t ht
    have hfr : frontier {t : ℝ | t ≤ c} = {c} := frontier_Iic
    rw [hfr] at ht
    rw [ht.2]
    exact hJc
  · intro t ht htc
    rcases lt_or_gt_of_ne htc with h | h
    · have hev : V =ᶠ[𝓝[Icc a b] t] fun s => J s + ε • U s :=
        eventually_nhdsWithin_of_eventually_nhds
          (eventually_of_mem (Iio_mem_nhds h) fun s hs => by simp [hVdef, le_of_lt (mem_Iio.1 hs)])
      have hd := (hJ t ht).add ((hUd t).hasDerivWithinAt.const_smul ε)
      have hV't : V' t = J' t + ε • U' t := by simp [hV'def, h.le]
      rw [hV't]
      exact hd.congr_of_eventuallyEq hev (by simp [hVdef, h.le])
    · have hev : V =ᶠ[𝓝[Icc a b] t] fun s => ε • U s :=
        eventually_nhdsWithin_of_eventually_nhds
          (eventually_of_mem (Ioi_mem_nhds h) fun s hs => by simp [hVdef, not_le.2 (mem_Ioi.1 hs)])
      have hd := (hUd t).hasDerivWithinAt.const_smul ε (s := Icc a b)
      have hV't : V' t = ε • U' t := by simp [hV'def, not_le.2 h]
      rw [hV't]
      exact hd.congr_of_eventuallyEq hev (by simp [hVdef, not_le.2 h])
  · have hJac : ∀ t ∈ Icc a c, HasDerivWithinAt J (J' t) (Icc a c) t :=
      fun t ht => (hJ t (hsub1 ht)).mono hsub1
    have hJ'ac : ∀ t ∈ Icc a c, HasDerivWithinAt J' (-(C t (J t))) (Icc a c) t :=
      fun t ht => (hJ' t (hsub1 ht)).mono hsub1
    have eq1 : EqOn (fun t => ⟪V' t, V' t⟫ - ⟪C t (V t), V t⟫)
        (fun t => ⟪J' t + ε • U' t, J' t + ε • U' t⟫ -
          ⟪C t (J t + ε • U t), J t + ε • U t⟫) (uIoc a c) := by
      intro t ht
      rw [uIoc_of_le hac.le] at ht
      simp only [hVdef, hV'def, ht.2, ↓reduceIte]
    have eq2 : EqOn (fun t => ⟪V' t, V' t⟫ - ⟪C t (V t), V t⟫)
        (fun t => ⟪ε • U' t, ε • U' t⟫ - ⟪C t (ε • U t), ε • U t⟫) (uIoc c b) := by
      intro t ht
      rw [uIoc_of_le hcb.le] at ht
      simp only [hVdef, hV'def, not_le.2 ht.1, ↓reduceIte, zero_add]
    have i1 := intervalIntegrable_integrand C hac.le (hCc.mono hsub1)
      ((hJco.mono hsub1).add (hUc.const_smul ε).continuousOn)
      ((hJ'c'.mono hsub1).add (hU'c.const_smul ε).continuousOn)
      ((hJco.mono hsub1).add (hUc.const_smul ε).continuousOn)
      ((hJ'c'.mono hsub1).add (hU'c.const_smul ε).continuousOn)
    have i2 := intervalIntegrable_integrand C hcb.le (hCc.mono hsub2)
      (hUc.const_smul ε).continuousOn (hU'c.const_smul ε).continuousOn
      (hUc.const_smul ε).continuousOn (hU'c.const_smul ε).continuousOn
    have e1 : indexForm C a b V V' V V' =
        indexForm C a c (fun t => J t + ε • U t) (fun t => J' t + ε • U' t)
          (fun t => J t + ε • U t) (fun t => J' t + ε • U' t) +
        indexForm C c b (fun t => ε • U t) (fun t => ε • U' t)
          (fun t => ε • U t) (fun t => ε • U' t) := by
      unfold indexForm
      rw [← intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_congr eq1).2 i1) ((intervalIntegrable_congr eq2).2 i2),
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => eq1 ht),
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => eq2 ht)]
    have e4 := indexForm_add_smul C hac.le (hCc.mono hsub1) (fun t ht => hC t (hsub1 ht))
      (hJco.mono hsub1) (hJ'c'.mono hsub1) hUc.continuousOn hU'c.continuousOn ε
    have e5 := indexForm_add_smul C hcb.le (hCc.mono hsub2) (fun t ht => hC t (hsub2 ht))
      (J := fun _ => (0 : E)) (J' := fun _ => (0 : E)) continuousOn_const continuousOn_const
      hUc.continuousOn hU'c.continuousOn ε
    simp only [zero_add] at e5
    have z0 : indexForm C c b (fun _ => (0 : E)) (fun _ => 0) (fun _ => 0) (fun _ => 0) = 0 := by
      simp [indexForm]
    have z1 : indexForm C c b (fun _ => (0 : E)) (fun _ => 0) U U' = 0 := by
      simp [indexForm]
    have e6 : indexForm C a c J J' J J' = 0 := by
      rw [indexForm_jacobi_eq C hac.le (hCc.mono hsub1) hJac hJ'ac hJac (hJ'c'.mono hsub1)]
      simp [hJa, hJc]
    have e7 : indexForm C a c J J' U U' = -m := by
      rw [indexForm_jacobi_eq C hac.le (hCc.mono hsub1) hJac hJ'ac
        (fun t _ => (hUd t).hasDerivWithinAt) hU'c.continuousOn, hUcw, hUa, hw]
      simp [hm, inner_neg_right]
    have e8 : indexForm C a c U U' U U' + indexForm C c b U U' U U' = Q := by
      rw [hQ]
      unfold indexForm
      exact intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_integrand C hac.le (hCc.mono hsub1) hUc.continuousOn
          hU'c.continuousOn hUc.continuousOn hU'c.continuousOn)
        (intervalIntegrable_integrand C hcb.le (hCc.mono hsub2) hUc.continuousOn
          hU'c.continuousOn hUc.continuousOn hU'c.continuousOn)
    have hεQ : ε * |Q| < m := by
      rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg Q]
    have h9 := mul_le_mul_of_nonneg_left (le_abs_self Q) (sq_nonneg ε)
    have h10 := mul_lt_mul_of_pos_left hεQ hε0
    rw [e1, e4, e5, e6, e7, z0, z1]
    nlinarith [e8, h9, h10]

end RicciFlow.Geometry.Comparison.ConjugatePointIndex
