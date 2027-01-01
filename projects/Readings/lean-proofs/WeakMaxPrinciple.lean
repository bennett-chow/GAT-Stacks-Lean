/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The weak parabolic maximum principle by first contact

Source: Differential Geometry Stacks Project, *Starting and continuing a flow*,
`starting-and-continuing-flow/#result-weak-parabolic-maximum-principle-let-g`, with the steps
`#positive-barrier-at-first-contact` and `#time-derivative-at-contact`.

Let `X` be a compact space (for example a closed manifold, or the closure of a bounded domain)
and let `u(t, x)` be a real function on `[0, T] × X`, jointly continuous and differentiable in
`t` on `(0, T]` with time derivative `∂ₜu = ut`. The *first-contact hypothesis* says:

> if `0 < t ≤ T`, `u(t, x) < 0` and `x` is a minimum point of `u(t, ·)`, then `∂ₜu(t, x) ≥ 0`.

**Theorem** (`nonneg_of_first_contact`). If `u(0, ·) ≥ 0` and the first-contact hypothesis holds,
then `u ≥ 0` on `[0, T] × X`.

*Proof.* Fix `ε > 0` and set `v = u + ε (1 + t)`, so `v(0, ·) ≥ ε > 0`. If `v ≤ 0` somewhere,
the set where `v ≤ 0` is a nonempty compact subset of `[0, T] × X`; let `t₀` be its least time
and `x₀` a point with `v(t₀, x₀) ≤ 0`. Then `t₀ > 0`, `v > 0` on `[0, t₀) × X`, and by continuity
`v(t₀, ·) ≥ 0`. So `v(t₀, x₀) = 0` is a minimum of `v(t₀, ·)`, hence `x₀` is a minimum of
`u(t₀, ·)` (they differ by a constant in space) and `u(t₀, x₀) = -ε(1 + t₀) < 0`. The
first-contact hypothesis gives `∂ₜu(t₀, x₀) ≥ 0`, so `∂ₜv(t₀, x₀) ≥ ε > 0`. But `v(·, x₀)` is
positive before `t₀` and zero at `t₀`, so its left derivative at `t₀` is `≤ 0`. This contradiction
shows `u + ε(1 + t) > 0` for every `ε > 0`, hence `u ≥ 0`.

The operator form (`nonneg_of_supersolution`) keeps the spatial operator as data: a number
`Lu(t, x)` with the *minimum test* `Lu(t, x) ≥ 0` at negative spatial minima and the
supersolution inequality `∂ₜu ≥ Lu` where `u < 0`. For `L = Δ + ⟨b, ∇·⟩` on a closed manifold or
on a domain with `u ≥ 0` on the boundary, the minimum test is the second-order test at an interior
minimum (gradient zero, Laplacian nonnegative). The reaction form
(`nonneg_of_supersolution_reaction`) allows `∂ₜu ≥ Lu + c u` with `c ≤ C`, by applying the
first theorem to `e^{-Ct} u`.
-/

namespace RicciFlow.Analysis.WeakMaxPrinciple

open Set Filter Topology

/-- The time slice `s ↦ u(s, y)` of a function jointly continuous on `[0, T] × X` is continuous
on `[0, T]`. -/
theorem continuousOn_slice {X : Type*} [TopologicalSpace X] {T : ℝ} {u : ℝ → X → ℝ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ)) (y : X) :
    ContinuousOn (fun s => u s y) (Icc 0 T) :=
  hcont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hs => ⟨hs, mem_univ _⟩

/-- **Positive barrier.** Under the hypotheses of the weak maximum principle, for each `ε > 0`
the perturbation `u(t, x) + ε (1 + t)` stays strictly positive on `[0, T] × X`.
The initial condition `u(0, ·) ≥ 0` makes it positive at `t = 0`; the first-contact hypothesis
`hcontact` excludes a first time where it touches zero. -/
theorem pos_add_barrier {X : Type*} [TopologicalSpace X] [CompactSpace X] {T : ℝ}
    {u ut : ℝ → X → ℝ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hderiv : ∀ t ∈ Ioc 0 T, ∀ x : X, HasDerivWithinAt (fun s => u s x) (ut t x) (Icc 0 T) t)
    (hcontact : ∀ t ∈ Ioc 0 T, ∀ x : X, u t x < 0 → (∀ y : X, u t x ≤ u t y) → 0 ≤ ut t x)
    (h0 : ∀ x : X, 0 ≤ u 0 x) {ε : ℝ} (hε : 0 < ε) :
    ∀ t ∈ Icc 0 T, ∀ x : X, 0 < u t x + ε * (1 + t) := by
  by_contra hneg
  push Not at hneg
  -- The contact set `A = {(t, x) ∈ [0, T] × X : u(t, x) + ε(1 + t) ≤ 0}` is compact and nonempty.
  set v : ℝ × X → ℝ := fun p => u p.1 p.2 + ε * (1 + p.1) with hv_def
  have hv : ContinuousOn v (Icc 0 T ×ˢ univ) :=
    hcont.add ((continuous_const.mul (continuous_const.add continuous_fst)).continuousOn)
  set A : Set (ℝ × X) := Icc 0 T ×ˢ univ ∩ v ⁻¹' Iic 0 with hA_def
  have hAc : IsCompact A :=
    (isCompact_Icc.prod isCompact_univ).of_isClosed_subset
      (hv.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ) isClosed_Iic)
      inter_subset_left
  have hAne : A.Nonempty := by
    obtain ⟨t, ht, x, hx⟩ := hneg
    exact ⟨(t, x), ⟨⟨ht, mem_univ _⟩, hx⟩⟩
  -- The first contact time `t₀` and a contact point `x₀`.
  obtain ⟨⟨t₀, x₀⟩, ⟨⟨ht₀, -⟩, hv₀⟩, hmin⟩ := hAc.exists_isMinOn hAne continuous_fst.continuousOn
  simp only [mem_preimage, mem_Iic, hv_def] at hv₀
  have hfirst : ∀ s ∈ Icc 0 T, ∀ y : X, u s y + ε * (1 + s) ≤ 0 → t₀ ≤ s :=
    fun s hs y hy => hmin (a := (s, y)) ⟨⟨hs, mem_univ _⟩, hy⟩
  have ht₀pos : 0 < t₀ := by
    rcases ht₀.1.lt_or_eq with h | h
    · exact h
    · subst h
      linarith [h0 x₀]
  -- Before `t₀` the barrier is positive.
  have hbefore : ∀ s ∈ Ico 0 t₀, ∀ y : X, 0 < u s y + ε * (1 + s) := by
    intro s hs y
    by_contra h
    push Not at h
    linarith [hfirst s ⟨hs.1, hs.2.le.trans ht₀.2⟩ y h, hs.2]
  have hsub : Ico 0 t₀ ⊆ Icc 0 T := fun s hs => ⟨hs.1, hs.2.le.trans ht₀.2⟩
  -- At `t₀` the barrier is nonnegative, by continuity from the left.
  have hat : ∀ y : X, 0 ≤ u t₀ y + ε * (1 + t₀) := by
    intro y
    have hc : ContinuousWithinAt (fun s => u s y + ε * (1 + s)) (Ico 0 t₀) t₀ :=
      (((continuousOn_slice hcont y).add
        ((continuous_const.mul (continuous_const.add continuous_id)).continuousOn))
        t₀ ht₀).mono hsub
    have := right_nhdsWithin_Ico_neBot ht₀pos
    exact ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun s hs => (hbefore s hs y).le)
  have hzero : u t₀ x₀ + ε * (1 + t₀) = 0 := le_antisymm hv₀ (hat x₀)
  -- So `x₀` is a negative spatial minimum of `u(t₀, ·)`.
  have hneg₀ : u t₀ x₀ < 0 := by nlinarith
  have hmin₀ : ∀ y : X, u t₀ x₀ ≤ u t₀ y := fun y => by linarith [hat y]
  have hut := hcontact t₀ ⟨ht₀pos, ht₀.2⟩ x₀ hneg₀ hmin₀
  -- The left derivative of the barrier at `t₀` is `≤ 0`, but it equals `ut + ε > 0`.
  have hd : HasDerivWithinAt (fun s => u s x₀ + ε * (1 + s)) (ut t₀ x₀ + ε) (Icc 0 t₀) t₀ := by
    have h1 := ((hasDerivAt_id t₀).const_add 1).const_mul ε
    simp only [mul_one] at h1
    exact ((hderiv t₀ ⟨ht₀pos, ht₀.2⟩ x₀).mono (Icc_subset_Icc_right ht₀.2)).add
      h1.hasDerivWithinAt
  have hlocmin : IsLocalMinOn (fun s => u s x₀ + ε * (1 + s)) (Icc 0 t₀) t₀ := by
    refine IsMinOn.isLocalMinOn fun s hs => ?_
    rcases hs.2.lt_or_eq with h | h
    · change u t₀ x₀ + ε * (1 + t₀) ≤ u s x₀ + ε * (1 + s)
      linarith [hbefore s ⟨hs.1, h⟩ x₀]
    · simp [h]
  have hcone : (-t₀) ∈ posTangentConeAt (Icc 0 t₀) t₀ := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [add_neg_cancel, segment_eq_Icc' ]
    intro s hs
    simp only [min_eq_right ht₀pos.le, max_eq_left ht₀pos.le] at hs
    exact hs
  have hslope : 0 ≤ -t₀ * (ut t₀ x₀ + ε) := by
    simpa using hlocmin.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt hcone
  nlinarith

/-- **Weak parabolic maximum principle, first-contact form.**
Let `X` be compact and `u : ℝ → X → ℝ` jointly continuous on `[0, T] × X`, with time derivative
`ut t x` (taken within `[0, T]`, so one-sided at `t = T`) at every `t ∈ (0, T]`. Suppose that at
every point with `0 < t ≤ T` where `u(t, x) < 0` and `x` minimizes `u(t, ·)` the time derivative is
nonnegative. If `u(0, ·) ≥ 0`, then `u ≥ 0` on `[0, T] × X`.
Joint continuity is used at the first contact time and for compactness of `{u + ε(1+t) ≤ 0}`. -/
theorem nonneg_of_first_contact {X : Type*} [TopologicalSpace X] [CompactSpace X] {T : ℝ}
    {u ut : ℝ → X → ℝ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hderiv : ∀ t ∈ Ioc 0 T, ∀ x : X, HasDerivWithinAt (fun s => u s x) (ut t x) (Icc 0 T) t)
    (hcontact : ∀ t ∈ Ioc 0 T, ∀ x : X, u t x < 0 → (∀ y : X, u t x ≤ u t y) → 0 ≤ ut t x)
    (h0 : ∀ x : X, 0 ≤ u 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x : X, 0 ≤ u t x := by
  intro t ht x
  by_contra hneg
  push Not at hneg
  have h1t : 0 < 1 + t := by linarith [ht.1]
  have hε : 0 < -u t x / (2 * (1 + t)) := div_pos (by linarith) (by linarith)
  have hpos := pos_add_barrier hcont hderiv hcontact h0 hε t ht x
  have : -u t x / (2 * (1 + t)) * (1 + t) = -u t x / 2 := by field_simp
  linarith

/-- **Weak parabolic maximum principle, operator form.**
The spatial operator is kept as data: `Lu t x` is the value of the operator applied to `u(t, ·)`
at `x`. Two hypotheses are made only where `0 < t ≤ T` and `u(t, x) < 0`:
the *minimum test* `hmin` (`Lu ≥ 0` when `x` minimizes `u(t, ·)`), which for `L = Δ + ⟨b, ∇·⟩`
is the second-order test at a minimum, and the *supersolution inequality* `hsuper`
(`∂ₜu ≥ Lu`). With `u(0, ·) ≥ 0` they give `u ≥ 0` on `[0, T] × X`.
On a domain with boundary, take `X` to be the closure: if `u ≥ 0` on the boundary, every negative
minimum is interior, so the minimum test is needed only at interior points. -/
theorem nonneg_of_supersolution {X : Type*} [TopologicalSpace X] [CompactSpace X] {T : ℝ}
    {u ut Lu : ℝ → X → ℝ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hderiv : ∀ t ∈ Ioc 0 T, ∀ x : X, HasDerivWithinAt (fun s => u s x) (ut t x) (Icc 0 T) t)
    (hmin : ∀ t ∈ Ioc 0 T, ∀ x : X, u t x < 0 → (∀ y : X, u t x ≤ u t y) → 0 ≤ Lu t x)
    (hsuper : ∀ t ∈ Ioc 0 T, ∀ x : X, u t x < 0 → Lu t x ≤ ut t x)
    (h0 : ∀ x : X, 0 ≤ u 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x : X, 0 ≤ u t x :=
  nonneg_of_first_contact hcont hderiv
    (fun t ht x hx hxmin => (hmin t ht x hx hxmin).trans (hsuper t ht x hx)) h0

/-- **Weak parabolic maximum principle with a reaction term.**
Suppose `∂ₜu ≥ Lu + c u` wherever `0 < t ≤ T` and `u < 0`, where the reaction coefficient is
bounded above, `c ≤ C`, and `Lu` satisfies the minimum test. If `u(0, ·) ≥ 0` then `u ≥ 0`.
The proof applies `nonneg_of_first_contact` to `w = e^{-Ct} u`, whose time derivative is
`e^{-Ct}(∂ₜu - C u)`. At a negative minimum of `w(t, ·)` (the same as a negative minimum of
`u(t, ·)`), `∂ₜu - C u ≥ Lu + (c - C) u ≥ 0`: the minimum test bounds `Lu`, and `c ≤ C` with
`u < 0` makes `(c - C) u ≥ 0`. Only the upper bound on `c` is used. -/
theorem nonneg_of_supersolution_reaction {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {T C : ℝ} {u ut Lu c : ℝ → X → ℝ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hderiv : ∀ t ∈ Ioc 0 T, ∀ x : X, HasDerivWithinAt (fun s => u s x) (ut t x) (Icc 0 T) t)
    (hmin : ∀ t ∈ Ioc 0 T, ∀ x : X, u t x < 0 → (∀ y : X, u t x ≤ u t y) → 0 ≤ Lu t x)
    (hc : ∀ t ∈ Ioc 0 T, ∀ x : X, c t x ≤ C)
    (hsuper : ∀ t ∈ Ioc 0 T, ∀ x : X, u t x < 0 → Lu t x + c t x * u t x ≤ ut t x)
    (h0 : ∀ x : X, 0 ≤ u 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x : X, 0 ≤ u t x := by
  have hw := nonneg_of_first_contact (X := X) (T := T)
    (u := fun t x => Real.exp (-C * t) * u t x)
    (ut := fun t x => Real.exp (-C * t) * (ut t x - C * u t x))
    (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn).mul hcont)
    (by
      intro t ht x
      have he : HasDerivAt (fun s => Real.exp (-C * s)) (Real.exp (-C * t) * -C) t := by
        simpa using ((hasDerivAt_id t).const_mul (-C)).exp
      convert he.hasDerivWithinAt.mul (hderiv t ht x) using 1
      ring)
    (by
      intro t ht x hx hxmin
      have hepos := Real.exp_pos (-C * t)
      have hux : u t x < 0 := by
        by_contra h
        push Not at h
        exact absurd hx (not_lt.2 (mul_nonneg hepos.le h))
      have humin : ∀ y : X, u t x ≤ u t y := fun y => le_of_mul_le_mul_left (hxmin y) hepos
      have hL := hmin t ht x hux humin
      have hS := hsuper t ht x hux
      have hcu : C * u t x ≤ c t x * u t x :=
        mul_le_mul_of_nonpos_right (hc t ht x) hux.le
      exact mul_nonneg hepos.le (by linarith))
    (fun x => by simpa using h0 x)
  intro t ht x
  exact nonneg_of_mul_nonneg_right (by simpa [mul_comm] using hw t ht x) (Real.exp_pos _)

end RicciFlow.Analysis.WeakMaxPrinciple
