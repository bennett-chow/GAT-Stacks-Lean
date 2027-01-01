/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Jacobi equation in a fixed vector space: existence, uniqueness and dimension

Source: Differential Geometry Stacks Project (ricciflow.org), page `foundations/jacobi/`,
section "Existence, uniqueness and dimension".

Along a geodesic, after a parallel orthonormal frame identifies every tangent space with one
fixed space `E`, the Jacobi equation becomes the linear second-order equation
`J''(t) + R(t) J(t) = 0`, where `R(t) : E → E` is the curvature operator
`v ↦ Rm(v, γ'(t)) γ'(t)` read in the frame. Only continuity of `t ↦ R(t)` is used here.

Main results, for a Banach space `E` (in particular any finite-dimensional inner product space)
and a continuous map `R : ℝ → (E →L[ℝ] E)`:

* `linear_exists_unique`: a continuous linear first-order system `x' = A(t) x` on a Banach
  space `F` has, for every initial time `t₀` and value `x₀`, exactly one solution on all of `ℝ`.
* `jacobi_exists_unique`: for all `A B : E` there is exactly one `C²` map `J : ℝ → E` with
  `J'' = -R J`, `J(t₀) = A` and `J'(t₀) = B`.
* `exists_initialData_equiv`: the map `J ↦ (J(t₀), J'(t₀))` is a linear isomorphism from the
  space `jacobiSolutions R` of solutions onto `E × E`.
* `finrank_jacobiSolutions`: that space has dimension `2 · dim E`.
* `finrank_jacobiSolutionsVanishingAt`: the solutions with `J(t₀) = 0` form a space of
  dimension `dim E`.

Method. Write `z = (J, J')`; then `z' = M(t) z` with `M(t)(j, v) = (v, -R(t) j)`
(`jacobiSystem`). Mathlib's Picard–Lindelöf theorem gives a solution only on a short interval:
for a field bounded by `K`, of length about `1 / K`. Because the field is linear, that length
does not depend on the initial value, so one can step outward by a fixed amount (`extend_step`).
To get a fixed step on a window `[t₀ - T, t₀ + T]` we freeze `R` outside the window, which
makes it bounded (`exists_Ioo`). Finally, solutions on larger and larger windows agree on their
common domain by Gronwall uniqueness, so they patch to one solution on `ℝ` (`exists_global`).
-/

open Set Metric
open scoped NNReal

namespace RicciFlow.Geometry.Comparison.JacobiIVP

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Uniqueness on an open interval.** Two solutions of the linear system `x' = A(t) x` on
`(a, b)` that agree at one time `t₁ ∈ (a, b)` agree on all of `(a, b)`. Continuity of `A`
gives a bound `‖A t‖ ≤ C` on `[a, b]`, which is the Lipschitz constant needed for Gronwall's
inequality in Mathlib's `ODE_solution_unique_of_mem_Ioo`. -/
theorem eqOn_Ioo_of_hasDerivAt {A : ℝ → F →L[ℝ] F} (hA : Continuous A) {a b t₁ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) {x y : ℝ → F}
    (hx : ∀ t ∈ Ioo a b, HasDerivAt x (A t (x t)) t)
    (hy : ∀ t ∈ Ioo a b, HasDerivAt y (A t (y t)) t) (h : x t₁ = y t₁) :
    EqOn x y (Ioo a b) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hA.continuousOn
  have hK : ∀ t ∈ Ioo a b, LipschitzOnWith C.toNNReal (A t) univ := by
    intro t ht
    refine ((A t).lipschitzWith.weaken ?_).lipschitzOnWith
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    exact (hC t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _)
  exact ODE_solution_unique_of_mem_Ioo (v := fun t => ⇑(A t)) (s := fun _ => univ) hK ht₁
    (fun t ht => ⟨hx t ht, trivial⟩) (fun t ht => ⟨hy t ht, trivial⟩) h

variable [CompleteSpace F]

/-- **Local existence with a step independent of the initial value.** If `‖A t‖ ≤ K` for all
`t`, then from any time `t₁` and value `x₁` there is a solution of `x' = A(t) x` on the interval
of radius `δ = 1 / (2 (K + 1))` about `t₁`. This is Picard–Lindelöf on the ball of radius
`‖x₁‖ + 1` about `x₁`; there `‖A t x‖ ≤ K (2‖x₁‖ + 1)`, and `K δ ≤ 1/2` makes the time
condition `K (2‖x₁‖ + 1) δ ≤ ‖x₁‖ + 1` hold whatever `x₁` is. -/
theorem exists_local_of_norm_le {A : ℝ → F →L[ℝ] F} (hA : Continuous A) {K : ℝ≥0}
    (hK : ∀ t, ‖A t‖ ≤ K) (t₁ : ℝ) (x₁ : F) :
    ∃ y : ℝ → F, y t₁ = x₁ ∧ ∀ t ∈ Ioo (t₁ - 1 / (2 * (K + 1))) (t₁ + 1 / (2 * (K + 1))),
      HasDerivAt y (A t (y t)) t := by
  set δ : ℝ := 1 / (2 * (K + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hKδ : (K : ℝ) * δ ≤ 1 / 2 := by
    rw [hδ, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [K.2]
  have hmem : t₁ ∈ Icc (t₁ - δ) (t₁ + δ) := ⟨by linarith, by linarith⟩
  have hPL : IsPicardLindelof (fun t => ⇑(A t)) (tmin := t₁ - δ) (tmax := t₁ + δ) ⟨t₁, hmem⟩ x₁
      (‖x₁‖₊ + 1) 0 (K * (2 * ‖x₁‖₊ + 1)) K := by
    refine ⟨fun t _ => ((A t).lipschitzWith.weaken ?_).lipschitzOnWith, fun x _ => ?_,
      fun t _ x hx => ?_, ?_⟩
    · rw [← NNReal.coe_le_coe, coe_nnnorm]; exact hK t
    · exact (hA.clm_apply continuous_const).continuousOn
    · rw [mem_closedBall_iff_norm] at hx
      have hx' : ‖x‖ ≤ 2 * ‖x₁‖ + 1 := by
        have := norm_le_norm_add_norm_sub' x x₁
        push_cast at hx
        linarith
      push_cast
      calc ‖A t x‖ ≤ ‖A t‖ * ‖x‖ := (A t).le_opNorm x
        _ ≤ K * (2 * ‖x₁‖ + 1) := by gcongr; exact hK t
    · simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat, coe_nnnorm,
        NNReal.coe_one, NNReal.coe_zero, sub_zero]
      have : max (t₁ + δ - t₁) (t₁ - (t₁ - δ)) = δ := by
        rw [add_sub_cancel_left, sub_sub_cancel, max_self]
      rw [this]
      nlinarith [norm_nonneg x₁]
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα0, fun t ht => (hα t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)⟩

omit [CompleteSpace F] in
/-- **One extension step.** Suppose every initial value at every time has a solution on an
interval of fixed radius `δ`. A solution `x` on `(t₀ - T, t₀ + T)` with `T ≥ δ` extends to a
solution `z` on `(t₀ - T - δ/2, t₀ + T + δ/2)` with `z(t₀) = x(t₀)`. We start new local
solutions at `t₀ ± (T - δ/2)` with the values of `x` there; by uniqueness they agree with `x`
near those times, so the glued function is differentiable everywhere. -/
theorem extend_step {A : ℝ → F →L[ℝ] F} (hA : Continuous A) {δ : ℝ} (hδ : 0 < δ)
    (hloc : ∀ (t₁ : ℝ) (x₁ : F), ∃ y : ℝ → F, y t₁ = x₁ ∧
      ∀ t ∈ Ioo (t₁ - δ) (t₁ + δ), HasDerivAt y (A t (y t)) t)
    {t₀ T : ℝ} (hT : δ ≤ T) {x : ℝ → F}
    (hx : ∀ t ∈ Ioo (t₀ - T) (t₀ + T), HasDerivAt x (A t (x t)) t) :
    ∃ z : ℝ → F, z t₀ = x t₀ ∧
      ∀ t ∈ Ioo (t₀ - (T + δ / 2)) (t₀ + (T + δ / 2)), HasDerivAt z (A t (z t)) t := by
  set t₁ := t₀ + T - δ / 2 with ht₁
  set t₂ := t₀ - T + δ / 2 with ht₂
  obtain ⟨y₁, hy₁0, hy₁⟩ := hloc t₁ (x t₁)
  obtain ⟨y₂, hy₂0, hy₂⟩ := hloc t₂ (x t₂)
  have e₁ : EqOn x y₁ (Ioo (t₁ - δ / 2) (t₁ + δ / 2)) :=
    eqOn_Ioo_of_hasDerivAt hA ⟨by linarith, by linarith⟩
      (fun t ht => hx t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht => hy₁ t ⟨by linarith [ht.1], by linarith [ht.2]⟩) hy₁0.symm
  have e₂ : EqOn x y₂ (Ioo (t₂ - δ / 2) (t₂ + δ / 2)) :=
    eqOn_Ioo_of_hasDerivAt hA ⟨by linarith, by linarith⟩
      (fun t ht => hx t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht => hy₂ t ⟨by linarith [ht.1], by linarith [ht.2]⟩) hy₂0.symm
  set z : ℝ → F := fun t => if t₁ < t then y₁ t else if t < t₂ then y₂ t else x t with hz
  have z1 : ∀ s ∈ Ioo (t₁ - δ / 2) (t₁ + δ), z s = y₁ s := by
    intro s hs
    by_cases h : t₁ < s
    · simp [hz, h]
    · have h' : ¬ s < t₂ := by linarith [hs.1]
      simp only [hz, h, h', ite_false]
      exact e₁ ⟨hs.1, by linarith⟩
  have z2 : ∀ s ∈ Ioo (t₂ - δ) (t₂ + δ / 2), z s = y₂ s := by
    intro s hs
    have h : ¬ t₁ < s := by linarith [hs.2]
    by_cases h' : s < t₂
    · simp [hz, h, h']
    · simp only [hz, h, h', ite_false]
      exact e₂ ⟨by linarith, hs.2⟩
  have z3 : ∀ s ∈ Icc t₂ t₁, z s = x s := by
    intro s hs
    have h : ¬ t₁ < s := not_lt.2 hs.2
    have h' : ¬ s < t₂ := not_lt.2 hs.1
    simp [hz, h, h']
  refine ⟨z, z3 t₀ ⟨by linarith, by linarith⟩, fun t ht => ?_⟩
  by_cases h1 : t₁ - δ / 2 < t
  · have hmem : t ∈ Ioo (t₁ - δ / 2) (t₁ + δ) := ⟨h1, by linarith [ht.2]⟩
    rw [z1 t hmem]
    exact (hy₁ t ⟨by linarith, hmem.2⟩).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hmem.1 hmem.2) z1)
  by_cases h2 : t < t₂ + δ / 2
  · have hmem : t ∈ Ioo (t₂ - δ) (t₂ + δ / 2) := ⟨by linarith [ht.1], h2⟩
    rw [z2 t hmem]
    exact (hy₂ t ⟨hmem.1, by linarith⟩).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hmem.1 hmem.2) z2)
  · have hmem : t ∈ Ioo t₂ t₁ := ⟨by linarith, by linarith⟩
    rw [z3 t (Ioo_subset_Icc_self hmem)]
    exact (hx t ⟨by linarith, by linarith⟩).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hmem.1 hmem.2)
        fun s hs => z3 s (Ioo_subset_Icc_self hs))

omit [CompleteSpace F] in
/-- Iterating `extend_step`: with a uniform local step `δ`, there are solutions on the intervals
of radius `δ + n δ / 2` about `t₀`, for every `n`. -/
theorem exists_Ioo_of_local {A : ℝ → F →L[ℝ] F} (hA : Continuous A) {δ : ℝ} (hδ : 0 < δ)
    (hloc : ∀ (t₁ : ℝ) (x₁ : F), ∃ y : ℝ → F, y t₁ = x₁ ∧
      ∀ t ∈ Ioo (t₁ - δ) (t₁ + δ), HasDerivAt y (A t (y t)) t)
    (t₀ : ℝ) (x₀ : F) (n : ℕ) :
    ∃ x : ℝ → F, x t₀ = x₀ ∧ ∀ t ∈ Ioo (t₀ - (δ + n * (δ / 2))) (t₀ + (δ + n * (δ / 2))),
      HasDerivAt x (A t (x t)) t := by
  induction n with
  | zero => simpa using hloc t₀ x₀
  | succ n ih =>
    obtain ⟨x, hx0, hx⟩ := ih
    obtain ⟨z, hz0, hz⟩ := extend_step hA hδ hloc
      (le_add_of_nonneg_right (by positivity)) hx
    have e : δ + ((n + 1 : ℕ) : ℝ) * (δ / 2) = δ + n * (δ / 2) + δ / 2 := by push_cast; ring
    exact ⟨z, hz0.trans hx0, by rw [e]; exact hz⟩

/-- **Existence on every bounded window.** For continuous `A`, every initial value at `t₀` has a
solution on `(t₀ - T, t₀ + T)`. The coefficient `A(c(t))`, with `c` the clamp of `t` to
`[t₀ - |T|, t₀ + |T|]`, is continuous and bounded, and equals `A(t)` on the window, so the
uniform step of `exists_local_of_norm_le` and `exists_Ioo_of_local` apply to it. -/
theorem exists_Ioo {A : ℝ → F →L[ℝ] F} (hA : Continuous A) (t₀ : ℝ) (x₀ : F) (T : ℝ) :
    ∃ x : ℝ → F, x t₀ = x₀ ∧ ∀ t ∈ Ioo (t₀ - T) (t₀ + T), HasDerivAt x (A t (x t)) t := by
  set c : ℝ → ℝ := fun t => max (t₀ - |T|) (min (t₀ + |T|) t) with hc
  have hcc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hcmem : ∀ t, c t ∈ Icc (t₀ - |T|) (t₀ + |T|) := fun t =>
    ⟨le_max_left _ _, max_le (by linarith [abs_nonneg T]) (min_le_left _ _)⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := t₀ - |T|) (b := t₀ + |T|)).exists_bound_of_continuousOn
    hA.continuousOn
  have hB : Continuous (A ∘ c) := hA.comp hcc
  have hK : ∀ t, ‖(A ∘ c) t‖ ≤ C.toNNReal := fun t =>
    (hC _ (hcmem t)).trans (Real.le_coe_toNNReal C)
  set δ : ℝ := 1 / (2 * (C.toNNReal + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (|T| / (δ / 2))
  obtain ⟨x, hx0, hx⟩ := exists_Ioo_of_local hB hδ0 (exists_local_of_norm_le hB hK) t₀ x₀ n
  have hS : |T| < δ + n * (δ / 2) := by
    rw [div_lt_iff₀ (by positivity)] at hn
    linarith
  refine ⟨x, hx0, fun t ht => ?_⟩
  have hT := le_abs_self T
  have hct : c t = t := by
    simp only [hc]
    rw [min_eq_right (by linarith [ht.2]), max_eq_right (by linarith [ht.1])]
  have := hx t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simpa [hct] using this

/-- **Global existence.** For continuous `A`, every initial value at `t₀` has a solution of
`x' = A(t) x` on all of `ℝ`. We take solutions `X n` on the windows of radius `n` and set
`x(s) = X (⌈|s - t₀|⌉ + 1) (s)`; by uniqueness, near any `t` this equals one fixed `X m`. -/
theorem exists_global {A : ℝ → F →L[ℝ] F} (hA : Continuous A) (t₀ : ℝ) (x₀ : F) :
    ∃ x : ℝ → F, x t₀ = x₀ ∧ ∀ t, HasDerivAt x (A t (x t)) t := by
  choose X hX0 hX using fun n : ℕ => exists_Ioo hA t₀ x₀ n
  have agree : ∀ (m n : ℕ) (s : ℝ), |s - t₀| < m → |s - t₀| < n → X m s = X n s := by
    intro m n s hm hn
    have hmn : |s - t₀| < min (m : ℝ) n := lt_min hm hn
    have h0 : 0 < min (m : ℝ) n := lt_of_le_of_lt (abs_nonneg _) hmn
    rw [abs_sub_lt_iff] at hmn
    exact eqOn_Ioo_of_hasDerivAt hA (a := t₀ - min (m : ℝ) n) (b := t₀ + min (m : ℝ) n)
      (t₁ := t₀) ⟨by linarith, by linarith⟩
      (fun t ht => hX m t ⟨by linarith [ht.1, min_le_left (m : ℝ) n],
        by linarith [ht.2, min_le_left (m : ℝ) n]⟩)
      (fun t ht => hX n t ⟨by linarith [ht.1, min_le_right (m : ℝ) n],
        by linarith [ht.2, min_le_right (m : ℝ) n]⟩)
      ((hX0 m).trans (hX0 n).symm) ⟨by linarith, by linarith⟩
  have hN : ∀ s : ℝ, |s - t₀| < ((⌈|s - t₀|⌉₊ + 1 : ℕ) : ℝ) := fun s => by
    push_cast; linarith [Nat.le_ceil |s - t₀|]
  refine ⟨fun s => X (⌈|s - t₀|⌉₊ + 1) s, hX0 _, fun t => ?_⟩
  set m : ℕ := ⌈|t - t₀|⌉₊ + 2 with hm
  have hloc : ∀ s ∈ Ioo (t - 1) (t + 1), X (⌈|s - t₀|⌉₊ + 1) s = X m s := by
    intro s hs
    refine agree _ _ s (hN s) ?_
    have h1 : |s - t₀| ≤ |s - t| + |t - t₀| := abs_sub_le s t t₀
    have h2 : |s - t| < 1 := abs_sub_lt_iff.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [hm]; push_cast; linarith [Nat.le_ceil |t - t₀|]
  have hmem : t ∈ Ioo (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  have ht : t ∈ Ioo (t₀ - m) (t₀ + m) := by
    have := hN t
    rw [abs_sub_lt_iff] at this
    have hle : ((⌈|t - t₀|⌉₊ + 1 : ℕ) : ℝ) ≤ m := by rw [hm]; push_cast; linarith
    exact ⟨by linarith, by linarith⟩
  beta_reduce
  rw [hloc t hmem]
  exact (hX m t ht).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hmem.1 hmem.2) hloc)

/-- **Linear ODE: global existence and uniqueness.** Let `F` be a Banach space and
`A : ℝ → (F →L[ℝ] F)` continuous. For every `t₀` and `x₀` there is exactly one differentiable
`x : ℝ → F` with `x(t₀) = x₀` and `x'(t) = A(t) x(t)` for all `t`. Completeness of `F` is used
for existence (Picard iteration); continuity of `A` gives local Lipschitz bounds for both
existence and uniqueness. -/
theorem linear_exists_unique {A : ℝ → F →L[ℝ] F} (hA : Continuous A) (t₀ : ℝ) (x₀ : F) :
    ∃! x : ℝ → F, x t₀ = x₀ ∧ ∀ t, HasDerivAt x (A t (x t)) t := by
  obtain ⟨x, hx0, hx⟩ := exists_global hA t₀ x₀
  refine ⟨x, ⟨hx0, hx⟩, fun y ⟨hy0, hy⟩ => funext fun t => ?_⟩
  have hT : 0 < |t - t₀| + 1 := by positivity
  have h := abs_sub_lt_iff.1 (lt_add_one |t - t₀|)
  exact eqOn_Ioo_of_hasDerivAt hA (a := t₀ - (|t - t₀| + 1)) (b := t₀ + (|t - t₀| + 1))
    (t₁ := t₀) ⟨by linarith, by linarith⟩ (fun s _ => hy s) (fun s _ => hx s)
    (hy0.trans hx0.symm) ⟨by linarith, by linarith⟩

section Jacobi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The space of solutions of the Jacobi equation `J'' + R(t) J = 0` on `ℝ`: the maps
`J : ℝ → E` that are `C²` with `J''(t) = -R(t) J(t)` for all `t`. Sign convention: with
`R(t) v = Rm(v, γ') γ'`, positive curvature makes `R(t)` positive and bends `J` back toward
zero. It is a linear subspace of the space of all maps `ℝ → E`. -/
def jacobiSolutions (R : ℝ → E →L[ℝ] E) : Submodule ℝ (ℝ → E) where
  carrier := {J | ContDiff ℝ 2 J ∧ ∀ t, iteratedDeriv 2 J t = -(R t) (J t)}
  add_mem' := by
    rintro J K ⟨hJ, hJR⟩ ⟨hK, hKR⟩
    refine ⟨hJ.add hK, fun t => ?_⟩
    rw [iteratedDeriv_add hJ.contDiffAt hK.contDiffAt, hJR, hKR]
    simp [add_comm]
  zero_mem' := ⟨contDiff_const, fun t => by simp⟩
  smul_mem' := by
    rintro c J ⟨hJ, hJR⟩
    refine ⟨hJ.const_smul c, fun t => ?_⟩
    rw [iteratedDeriv_const_smul hJ.contDiffAt, hJR]
    simp

/-- The Jacobi fields that vanish at the time `t₀`: solutions `J ∈ jacobiSolutions R` with
`J(t₀) = 0`. (For `t₀ = 0` these are the variation fields of geodesics from one point.) -/
def jacobiSolutionsVanishingAt (R : ℝ → E →L[ℝ] E) (t₀ : ℝ) : Submodule ℝ (ℝ → E) :=
  jacobiSolutions R ⊓ LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => E) t₀)


/-- Membership in `jacobiSolutionsVanishingAt R t₀`: a solution with `J(t₀) = 0`. -/
theorem mem_jacobiSolutionsVanishingAt {R : ℝ → E →L[ℝ] E} {t₀ : ℝ} {J : ℝ → E} :
    J ∈ jacobiSolutionsVanishingAt R t₀ ↔ J ∈ jacobiSolutions R ∧ J t₀ = 0 := by
  simp [jacobiSolutionsVanishingAt]

/-- The first-order form of the Jacobi equation on `E × E`: `M(t)(j, v) = (v, -R(t) j)`, so
that `J'' = -R J` exactly when `z = (J, J')` satisfies `z' = M(t) z`. -/
def jacobiSystem (R : ℝ → E →L[ℝ] E) (t : ℝ) : E × E →L[ℝ] E × E :=
  (ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.snd ℝ E E) -
    (ContinuousLinearMap.inr ℝ E E).comp ((R t).comp (ContinuousLinearMap.fst ℝ E E))

/-- `M(t)(j, v) = (v, -R(t) j)`. -/
@[simp]
theorem jacobiSystem_apply (R : ℝ → E →L[ℝ] E) (t : ℝ) (z : E × E) :
    jacobiSystem R t z = (z.2, -(R t) z.1) := by
  simp [jacobiSystem]

/-- The first-order coefficient `M(t)` depends continuously on `t` when `R` does. -/
theorem continuous_jacobiSystem {R : ℝ → E →L[ℝ] E} (hR : Continuous R) :
    Continuous (jacobiSystem R) :=
  continuous_const.sub (continuous_const.clm_comp (hR.clm_comp continuous_const))

/-- From the first-order system to the Jacobi equation: if `z' = M(t) z` on `ℝ`, then the first
component `J = z.1` is a Jacobi field and `J' = z.2`. Continuity of `R` makes `J'' = -R J`
continuous, which upgrades `J` from twice differentiable to `C²`. -/
theorem mem_jacobiSolutions_of_hasDerivAt {R : ℝ → E →L[ℝ] E} (hR : Continuous R)
    {z : ℝ → E × E} (hz : ∀ t, HasDerivAt z (jacobiSystem R t (z t)) t) :
    (fun t => (z t).1) ∈ jacobiSolutions R ∧ deriv (fun t => (z t).1) = fun t => (z t).2 := by
  have h1 : ∀ t, HasDerivAt (fun t => (z t).1) (z t).2 t := fun t => by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t (hz t)
  have h2 : ∀ t, HasDerivAt (fun t => (z t).2) (-(R t) (z t).1) t := fun t => by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t (hz t)
  have hd1 : deriv (fun t => (z t).1) = fun t => (z t).2 := funext fun t => (h1 t).deriv
  have hd2 : deriv (fun t => (z t).2) = fun t => -(R t) (z t).1 :=
    funext fun t => (h2 t).deriv
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  refine ⟨⟨?_, fun t => ?_⟩, hd1⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv, hd1]
    refine ⟨fun t => (h1 t).differentiableAt, by simp, ?_⟩
    rw [contDiff_one_iff_deriv, hd2]
    exact ⟨fun t => (h2 t).differentiableAt, (hR.clm_apply hzc.fst).neg⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]

/-- From the Jacobi equation to the first-order system: for a Jacobi field `J`, the pair
`z = (J, J')` satisfies `z' = M(t) z`. -/
theorem hasDerivAt_of_mem_jacobiSolutions {R : ℝ → E →L[ℝ] E} {J : ℝ → E}
    (hJ : J ∈ jacobiSolutions R) (t : ℝ) :
    HasDerivAt (fun t => (J t, deriv J t)) (jacobiSystem R t (J t, deriv J t)) t := by
  obtain ⟨hJ2, hJR⟩ := hJ
  have hd : ContDiff ℝ 1 (deriv J) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hJ2
    exact hJ2.2.2
  have h2 : deriv (deriv J) t = -(R t) (J t) := by
    rw [← hJR t, iteratedDeriv_succ, iteratedDeriv_one]
  rw [jacobiSystem_apply, ← h2]
  exact ((hJ2.differentiable (by norm_num)) t).hasDerivAt.prodMk
    ((hd.differentiable (by norm_num)) t).hasDerivAt

variable [CompleteSpace E]

/-- **Jacobi fields: existence and uniqueness.** Let `E` be a Banach space (for instance a
finite-dimensional inner product space) and `R : ℝ → (E →L[ℝ] E)` continuous. For every time
`t₀` and vectors `A, B ∈ E` there is exactly one `C²` map `J : ℝ → E` with
`J''(t) = -R(t) J(t)` for all `t`, `J(t₀) = A` and `J'(t₀) = B`. This is
`linear_exists_unique` applied to the first-order system `jacobiSystem`. -/
theorem jacobi_exists_unique {R : ℝ → E →L[ℝ] E} (hR : Continuous R) (t₀ : ℝ) (A B : E) :
    ∃! J : ℝ → E, (ContDiff ℝ 2 J ∧ ∀ t, iteratedDeriv 2 J t = -(R t) (J t)) ∧
      J t₀ = A ∧ deriv J t₀ = B := by
  obtain ⟨z, ⟨hz0, hz⟩, hzu⟩ := linear_exists_unique (continuous_jacobiSystem hR) t₀ (A, B)
  obtain ⟨hmem, hd⟩ := mem_jacobiSolutions_of_hasDerivAt hR hz
  refine ⟨fun t => (z t).1, ⟨hmem, by simp [hz0], by simp [hd, hz0]⟩, ?_⟩
  rintro K ⟨hK, hK0, hK1⟩
  have := hzu (fun t => (K t, deriv K t)) ⟨by simp [hK0, hK1], hasDerivAt_of_mem_jacobiSolutions hK⟩
  funext t
  simp [← this]

/-- Two Jacobi fields with the same value and derivative at one time are equal. -/
theorem eq_of_mem_jacobiSolutions {R : ℝ → E →L[ℝ] E} (hR : Continuous R) {t₀ : ℝ}
    {J K : ℝ → E} (hJ : J ∈ jacobiSolutions R) (hK : K ∈ jacobiSolutions R)
    (h0 : J t₀ = K t₀) (h1 : deriv J t₀ = deriv K t₀) : J = K :=
  (jacobi_exists_unique hR t₀ (K t₀) (deriv K t₀)).unique ⟨hJ, h0, h1⟩ ⟨hK, rfl, rfl⟩

/-- The initial-data map `J ↦ (J(t₀), J'(t₀))` on the space of Jacobi fields. It is linear
because Jacobi fields are differentiable, so `(J + K)' = J' + K'` and `(c J)' = c J'`. -/
noncomputable def initialData (R : ℝ → E →L[ℝ] E) (t₀ : ℝ) :
    jacobiSolutions R →ₗ[ℝ] E × E where
  toFun J := ((J : ℝ → E) t₀, deriv (J : ℝ → E) t₀)
  map_add' J K := by
    have hJ := J.2.1.differentiable (by norm_num) t₀
    have hK := K.2.1.differentiable (by norm_num) t₀
    simp [deriv_add hJ hK]
  map_smul' c J := by
    have hJ := J.2.1.differentiable (by norm_num) t₀
    simp [deriv_const_smul c hJ]

/-- The initial-data map is a bijection: injective by uniqueness, surjective by existence. -/
theorem initialData_bijective {R : ℝ → E →L[ℝ] E} (hR : Continuous R) (t₀ : ℝ) :
    Function.Bijective (initialData R t₀) := by
  refine ⟨fun J K h => Subtype.ext ?_, fun p => ?_⟩
  · simp only [initialData, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at h
    exact eq_of_mem_jacobiSolutions hR J.2 K.2 h.1 h.2
  · obtain ⟨J, ⟨hJ, h0, h1⟩, -⟩ := jacobi_exists_unique hR t₀ p.1 p.2
    exact ⟨⟨J, hJ⟩, by simp [initialData, h0, h1]⟩

/-- **The solution space is `E × E`.** For continuous `R` and any `t₀`, the map
`J ↦ (J(t₀), J'(t₀))` is a linear isomorphism from `jacobiSolutions R` onto `E × E`. -/
theorem exists_initialData_equiv {R : ℝ → E →L[ℝ] E} (hR : Continuous R) (t₀ : ℝ) :
    ∃ e : jacobiSolutions R ≃ₗ[ℝ] E × E,
      ∀ J : jacobiSolutions R, e J = ((J : ℝ → E) t₀, deriv (J : ℝ → E) t₀) :=
  ⟨LinearEquiv.ofBijective _ (initialData_bijective hR t₀), fun _ => rfl⟩

/-- **Dimension count.** The space of Jacobi fields has dimension `2 · dim E` (for an
`n`-dimensional `E`, it has dimension `2n`). If `E` is infinite-dimensional, both sides are `0`
by Mathlib's convention for `Module.finrank`. -/
theorem finrank_jacobiSolutions {R : ℝ → E →L[ℝ] E} (hR : Continuous R) :
    Module.finrank ℝ (jacobiSolutions R) = 2 * Module.finrank ℝ E := by
  rw [(LinearEquiv.ofBijective _ (initialData_bijective hR 0)).finrank_eq, two_mul]
  by_cases hE : FiniteDimensional ℝ E
  · exact Module.finrank_prod
  · have hEE : ¬ FiniteDimensional ℝ (E × E) := fun h =>
      hE (Module.Finite.of_surjective (LinearMap.fst ℝ E E) LinearMap.fst_surjective)
    rw [Module.finrank_of_not_finite hE, Module.finrank_of_not_finite hEE]

/-- **Fields vanishing at one time.** The Jacobi fields with `J(t₀) = 0` form a space of
dimension `dim E`; the isomorphism is `J ↦ J'(t₀)`. -/
theorem finrank_jacobiSolutionsVanishingAt {R : ℝ → E →L[ℝ] E} (hR : Continuous R)
    (t₀ : ℝ) : Module.finrank ℝ (jacobiSolutionsVanishingAt R t₀) = Module.finrank ℝ E := by
  let L : jacobiSolutionsVanishingAt R t₀ →ₗ[ℝ] E :=
    (LinearMap.snd ℝ E E).comp ((initialData R t₀).comp
      (Submodule.inclusion (inf_le_left : jacobiSolutionsVanishingAt R t₀ ≤ _)))
  have hL : Function.Bijective L := by
    refine ⟨fun J K h => Subtype.ext ?_, fun B => ?_⟩
    · have hJ := mem_jacobiSolutionsVanishingAt.1 J.2
      have hK := mem_jacobiSolutionsVanishingAt.1 K.2
      exact eq_of_mem_jacobiSolutions hR hJ.1 hK.1 (hJ.2.trans hK.2.symm) h
    · obtain ⟨J, ⟨hJ, h0, h1⟩, -⟩ := jacobi_exists_unique hR t₀ 0 B
      exact ⟨⟨J, mem_jacobiSolutionsVanishingAt.2 ⟨hJ, h0⟩⟩, h1⟩
  exact (LinearEquiv.ofBijective L hL).finrank_eq

end Jacobi

end RicciFlow.Geometry.Comparison.JacobiIVP
