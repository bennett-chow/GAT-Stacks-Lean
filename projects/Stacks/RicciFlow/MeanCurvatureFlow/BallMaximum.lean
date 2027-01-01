/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import RicciFlow.Analysis.HamiltonMax

/-! # Enclosing balls and the lifetime of a flow: the maximum principle step

Source: ricciflow.org, `/threetheorems/mean-curvature-flow/heat-balls/` (the result), with
`heat-balls/maximum.html` and `heat-balls/lifetime.html`.

Let `K` be a compact topological space (the parameter manifold `M`), `E` a real inner
product space, `p ∈ E` and `m` a real number (in the application, the dimension of `M`).
Let `F(t, x) ∈ E` be a family of maps for `t ∈ [a, b)`, jointly continuous, with right time
derivative `V(t, x) = ∂ₜF(t, x)` that is jointly continuous too. Put
`u(t, x) = |F(t, x) - p|² + 2 m t`.

For a mean curvature flow `∂ₜF = H + (tangential)` of an `m`-dimensional immersion, the
second-order test at a point `x` where `|F(t, ·) - p|²` is spatially maximal gives
`0 ≥ Δ|F - p|² = 2m + 2⟨F - p, H⟩`, and the gradient `2 (dF)ᵀ (F - p)` vanishes there, so
the tangential part of the velocity is orthogonal to `F - p`. Together,
`⟨F - p, V⟩ + m ≤ 0` at every spatial maximizer. This file takes exactly that inequality
as its hypothesis `hmax`, so it applies to any flow for which the second-order test has
been carried out.

* `sq_dist_add_le`: if `F(a, ·)` lies in the closed ball `B̄_R(p)`, then
  `|F(t, x) - p|² + 2 m (t - a) ≤ R²` for all `t ∈ [a, b)` and `x`.
* `lifetime_le`: if moreover `K` is nonempty and `m > 0`, then `b - a ≤ R² / (2m)`: a flow
  starting inside `B̄_R(p)` cannot live longer than `R² / 2m`.

The proof is Hamilton's maximum trick from `RicciFlow.Analysis.HamiltonMax`: the right
derivative of `max_K u(t, ·)` is the largest `∂ₜu = 2⟨F - p, V⟩ + 2m` over maximizers of
`u(t, ·)`, which are the maximizers of `|F(t, ·) - p|`; by `hmax` it is `≤ 0`, so the maximum
is nonincreasing (`iSup_le_of_ode_comparison` with right-hand side `0`). The round sphere
`F(t, x) = √(R² - 2mt) x` shows that both bounds are sharp.
-/

open Set

namespace RicciFlow.MeanCurvatureFlow.BallMaximum

open RicciFlow.Analysis.HamiltonMax

/-- The squared distance plus the clock, `u(t, x) = |F(t, x) - p|² + 2 m t`, is jointly
continuous on `[a, b) × K` when `F` is. -/
theorem continuousOn_sqDist_add {K E : Type*} [TopologicalSpace K] [NormedAddCommGroup E]
    {F : ℝ → K → E} {p : E} {m a b : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Ico a b ×ˢ univ)) :
    ContinuousOn (Function.uncurry fun t x => ‖F t x - p‖ ^ 2 + 2 * m * t)
      (Ico a b ×ˢ univ) :=
  ((hF.sub continuousOn_const).norm.pow 2).add (continuousOn_const.mul continuousOn_fst)

/-- The right time derivative of `u(t, x) = |F(t, x) - p|² + 2 m t` is
`2 ⟨F(t, x) - p, V⟩ + 2 m`, where `V = ∂ₜF(t, x)` is the right derivative of
`s ↦ F(s, x)` at `t`. -/
theorem hasDerivWithinAt_sqDist_add {K E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : ℝ → K → E} {V : E} {p : E} {m t : ℝ} {x : K}
    (h : HasDerivWithinAt (fun s => F s x) V (Ici t) t) :
    HasDerivWithinAt (fun s => ‖F s x - p‖ ^ 2 + 2 * m * s)
      (2 * inner ℝ (F t x - p) V + 2 * m) (Ici t) t := by
  have h1 := (h.sub_const p).norm_sq
  have h2 := (hasDerivWithinAt_id t (Ici t)).const_mul (2 * m)
  convert h1.add h2 using 1
  · funext s
    simp
  · ring

/-- **The enclosing ball shrinks at the heat rate.** Let `K` be compact, `F(t, x)` jointly
continuous on `[a, b) × K` with jointly continuous right time derivative `V = ∂ₜF`. Suppose
that at every point `x` where `|F(t, ·) - p|` is maximal, `⟨F(t, x) - p, V(t, x)⟩ + m ≤ 0`
(hypothesis `hmax`, the outcome of the second-order test for mean curvature flow of an
`m`-dimensional immersion). If `F(a, ·)` lies in the closed ball `B̄_R(p)` (hypothesis `h0`),
then `|F(t, x) - p|² + 2 m (t - a) ≤ R²` for every `t ∈ [a, b)` and `x ∈ K`.

Compactness of `K` is what makes the maximum of `u = |F - p|² + 2mt` exist and have the right
derivative given by Hamilton's trick; `hmax` makes that derivative `≤ 0`. -/
theorem sq_dist_add_le {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F V : ℝ → K → E} {p : E} {m a b R : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Set.Ico a b ×ˢ Set.univ))
    (hV : ContinuousOn (Function.uncurry V) (Set.Ico a b ×ˢ Set.univ))
    (hderiv : ∀ x, ∀ t ∈ Set.Ico a b,
      HasDerivWithinAt (fun s => F s x) (V t x) (Set.Ici t) t)
    (hmax : ∀ t ∈ Set.Ico a b, ∀ x, (∀ y, ‖F t y - p‖ ≤ ‖F t x - p‖) →
      inner ℝ (F t x - p) (V t x) + m ≤ 0)
    (h0 : ∀ x, ‖F a x - p‖ ≤ R) :
    ∀ t ∈ Set.Ico a b, ∀ x, ‖F t x - p‖ ^ 2 + 2 * m * (t - a) ≤ R ^ 2 := by
  rcases isEmpty_or_nonempty K with hK | hK
  · intro t _ x
    exact isEmptyElim x
  set u : ℝ → K → ℝ := fun t x => ‖F t x - p‖ ^ 2 + 2 * m * t with hu_def
  set u' : ℝ → K → ℝ := fun t x => 2 * inner ℝ (F t x - p) (V t x) + 2 * m with hu'_def
  have hu : ContinuousOn (Function.uncurry u) (Ico a b ×ˢ univ) := continuousOn_sqDist_add hF
  have hu' : ContinuousOn (Function.uncurry u') (Ico a b ×ˢ univ) :=
    (continuousOn_const.mul ((hF.sub continuousOn_const).inner hV)).add continuousOn_const
  have hd : ∀ (x : K), ∀ t ∈ Ico a b, HasDerivWithinAt (fun s => u s x) (u' t x) (Ici t) t :=
    fun x t ht => hasDerivWithinAt_sqDist_add (hderiv x t ht)
  have hcmp := iSup_le_of_ode_comparison (F := fun _ _ => 0) (φ := fun _ => ⨆ x, u a x)
    hu hu' hd (fun _ _ _ => ⟨0, fun _ _ => (LipschitzWith.const 0).lipschitzOnWith⟩)
    continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _)
    (fun t ht x hx => by
      have hle : ∀ y, ‖F t y - p‖ ≤ ‖F t x - p‖ := by
        intro y
        have h1 : u t y ≤ u t x := hx ▸ le_ciSup (bddAbove_range_slice hu ht) y
        have h2 : ‖F t y - p‖ ^ 2 ≤ ‖F t x - p‖ ^ 2 := by
          simp only [hu_def] at h1
          linarith
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
      have := hmax t ht x hle
      simp only [hu'_def]
      linarith)
    le_rfl
  intro t ht x
  have ha : a ∈ Ico a b := ⟨le_rfl, ht.1.trans_lt ht.2⟩
  have h1 : u t x ≤ ⨆ y, u t y := le_ciSup (bddAbove_range_slice hu ht) x
  have h2 : (⨆ y, u a y) ≤ R ^ 2 + 2 * m * a := by
    refine ciSup_le fun y => ?_
    have hR : ‖F a y - p‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h0 y) 2
    simp only [hu_def]
    linarith
  have h3 := hcmp t ht
  simp only [hu_def] at h1
  linarith

/-- **The lifetime bound.** Under the hypotheses of `sq_dist_add_le`, with `K` nonempty and
`m > 0`, the time interval has length `b - a ≤ R² / (2m)`. For mean curvature flow of a
closed `m`-dimensional immersion starting inside `B̄_R(p)`, the flow dies by time `R² / 2m`.

Pick any `x ∈ K` (here `K` nonempty is used): `2m(t - a) ≤ R² - |F(t, x) - p|² ≤ R²` for
every `t < b`, and `m > 0` lets us divide. -/
theorem lifetime_le {K E : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F V : ℝ → K → E} {p : E} {m a b R : ℝ}
    (hm : 0 < m)
    (hF : ContinuousOn (Function.uncurry F) (Set.Ico a b ×ˢ Set.univ))
    (hV : ContinuousOn (Function.uncurry V) (Set.Ico a b ×ˢ Set.univ))
    (hderiv : ∀ x, ∀ t ∈ Set.Ico a b,
      HasDerivWithinAt (fun s => F s x) (V t x) (Set.Ici t) t)
    (hmax : ∀ t ∈ Set.Ico a b, ∀ x, (∀ y, ‖F t y - p‖ ≤ ‖F t x - p‖) →
      inner ℝ (F t x - p) (V t x) + m ≤ 0)
    (h0 : ∀ x, ‖F a x - p‖ ≤ R) :
    b - a ≤ R ^ 2 / (2 * m) := by
  have hbd := sq_dist_add_le hF hV hderiv hmax h0
  obtain ⟨x⟩ := ‹Nonempty K›
  have hc : 0 ≤ R ^ 2 / (2 * m) := by positivity
  by_contra hlt'
  have hlt := not_le.1 hlt'
  set t := a + (R ^ 2 / (2 * m) + (b - a)) / 2 with ht_def
  have ht : t ∈ Ico a b := ⟨by linarith, by linarith⟩
  have h1 := hbd t ht x
  have h2 : (t - a) * (2 * m) ≤ R ^ 2 := by nlinarith [sq_nonneg ‖F t x - p‖]
  have h3 : t - a ≤ R ^ 2 / (2 * m) := (le_div_iff₀ (by positivity)).2 h2
  linarith

end RicciFlow.MeanCurvatureFlow.BallMaximum
