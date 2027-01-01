/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.Compact

/-! # Hamilton's trick: the derivative of a maximum over a compact set

Source: ricciflow.org, `/threetheorems/foundations/starting-and-continuing-flow/`, the
passages `#null-direction-test`, `#curvature-ode` and `#scalar-ode-comparison`, and
`/threetheorems/foundations/evolving-metrics/#scalar-lower-barrier`.

Let `K` be a nonempty compact topological space and `a < b`. Let `u(t, x)` be a real function
on `[a, b) × K` that is jointly continuous, has a right time derivative `∂ₜu(t, x)` at every
`t ∈ [a, b)`, and whose time derivative `u'(t, x) = ∂ₜu(t, x)` is jointly continuous on
`[a, b) × K`. Put `m(t) = max_{x ∈ K} u(t, x)`, written `⨆ x, u t x`.

* `continuousOn_iSup`: `m` is continuous on `[a, b)`.
* `hasDerivWithinAt_iSup` (Hamilton's trick, Danskin's formula): at each `t ∈ [a, b)` the right
  derivative of `m` exists and equals `max {∂ₜu(t, x) : u(t, x) = m(t)}`, the largest time
  derivative among the points where the maximum is attained. In particular
  `limsup_{h ↓ 0} (m(t + h) - m(t)) / h` is at most that number. Only right derivatives
  appear: the two-sided derivative of `m` can fail to exist (for `u(t, x) = t x` on
  `K = [-1, 1]`, `m(t) = |t|`). Since `∂ₜu` is bounded on compact time intervals times `K`, `m` is
  locally Lipschitz and so differentiable almost everywhere. In applications where `u` is
  differentiable only at positive times, start at a positive time and justify the initial limit
  separately.
* `hasDerivWithinAt_iInf`: the mirror statement for `min_K u`, with the minimum over minimizers.
* `iSup_le_of_ode_comparison` (ODE comparison for a maximum): suppose
  `∂ₜu(t, x) ≤ F(t, u(t, x))` at every maximizing `x`, with `F(t, ·)` Lipschitz on bounded sets
  uniformly for `t` in compact subintervals of `[a, b)`. If `φ' = F(t, φ)` on `[a, b)` (right
  derivatives) and `m(a) ≤ φ(a)`, then `m ≤ φ` on `[a, b)`.
* `le_iInf_of_ode_comparison`: the mirror statement for minima and subsolutions.

The proof of the derivative formula follows the page. Every maximizer `x₀` at time `t` gives the
lower bound `m(s) - m(t) ≥ u(s, x₀) - u(t, x₀)`. For the upper bound, a maximizer `x_s` at a
later time `s` must stay away from the closed set where `∂ₜu(t, ·)` exceeds the claimed value by
`ε`, because `u(s, ·)` is uniformly close to `u(t, ·)`; then the one-sided mean value
inequality on `[t, s]` bounds `m(s) - m(t) ≤ u(s, x_s) - u(t, x_s)`. The comparison applies
Grönwall's inequality (`le_gronwallBound_of_liminf_deriv_right_le`) to the positive part of
`m - φ`; the Lipschitz hypothesis is what allows the nonstrict inequality `∂ₜu ≤ F`. The
continuity of `F` in `t` that the page assumes is not needed.
-/

open Set Filter Topology

namespace RicciFlow.Analysis.HamiltonMax

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

omit [CompactSpace K] in
/-- If `g` is jointly continuous on `[a, b) × K` and `t ∈ [a, b)`, then the time slice
`g t : K → ℝ` is continuous. -/
theorem continuous_slice {g : ℝ → K → ℝ} {a b t : ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Ico a b ×ˢ univ)) (ht : t ∈ Ico a b) :
    Continuous (g t) := by
  have : ContinuousOn (fun x => Function.uncurry g (t, x)) univ :=
    hg.comp (Continuous.continuousOn (by fun_prop)) (fun x _ => ⟨ht, mem_univ _⟩)
  exact continuousOn_univ.1 this

omit [CompactSpace K] in
/-- If `g` is jointly continuous on `[a, b) × K`, then for fixed `x` the function `s ↦ g s x`
is continuous on `[a, b)`. -/
theorem continuousOn_slice_time {g : ℝ → K → ℝ} {a b : ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Ico a b ×ˢ univ)) (x : K) :
    ContinuousOn (fun s => g s x) (Ico a b) :=
  hg.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs, mem_univ _⟩)

/-- Uniform continuity in time over a compact space (the tube lemma). If `g` is jointly
continuous on `[a, b) × K` with `K` compact and `t ∈ [a, b)`, then for every `ε > 0` and every
`s ∈ [a, b)` close enough to `t`, `|g(s, x) - g(t, x)| < ε` for all `x ∈ K` at once. The
compactness of `K` is used here, through `IsCompact.eventually_forall_of_forall_eventually`. -/
theorem eventually_forall_abs_sub_lt {g : ℝ → K → ℝ} {a b t ε : ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Ico a b ×ˢ univ)) (ht : t ∈ Ico a b)
    (hε : 0 < ε) : ∀ᶠ s in 𝓝[Ico a b] t, ∀ x, |g s x - g t x| < ε := by
  have hslice := continuous_slice hg ht
  have key : ∀ y ∈ (univ : Set K), ∀ᶠ z : ℝ × K in 𝓝 (t, y),
      z.1 ∈ Ico a b → |g z.1 z.2 - g t z.2| < ε := by
    intro y _
    have h1 : ContinuousWithinAt (fun z : ℝ × K => |g z.1 z.2 - g t z.2|)
        (Ico a b ×ˢ univ) (t, y) :=
      ((hg (t, y) ⟨ht, mem_univ _⟩).sub (hslice.comp continuous_snd).continuousWithinAt).abs
    have h3 : ∀ᶠ z in 𝓝[Ico a b ×ˢ univ] (t, y), |g z.1 z.2 - g t z.2| < ε :=
      h1.tendsto.eventually_lt tendsto_const_nhds (by simpa using hε)
    rw [eventually_nhdsWithin_iff] at h3
    filter_upwards [h3] with z hz hz1 using hz ⟨hz1, mem_univ _⟩
  have := isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun s y => s ∈ Ico a b → |g s y - g t y| < ε) key
  rw [eventually_nhdsWithin_iff]
  filter_upwards [this] with s hs hs1 x using hs x (mem_univ _) hs1

variable [Nonempty K]

omit [Nonempty K] in
/-- A continuous time slice of `g` on the compact space `K` is bounded above. -/
theorem bddAbove_range_slice {g : ℝ → K → ℝ} {a b t : ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Ico a b ×ˢ univ)) (ht : t ∈ Ico a b) :
    BddAbove (range (g t)) :=
  (isCompact_range (continuous_slice hg ht)).bddAbove

/-- The maximum is attained: for `t ∈ [a, b)` there is `x ∈ K` with
`g(t, x) = ⨆ y, g(t, y)`. This uses that `K` is compact and nonempty. -/
theorem exists_eq_iSup {g : ℝ → K → ℝ} {a b t : ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Ico a b ×ˢ univ)) (ht : t ∈ Ico a b) :
    ∃ x, g t x = ⨆ y, g t y := by
  obtain ⟨x, -, hx⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty (continuous_slice hg ht).continuousOn
  exact ⟨x, le_antisymm (le_ciSup (bddAbove_range_slice hg ht) x)
    (ciSup_le fun y => hx (mem_univ y))⟩

omit [TopologicalSpace K] [CompactSpace K] in
/-- If `f ≤ g + ε` pointwise and `g` is bounded above, then `sup f ≤ sup g + ε`. -/
theorem iSup_le_iSup_add {f g : K → ℝ} {ε : ℝ} (hg : BddAbove (range g))
    (h : ∀ x, f x ≤ g x + ε) : ⨆ x, f x ≤ (⨆ x, g x) + ε :=
  ciSup_le fun x => (h x).trans (by linarith [le_ciSup hg x])

/-- The maximum `m(t) = ⨆ x, u(t, x)` of a jointly continuous function on `[a, b) × K` is
continuous on `[a, b)`. Indeed `|m(s) - m(t)| ≤ sup_x |u(s, x) - u(t, x)|`, which tends to `0`
by `eventually_forall_abs_sub_lt`. -/
theorem continuousOn_iSup {u : ℝ → K → ℝ} {a b : ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Ico a b ×ˢ univ)) :
    ContinuousOn (fun s => ⨆ x, u s x) (Ico a b) := by
  intro t ht
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_forall_abs_sub_lt hu ht (half_pos hε), self_mem_nhdsWithin]
    with s hs hsI
  have h1 : ⨆ x, u s x ≤ (⨆ x, u t x) + ε / 2 :=
    iSup_le_iSup_add (bddAbove_range_slice hu ht) fun x => by linarith [(abs_lt.1 (hs x)).2]
  have h2 : ⨆ x, u t x ≤ (⨆ x, u s x) + ε / 2 :=
    iSup_le_iSup_add (bddAbove_range_slice hu hsI) fun x => by linarith [(abs_lt.1 (hs x)).1]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- A right derivative is the limit of the difference quotients `(f s - f t) / (s - t)` as
`s ↓ t`. -/
theorem hasDerivWithinAt_Ici_iff_tendsto_slope {f : ℝ → ℝ} {f' t : ℝ} :
    HasDerivWithinAt f f' (Ici t) t ↔ Tendsto (slope f t) (𝓝[>] t) (𝓝 f') := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (by simp)]

/-- **Hamilton's trick (Danskin's formula).** Let `K` be a nonempty compact space, let `u` and
its time derivative `u' = ∂ₜu` be jointly continuous on `[a, b) × K`, and let `u(·, x)` have
right derivative `u'(t, x)` at every `t ∈ [a, b)`. Then `m(t) = ⨆ x, u(t, x)` has right
derivative at `t ∈ [a, b)` equal to `sSup {u'(t, x) : u(t, x) = m(t)}`, the largest time
derivative at a maximizing point (the set of maximizers is compact and nonempty, so this
supremum is attained).

The lower bound uses only that a maximizer `x₀` with the largest `u'(t, x₀)` competes at later
times. The upper bound uses the joint continuity of `u` (maximizers at nearby later times stay
near the maximizers at `t`) and of `u'` (the mean value inequality on `[t, s]`). -/
theorem hasDerivWithinAt_iSup {u u' : ℝ → K → ℝ} {a b : ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Set.Ico a b ×ˢ Set.univ))
    (hu' : ContinuousOn (Function.uncurry u') (Set.Ico a b ×ˢ Set.univ))
    (hderiv : ∀ (x : K), ∀ t ∈ Set.Ico a b,
      HasDerivWithinAt (fun s => u s x) (u' t x) (Set.Ici t) t) :
    ∀ t ∈ Set.Ico a b,
      HasDerivWithinAt (fun s => ⨆ x, u s x)
        (sSup (u' t '' {x | u t x = ⨆ y, u t y})) (Set.Ici t) t := by
  intro t ht
  set m : ℝ → ℝ := fun s => ⨆ x, u s x with hm_def
  set S : Set K := {x | u t x = m t} with hS_def
  have hut := continuous_slice hu ht
  have hu't := continuous_slice hu' ht
  have hSc : IsCompact S := (isClosed_eq hut continuous_const).isCompact
  have hSne : S.Nonempty := exists_eq_iSup hu ht
  obtain ⟨x₀, hx₀S, hx₀⟩ := hSc.exists_sSup_image_eq hSne hu't.continuousOn
  have hx₀S' : u t x₀ = m t := hx₀S
  set M := sSup (u' t '' S) with hM_def
  have hMle : ∀ x ∈ S, u' t x ≤ M := fun x hx =>
    le_csSup (hSc.image hu't).bddAbove (mem_image_of_mem _ hx)
  have hbdd : ∀ s ∈ Ico a b, BddAbove (range (u s)) := fun s hs => bddAbove_range_slice hu hs
  have hmax : ∀ s ∈ Ico a b, ∀ x, u s x ≤ m s := fun s hs x => le_ciSup (hbdd s hs) x
  rw [hasDerivWithinAt_Ici_iff_tendsto_slope, tendsto_order]
  have hIoo : ∀ᶠ s in 𝓝[>] t, s ∈ Ioo t b := Ioo_mem_nhdsGT ht.2
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · -- lower bound: compare with the slope of `u (·) x₀`
    have h0 := hderiv x₀ t ht
    rw [hasDerivWithinAt_Ici_iff_tendsto_slope] at h0
    have h1 := h0.eventually (lt_mem_nhds (hx₀ ▸ hc))
    filter_upwards [h1, hIoo] with s hs hsI
    have hsab : s ∈ Ico a b := ⟨ht.1.trans hsI.1.le, hsI.2⟩
    have hle : u s x₀ - u t x₀ ≤ m s - m t := by
      have := hmax s hsab x₀
      linarith
    refine hs.trans_le ?_
    rw [slope_def_field, slope_def_field]
    exact div_le_div_of_nonneg_right hle (sub_nonneg.2 hsI.1.le)
  · -- upper bound
    set ε := (c - M) / 3 with hε_def
    have hε : 0 < ε := by rw [hε_def]; linarith
    -- (i) `u'` is uniformly within `ε` of `u' t` on a right neighbourhood `[t, η)`
    have hi : ∀ᶠ s in 𝓝[≥] t, s ∈ Ico a b ∧ ∀ x, |u' s x - u' t x| < ε := by
      have hle : 𝓝[≥] t ≤ 𝓝[Ico a b] t := nhdsWithin_le_of_mem
        (mem_of_superset (Ico_mem_nhdsGE ht.2) (Ico_subset_Ico_left ht.1))
      filter_upwards [hle (eventually_forall_abs_sub_lt hu' ht hε), Ico_mem_nhdsGE ht.2]
        with s hs hs'
      exact ⟨⟨ht.1.trans hs'.1, hs'.2⟩, hs⟩
    obtain ⟨η, hη, hηsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hi
    -- (ii) points where `u' t` is large are a definite amount below the maximum
    obtain ⟨δ, hδ, hC⟩ : ∃ δ > 0, ∀ x, M + ε ≤ u' t x → u t x ≤ m t - δ := by
      set C := {x | M + ε ≤ u' t x}
      have hCc : IsCompact C := (isClosed_le continuous_const hu't).isCompact
      rcases C.eq_empty_or_nonempty with hCe | hCne
      · refine ⟨1, one_pos, fun x hx => ?_⟩
        have : x ∈ C := hx
        simp [hCe] at this
      · obtain ⟨x₁, hx₁C, hx₁⟩ := hCc.exists_isMaxOn hCne hut.continuousOn
        have hx₁C' : M + ε ≤ u' t x₁ := hx₁C
        have hlt : u t x₁ < m t := by
          refine lt_of_le_of_ne (hmax t ht x₁) fun h => ?_
          have := hMle x₁ h
          linarith
        refine ⟨m t - u t x₁, sub_pos.2 hlt, fun x hx => ?_⟩
        have : u t x ≤ u t x₁ := hx₁ hx
        linarith
    -- (iii) `u` is uniformly within `δ / 2` of `u t` just to the right of `t`
    have hiii : ∀ᶠ s in 𝓝[>] t, ∀ x, |u s x - u t x| < δ / 2 :=
      nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT ht.2)
        (show Ioo t b ⊆ Ico a b from fun s hs => ⟨ht.1.trans hs.1.le, hs.2⟩))
        (eventually_forall_abs_sub_lt hu ht (half_pos hδ))
    filter_upwards [hiii, Ioo_mem_nhdsGT hη] with s hs hsη
    have hsI : s ∈ Ico a b := (hηsub ⟨hsη.1.le, hsη.2⟩).1
    obtain ⟨xs, hxs⟩ := exists_eq_iSup hu hsI
    have hxs' : u s xs = m s := hxs
    -- a maximizer at time `s` is not in the bad set
    have hxsC : u' t xs < M + ε := by
      by_contra hcon
      have h1 := hC xs (not_lt.1 hcon)
      have h2 := hmax s hsI x₀
      have h3 := (abs_lt.1 (hs xs)).2
      have h4 := (abs_lt.1 (hs x₀)).1
      linarith
    -- one-sided mean value inequality on `[t, s]`
    have hmvt : u s xs - u t xs ≤ (M + 2 * ε) * (s - t) := by
      have hsub : Icc t s ⊆ Ico a b := fun τ hτ => ⟨ht.1.trans hτ.1, hτ.2.trans_lt hsI.2⟩
      have := image_le_of_deriv_right_le_deriv_boundary (f := fun τ => u τ xs)
        (f' := fun τ => u' τ xs) (a := t) (b := s)
        ((continuousOn_slice_time hu xs).mono hsub)
        (fun τ hτ => hderiv xs τ (hsub (Ico_subset_Icc_self hτ)))
        (B := fun τ => u t xs + (M + 2 * ε) * (τ - t)) (B' := fun _ => M + 2 * ε)
        (by simp) (by fun_prop) (fun τ _ => ?_) (fun τ hτ => ?_) (right_mem_Icc.2 hsη.1.le)
      · linarith
      · simpa using (((hasDerivAt_id τ).sub_const t).const_mul (M + 2 * ε)).const_add
          (u t xs) |>.hasDerivWithinAt
      · have := (abs_lt.1 ((hηsub ⟨hτ.1, hτ.2.trans hsη.2⟩).2 xs)).2
        linarith
    have hms : m s - m t ≤ u s xs - u t xs := by
      have := hmax t ht xs
      linarith
    have hst : 0 < s - t := sub_pos.2 hsη.1
    have hlt : (M + 2 * ε) * (s - t) < c * (s - t) :=
      mul_lt_mul_of_pos_right (by linarith) hst
    rw [slope_def_field, div_lt_iff₀ hst]
    linarith

omit [TopologicalSpace K] [CompactSpace K] [Nonempty K] in
/-- For a real function on any index type, `inf f = -sup (-f)`. This converts statements
about minima into statements about maxima. -/
theorem iInf_eq_neg_iSup_neg (f : K → ℝ) : ⨅ x, f x = -⨆ x, -f x := by
  rw [iInf, iSup, Real.sInf_def, ← image_univ, ← image_univ, ← Set.image_neg_eq_neg,
    image_image]

omit [TopologicalSpace K] [CompactSpace K] [Nonempty K] in
/-- For real values, `inf (f '' S) = -sup ((-f) '' S)`. -/
theorem sInf_image_eq_neg_sSup_image_neg (f : K → ℝ) (S : Set K) :
    sInf (f '' S) = -sSup ((fun x => -f x) '' S) := by
  rw [Real.sInf_def, ← Set.image_neg_eq_neg, Set.image_image]

/-- **Hamilton's trick for a minimum.** Under the hypotheses of `hasDerivWithinAt_iSup`, the
minimum `⨅ x, u(t, x)` has right derivative at `t ∈ [a, b)` equal to
`sInf {u'(t, x) : u(t, x) = min u(t, ·)}`, the smallest time derivative at a minimizing point.
It is `hasDerivWithinAt_iSup` applied to `-u`. -/
theorem hasDerivWithinAt_iInf {u u' : ℝ → K → ℝ} {a b : ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Set.Ico a b ×ˢ Set.univ))
    (hu' : ContinuousOn (Function.uncurry u') (Set.Ico a b ×ˢ Set.univ))
    (hderiv : ∀ (x : K), ∀ t ∈ Set.Ico a b,
      HasDerivWithinAt (fun s => u s x) (u' t x) (Set.Ici t) t) :
    ∀ t ∈ Set.Ico a b,
      HasDerivWithinAt (fun s => ⨅ x, u s x)
        (sInf (u' t '' {x | u t x = ⨅ y, u t y})) (Set.Ici t) t := by
  intro t ht
  have h := hasDerivWithinAt_iSup (u := fun s x => -u s x) (u' := fun s x => -u' s x)
    hu.neg hu'.neg (fun x t ht => (hderiv x t ht).neg) t ht
  have hset : {x | -u t x = ⨆ y, -u t y} = {x | u t x = ⨅ y, u t y} := by
    ext x
    simp only [mem_ofPred_eq, iInf_eq_neg_iSup_neg (u t)]
    constructor <;> intro h <;> linarith
  have e1 : (fun s => ⨅ x, u s x) = fun s => -⨆ x, -u s x :=
    funext fun s => iInf_eq_neg_iSup_neg _
  rw [hset] at h
  rw [e1, sInf_image_eq_neg_sSup_image_neg]
  exact h.neg

/-- **ODE comparison for a maximum.** Let `u`, `u' = ∂ₜu` be as in `hasDerivWithinAt_iSup` on
`[a, b) × K`, and `m(t) = ⨆ x, u(t, x)`. Suppose that at every maximizing point,
`∂ₜu(t, x) ≤ F(t, u(t, x))` (hypothesis `hmax`). Suppose that for every `c ∈ [a, b)` and `R`,
the maps `F(t, ·)` with `t ∈ [a, c]` share one Lipschitz constant on `[-R, R]` (hypothesis
`hF`, local Lipschitz continuity in the second argument). Let `φ` be continuous on `[a, b)`
with right derivative `φ'(t) = F(t, φ(t))` there, and `m(a) ≤ φ(a)`. Then `m(t) ≤ φ(t)` for
all `t ∈ [a, b)`.

By `hasDerivWithinAt_iSup` and `hmax`, the right derivative of `m` is at most `F(t, m(t))`;
`hF` bounds `F(t, m) - F(t, φ) ≤ L |m - φ|`, and Grönwall's inequality applied to
`max (m - φ) 0`, which vanishes at `a`, shows it vanishes everywhere. Without `hF` the
statement fails, for instance for `F(t, y) = 3 y^{2/3}`, `u = t³`, `φ = 0`. -/
theorem iSup_le_of_ode_comparison {u u' : ℝ → K → ℝ} {F : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Set.Ico a b ×ˢ Set.univ))
    (hu' : ContinuousOn (Function.uncurry u') (Set.Ico a b ×ˢ Set.univ))
    (hderiv : ∀ (x : K), ∀ t ∈ Set.Ico a b,
      HasDerivWithinAt (fun s => u s x) (u' t x) (Set.Ici t) t)
    (hF : ∀ c ∈ Set.Ico a b, ∀ R : ℝ, ∃ L : NNReal,
      ∀ t ∈ Set.Icc a c, LipschitzOnWith L (F t) (Set.Icc (-R) R))
    (hφc : ContinuousOn φ (Set.Ico a b))
    (hφ : ∀ t ∈ Set.Ico a b, HasDerivWithinAt φ (F t (φ t)) (Set.Ici t) t)
    (hmax : ∀ t ∈ Set.Ico a b, ∀ (x : K), u t x = ⨆ y, u t y → u' t x ≤ F t (u t x))
    (h0 : (⨆ x, u a x) ≤ φ a) :
    ∀ t ∈ Set.Ico a b, (⨆ x, u t x) ≤ φ t := by
  intro c hc
  set m : ℝ → ℝ := fun s => ⨆ x, u s x with hm_def
  have hsub : Icc a c ⊆ Ico a b := Icc_subset_Ico_right hc.2
  have hmc : ContinuousOn m (Icc a c) := (continuousOn_iSup hu).mono hsub
  have hφc' : ContinuousOn φ (Icc a c) := hφc.mono hsub
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hmc
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hφc'
  set R := max R₁ R₂ with hR_def
  have hR : ∀ s ∈ Icc a c, m s ∈ Icc (-R) R ∧ φ s ∈ Icc (-R) R := by
    intro s hs
    have h1 := hR₁ s hs
    have h2 := hR₂ s hs
    rw [Real.norm_eq_abs, abs_le] at h1 h2
    have := le_max_left R₁ R₂
    have := le_max_right R₁ R₂
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨L, hL⟩ := hF c hc R
  have hL0 : (0 : ℝ) ≤ L := L.2
  set f : ℝ → ℝ := fun s => max (m s - φ s) 0 with hf_def
  have hfc : ContinuousOn f (Icc a c) := ContinuousOn.sup (hmc.sub hφc') continuousOn_const
  have hf' : ∀ x ∈ Ico a c, ∀ r, (L : ℝ) * f x < r →
      ∃ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (f z - f x) < r := by
    intro x hx r hr
    have hxI : x ∈ Ico a b := hsub (Ico_subset_Icc_self hx)
    have hxIcc : x ∈ Icc a c := Ico_subset_Icc_self hx
    have hD := hasDerivWithinAt_iSup hu hu' hderiv x hxI
    set D := sSup (u' x '' {y | u x y = ⨆ z, u x z}) with hD_def
    have hDle : D ≤ F x (m x) := by
      obtain ⟨y, hy⟩ := exists_eq_iSup hu hxI
      refine csSup_le ⟨_, mem_image_of_mem _ (show y ∈ {y | u x y = ⨆ z, u x z} from hy)⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have := hmax x hxI y hy
      have hy' : u x y = m x := hy
      rwa [hy'] at this
    have hg := hD.sub (hφ x hxI)
    have hLip : F x (m x) - F x (φ x) ≤ L * |m x - φ x| := by
      have := (hL x hxIcc).dist_le_mul _ (hR x hxIcc).1 _ (hR x hxIcc).2
      rw [Real.dist_eq, Real.dist_eq] at this
      linarith [le_abs_self (F x (m x) - F x (φ x))]
    rcases lt_or_ge (m x - φ x) 0 with hneg | hnn
    · -- below the barrier: `f` vanishes just to the right of `x`
      have hfx : f x = 0 := max_eq_right hneg.le
      have hcont : ContinuousWithinAt (fun s => m s - φ s) (Ioi x) x :=
        hg.continuousWithinAt.mono Ioi_subset_Ici_self
      have hev : ∀ᶠ z in 𝓝[>] x, m z - φ z < 0 :=
        hcont.tendsto.eventually_lt tendsto_const_nhds hneg
      refine Eventually.frequently ?_
      filter_upwards [hev] with z hz
      have hfz : f z = 0 := max_eq_right hz.le
      rw [hfz, hfx]
      rw [hfx] at hr
      simpa using hr
    · -- on or above the barrier: compare with the slope of `m - φ`
      have hfx : f x = m x - φ x := max_eq_left hnn
      have hr' : D - F x (φ x) < r := by
        rw [abs_of_nonneg hnn] at hLip
        rw [hfx] at hr
        linarith
      have hr0 : 0 < r := by
        rw [hfx] at hr
        nlinarith
      have hfr := hg.liminf_right_slope_le hr'
      have hpos : ∀ᶠ z in 𝓝[>] x, x < z := self_mem_nhdsWithin
      refine hfr.mp (hpos.mono fun z hz hsl => ?_)
      rw [slope_def_field] at hsl
      have hzx : 0 < z - x := sub_pos.2 hz
      rw [inv_mul_eq_div]
      rcases lt_or_ge (m z - φ z) 0 with hzneg | hznn
      · have hfz : f z = 0 := max_eq_right hzneg.le
        rw [hfz, hfx]
        have : (0 - (m x - φ x)) / (z - x) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hzx.le
        linarith
      · have hfz : f z = m z - φ z := max_eq_left hznn
        rw [hfz, hfx]
        exact hsl
  have ha : f a ≤ 0 := max_le (by linarith) le_rfl
  have key := le_gronwallBound_of_liminf_deriv_right_le (f := f)
    (f' := fun s => (L : ℝ) * f s) (δ := 0) (K := L) (ε := 0) (a := a) (b := c)
    hfc hf' ha (fun x _ => by simp) c (right_mem_Icc.2 hc.1)
  rw [gronwallBound_ε0_δ0] at key
  have : m c - φ c ≤ f c := le_max_left _ _
  linarith

/-- **ODE comparison for a minimum.** The mirror of `iSup_le_of_ode_comparison`: if
`∂ₜu(t, x) ≥ F(t, u(t, x))` at every minimizing point, `F` is locally Lipschitz in its second
argument as in `iSup_le_of_ode_comparison`, `φ' = F(t, φ)` on `[a, b)` (right derivatives)
and `φ(a) ≤ min u(a, ·)`, then `φ(t) ≤ ⨅ x, u(t, x)` on `[a, b)`. It is
`iSup_le_of_ode_comparison` applied to `-u`, `-φ` and `G(t, y) = -F(t, -y)`. -/
theorem le_iInf_of_ode_comparison {u u' : ℝ → K → ℝ} {F : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Set.Ico a b ×ˢ Set.univ))
    (hu' : ContinuousOn (Function.uncurry u') (Set.Ico a b ×ˢ Set.univ))
    (hderiv : ∀ (x : K), ∀ t ∈ Set.Ico a b,
      HasDerivWithinAt (fun s => u s x) (u' t x) (Set.Ici t) t)
    (hF : ∀ c ∈ Set.Ico a b, ∀ R : ℝ, ∃ L : NNReal,
      ∀ t ∈ Set.Icc a c, LipschitzOnWith L (F t) (Set.Icc (-R) R))
    (hφc : ContinuousOn φ (Set.Ico a b))
    (hφ : ∀ t ∈ Set.Ico a b, HasDerivWithinAt φ (F t (φ t)) (Set.Ici t) t)
    (hmin : ∀ t ∈ Set.Ico a b, ∀ (x : K), u t x = ⨅ y, u t y → F t (u t x) ≤ u' t x)
    (h0 : φ a ≤ ⨅ x, u a x) :
    ∀ t ∈ Set.Ico a b, φ t ≤ ⨅ x, u t x := by
  intro t ht
  have hG : ∀ c ∈ Set.Ico a b, ∀ R : ℝ, ∃ L : NNReal,
      ∀ t ∈ Set.Icc a c, LipschitzOnWith L (fun y => -F t (-y)) (Set.Icc (-R) R) := by
    intro c hc R
    obtain ⟨L, hL⟩ := hF c hc R
    refine ⟨L, fun s hs => LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
    have := (hL s hs).dist_le_mul (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
    rw [dist_neg_neg] at this ⊢
    exact this
  have h := iSup_le_of_ode_comparison (u := fun s x => -u s x) (u' := fun s x => -u' s x)
    (F := fun s y => -F s (-y)) (φ := fun s => -φ s) hu.neg hu'.neg
    (fun x t ht => (hderiv x t ht).neg) hG hφc.neg
    (fun s hs => by
      show HasDerivWithinAt (fun s => -φ s) (-F s (- -φ s)) (Ici s) s
      rw [neg_neg]
      exact (hφ s hs).neg) ?_ ?_ t ht
  · rw [iInf_eq_neg_iSup_neg]
    linarith
  · intro s hs x hx
    have hx' : u s x = ⨅ y, u s y := by
      rw [iInf_eq_neg_iSup_neg]
      linarith
    have := hmin s hs x hx'
    simp only [neg_neg]
    linarith
  · rw [iInf_eq_neg_iSup_neg] at h0
    linarith

end RicciFlow.Analysis.HamiltonMax
