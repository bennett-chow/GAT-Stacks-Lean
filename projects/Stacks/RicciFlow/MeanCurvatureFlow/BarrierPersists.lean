/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact

/-! # A strict barrier persists past every first contact, and the blow-up clock

Source: *Scalar comparison at a finite singular time*, Mean Curvature Flow, curvature section,
`curvature/clock` (results "The comparison statement" and "First contact"), together with the
fixed-label maximum argument of `heat-balls/maximum`.

**First contact.** Let `M` be a compact space of labels and `u : M × [a,b) → ℝ` a continuous
function, for instance `u = |A|²` along a compact mean curvature flow. Let `z : [a,b) → ℝ` be
continuous with `u(·,a) < z(a)`. Suppose that whenever `t ∈ (a,b)` is a *first contact time*
(`u < z` on `M × [a,t)`, `u(·,t) ≤ z(t)`) and `x` is a label with `u(x,t) = z(t)`, the left time
derivative `d` of the fixed-label function `u(x,·)` at `t` and the left derivative `e` of `z` at `t`
satisfy the strict inequality `d < e`. Then `u < z` on all of `M × [a,b)`
(`barrier_persists`). The proof first fixes a violation at some time `s < b`, then minimizes
the time coordinate over the closed set of points of `M × [a,s]` where `u ≥ z`; this set
is compact because `M` is compact and `u`, `z` are jointly continuous (the whole half-open slab
`M × [a,b)` need not be compact). At the minimizer, `u(x,·) - z` reaches `0` from below, so
its left derivative is `≥ 0` (`left_deriv_nonneg_of_first_contact`). No function defined by
maximizing over labels is ever differentiated.

**The clock.** Suppose that at every spatial maximum the left time derivative of `S` is at most
`c S²` with `c > 0` (this is what `(∂ₜ - Δ)S ≤ cS²` gives, since `ΔS ≤ 0` there), and that `S` is
unbounded above on `M × [a,T)`. Then for every `t ∈ [a,T)`,
`max_M S(·,t) ≥ 1 / (c (T - t))` (`clock_comparison`). For `ε > 0` the comparison function
`z(s) = 1 / (ε + (c+ε)(T-s))` satisfies `0 < z ≤ 1/ε` and `z' = (c+ε) z² > c z²`, so if
`S(·,t) < z(t)` the barrier would persist and keep `S < 1/ε` up to `T`. Hence
`max S(·,t) ≥ z(t)` for all `ε > 0`, and letting `ε → 0` gives the bound.
-/

open Filter Set
open scoped Topology

namespace RicciFlow.MeanCurvatureFlow.BarrierPersists

/-- **Scalar first contact.** Let `f : ℝ → ℝ` have left derivative `d` at `t`, and suppose that
`f(r) ≤ f(t)` for all `r ∈ (a,t)` (for instance `f < 0` before `t` and `f(t) = 0`: the value at
`t` is reached from below). Then `d ≥ 0`. Every difference quotient `(f r - f t)/(r - t)` with
`a < r < t` has a numerator `≤ 0` and a negative denominator, hence is `≥ 0`; the hypothesis
`a < t` makes `(a,t)` a left neighbourhood of `t`, so these quotients converge to `d`. -/
theorem left_deriv_nonneg_of_first_contact (f : ℝ → ℝ) (a t d : ℝ) (hat : a < t)
    (hf : HasDerivWithinAt f d (Iio t) t) (below : ∀ r ∈ Ioo a t, f r ≤ f t) :
    0 ≤ d := by
  have lim : Tendsto (slope f t) (𝓝[<] t) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Iio t by simp)).mp hf
  apply ge_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT hat] with r hr
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (below r hr)) (sub_nonpos.mpr hr.2.le)

/-- **A strict barrier persists past every first contact.** Here `M` is a compact space of labels
(for a flow, the parameter manifold), `u x t` a real quantity at label `x` and time `t`, jointly
continuous on `M × [a,b)`, and `z` a continuous comparison function of time on `[a,b)`.
Assume `u < z` at the initial time. Assume also the *contact hypothesis*: whenever
`t ∈ (a,b)` is a first contact time, meaning `u < z` on `M × [a,t)` and `u(·,t) ≤ z(t)`, and
`x` is a label with `u(x,t) = z(t)` (so `x` is a spatial maximum of `u(·,t)`), the fixed-label
function `u(x,·)` and `z` have left derivatives `d` and `e` at `t` with `d < e`. Then `u < z` on
all of `M × [a,b)`.

Proof: if `u(p,s) ≥ z(s)` for some `s`, the set of `(y,r) ∈ M × [a,s]` with `u(y,r) ≥ z(r)` is
compact (joint continuity and compactness of `M`) and nonempty; take a point `(x,t)` of least
time. The initial inequality gives `t > a`; minimality gives `u < z` before `t`; continuity from
the left gives `u(·,t) ≤ z(t)`, hence equality at `x`. Then `u(x,·) - z` reaches `0` from below,
so its left derivative `d - e` is `≥ 0` (`left_deriv_nonneg_of_first_contact`), contradicting
`d < e`. Only the fixed label `x` is differentiated in time, never `max_M u`. -/
theorem barrier_persists {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (u : M → ℝ → ℝ) (z : ℝ → ℝ) (a b : ℝ)
    (hu : ContinuousOn (fun p : M × ℝ ↦ u p.1 p.2) (Set.univ ×ˢ Set.Ico a b))
    (hz : ContinuousOn z (Set.Ico a b))
    (start : ∀ x, u x a < z a)
    (contact : ∀ t ∈ Set.Ioo a b, (∀ y, ∀ s ∈ Set.Ico a t, u y s < z s) →
      (∀ y, u y t ≤ z t) → ∀ x, u x t = z t →
      ∃ d e : ℝ, HasDerivWithinAt (u x) d (Set.Iio t) t ∧
        HasDerivWithinAt z e (Set.Iio t) t ∧ d < e) :
    ∀ x, ∀ t ∈ Set.Ico a b, u x t < z t := by
  intro p s hs
  by_contra! bad
  -- the gap `w = u - z`, continuous on the compact slab `M × [a,s]`
  let w : M × ℝ → ℝ := fun q ↦ u q.1 q.2 - z q.2
  have slab : (univ : Set M) ×ˢ Icc a s ⊆ univ ×ˢ Ico a b :=
    fun q hq ↦ ⟨mem_univ _, hq.2.1, hq.2.2.trans_lt hs.2⟩
  have cw : ContinuousOn w (univ ×ˢ Icc a s) :=
    (hu.mono slab).sub ((hz.comp continuousOn_snd (fun q hq ↦ ⟨hq.2.1, hq.2.2⟩)).mono slab)
  -- the contact set `K = {(y,r) ∈ M × [a,s] : u y r ≥ z r}` is compact and nonempty
  let K : Set (M × ℝ) := (univ ×ˢ Icc a s) ∩ w ⁻¹' Ici 0
  have hK : IsCompact K :=
    (isCompact_univ.prod isCompact_Icc).of_isClosed_subset
      (cw.preimage_isClosed_of_isClosed (isClosed_univ.prod isClosed_Icc) isClosed_Ici)
      inter_subset_left
  have pK : (p, s) ∈ K := ⟨⟨mem_univ _, hs.1, le_rfl⟩, sub_nonneg.mpr bad⟩
  -- minimize the time coordinate over `K`
  obtain ⟨⟨x, t⟩, htK, tmin⟩ := hK.exists_isMinOn ⟨_, pK⟩ continuous_snd.continuousOn
  have hts : t ≤ s := htK.1.2.2
  have before : ∀ y, ∀ r ∈ Ico a t, u y r < z r := by
    intro y r hr
    by_contra! h
    have : (y, r) ∈ K := ⟨⟨mem_univ _, hr.1, hr.2.le.trans hts⟩, sub_nonneg.mpr h⟩
    exact absurd (tmin this) (not_le.mpr hr.2)
  have hat : a < t := by
    refine htK.1.2.1.lt_of_ne ?_
    rintro rfl
    exact absurd (sub_nonneg.mp htK.2) (not_le.mpr (start x))
  -- continuity from the left at the first contact time
  have upto : ∀ y, u y t ≤ z t := by
    intro y
    have cy : ContinuousWithinAt (fun r ↦ w (y, r)) (Iio t) t := by
      have c1 : ContinuousOn (fun r ↦ w (y, r)) (Icc a s) :=
        cw.comp (Continuous.prodMk_right y).continuousOn (fun r hr ↦ ⟨mem_univ _, hr⟩)
      exact (c1 t ⟨hat.le, hts⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioo_mem_nhdsLT hat) (fun r hr ↦ ⟨hr.1.le, hr.2.le.trans hts⟩))
    have : w (y, t) ≤ 0 := by
      apply le_of_tendsto cy
      filter_upwards [Ioo_mem_nhdsLT hat] with r hr
      exact (sub_neg.mpr (before y r ⟨hr.1.le, hr.2⟩)).le
    exact sub_nonpos.mp this
  have eq : u x t = z t := le_antisymm (upto x) (sub_nonneg.mp htK.2)
  obtain ⟨d, e, hd, he, hlt⟩ := contact t ⟨hat, hts.trans_lt hs.2⟩ before upto x eq
  have key := left_deriv_nonneg_of_first_contact (fun r ↦ u x r - z r) a t (d - e) hat
    (hd.sub he) (fun r hr ↦ by
      have := before x r ⟨hr.1.le, hr.2⟩
      simp only [eq, sub_self]
      linarith)
  linarith

/-- **Letting the error vanish.** If `(ε + (c + ε) D)⁻¹ ≤ S` for every `ε > 0`, where `c > 0` and
`D > 0` (in the application `D = T - t` is the remaining time), then `(c D)⁻¹ ≤ S`. The left side
is continuous in `ε` at `ε = 0`, where its denominator `c D` is nonzero (this is where `c > 0` and
`D > 0` are used), so the inequality passes to the limit `ε → 0⁺`. -/
theorem inv_le_of_forall_pos (S c D : ℝ) (hc : 0 < c) (hd : 0 < D)
    (h : ∀ ε : ℝ, 0 < ε → (ε + (c + ε) * D)⁻¹ ≤ S) :
    (c * D)⁻¹ ≤ S := by
  have hp : c * D ≠ 0 := (mul_pos hc hd).ne'
  have hf : ContinuousAt (fun ε : ℝ ↦ (ε + (c + ε) * D)⁻¹) 0 := by
    apply ContinuousAt.inv₀
    · exact continuousAt_id.add ((continuousAt_const.add continuousAt_id).mul continuousAt_const)
    · simpa using hp
  have hl := hf.continuousWithinAt (s := Ioi (0 : ℝ))
  have bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (ε + (c + ε) * D)⁻¹ ≤ S :=
    mem_of_superset self_mem_nhdsWithin (fun _ he ↦ h _ he)
  simpa using le_of_tendsto hl bound

/-- **The perturbed clock.** For `c > 0`, `ε > 0` and `s ≤ T` the comparison function
`z(s) = (ε + (c + ε)(T - s))⁻¹` satisfies `0 < z(s) ≤ ε⁻¹` and has derivative
`z'(s) = (c + ε) z(s)²`. The added `ε` in the denominator keeps `z` finite at `T`
(this uses `s ≤ T` and `c + ε > 0`). -/
theorem clock_barrier (c ε T s : ℝ) (hc : 0 < c) (he : 0 < ε) (hs : s ≤ T) :
    0 < (ε + (c + ε) * (T - s))⁻¹ ∧ (ε + (c + ε) * (T - s))⁻¹ ≤ ε⁻¹ ∧
    HasDerivAt (fun r ↦ (ε + (c + ε) * (T - r))⁻¹)
      ((c + ε) * ((ε + (c + ε) * (T - s))⁻¹) ^ 2) s := by
  have h : ε ≤ ε + (c + ε) * (T - s) :=
    le_add_of_nonneg_right (mul_nonneg (add_pos hc he).le (sub_nonneg.mpr hs))
  refine ⟨inv_pos.mpr (he.trans_le h), inv_anti₀ he h, ?_⟩
  have hd : HasDerivAt (fun r : ℝ ↦ ε + (c + ε) * (T - r)) ((c + ε) * (-1)) s :=
    (((hasDerivAt_id' s).const_sub T).const_mul (c + ε)).const_add ε
  convert hd.inv (ne_of_gt (he.trans_le h)) using 1
  simp only [inv_pow]
  field_simp

/-- **Clock comparison at a finite singular time.** Let `M` be compact and `S : M × [a,T) → ℝ`
jointly continuous (in the application `S = |A|²` along a compact mean curvature flow). Let
`c > 0`. Assume that at every time `s ∈ (a,T)` and every label `x` where `S(·,s)` is maximal,
the fixed-label function `S(x,·)` has a left time derivative `d ≤ c S(x,s)²`; this is what
`(∂ₜ - Δ)S ≤ cS²` gives, because `ΔS ≤ 0` at a spatial maximum. Assume that `S` is unbounded
above on `M × [a,T)`. Then for every `t ∈ [a,T)` some label `x` has
`S(x,t) ≥ 1 / (c (T - t))`; that is, `max_M S(·,t) ≥ 1 / (c (T - t))`.

Proof: `S` is bounded on the compact slab `M × [a,t]`. For `ε > 0`, the clock
`z(s) = (ε + (c + ε)(T - s))⁻¹` has `z ≤ ε⁻¹` and `z' = (c + ε) z² > c z²`
(`clock_barrier`). If `max S(·,t) < z(t)`, `barrier_persists` on `[t,T)` gives `S < z ≤ ε⁻¹`
there (at a contact, `S = z` makes the label a maximum, so `d ≤ c z² < z'`), and `S` would be
bounded on `M × [a,T)`. Hence `max S(·,t) ≥ z(t)` for every `ε > 0`; let `ε → 0`
(`inv_le_of_forall_pos`). -/
theorem clock_comparison {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (S : M → ℝ → ℝ) (a T c : ℝ) (hc : 0 < c)
    (hS : ContinuousOn (fun p : M × ℝ ↦ S p.1 p.2) (Set.univ ×ˢ Set.Ico a T))
    (rate : ∀ s ∈ Set.Ioo a T, ∀ x, (∀ y, S y s ≤ S x s) →
      ∃ d : ℝ, HasDerivWithinAt (S x) d (Set.Iio s) s ∧ d ≤ c * S x s ^ 2)
    (unbounded : ∀ K : ℝ, ∃ x, ∃ s ∈ Set.Ico a T, K < S x s) :
    ∀ t ∈ Set.Ico a T, ∃ x, (c * (T - t))⁻¹ ≤ S x t := by
  intro t ht
  -- the label space is nonempty, because `S` takes arbitrarily large values
  obtain ⟨x0, -⟩ := unbounded 0
  have hne : (univ : Set M).Nonempty := ⟨x0, mem_univ _⟩
  -- a label `xm` where `S(·,t)` is maximal
  have cslice : ContinuousOn (fun x ↦ S x t) univ :=
    hS.comp (Continuous.prodMk_left t).continuousOn (fun _ _ ↦ ⟨mem_univ _, ht⟩)
  obtain ⟨xm, -, top⟩ := isCompact_univ.exists_isMaxOn hne cslice
  refine ⟨xm, inv_le_of_forall_pos _ c (T - t) hc (sub_pos.mpr ht.2) ?_⟩
  -- `S` is bounded on the compact early slab `M × [a,t]`
  obtain ⟨B, hB⟩ := (isCompact_univ.prod isCompact_Icc :
      IsCompact ((univ : Set M) ×ˢ Icc a t)).bddAbove_image
    (hS.mono fun q hq ↦ ⟨mem_univ _, hq.2.1, hq.2.2.trans_lt ht.2⟩)
  intro ε he
  by_contra! small
  let z : ℝ → ℝ := fun r ↦ (ε + (c + ε) * (T - r))⁻¹
  have hz : ContinuousOn z (Ico t T) := fun s hs ↦
    (clock_barrier c ε T s hc he hs.2.le).2.2.continuousAt.continuousWithinAt
  -- the barrier persists from time `t` to `T`
  have persist := barrier_persists S z t T
    (hS.mono fun q hq ↦ ⟨mem_univ _, ht.1.trans hq.2.1, hq.2.2⟩) hz
    (fun x ↦ (top (mem_univ x)).trans_lt small) (by
      intro s hs _ upto x eq
      obtain ⟨d, hd, hle⟩ := rate s ⟨ht.1.trans_lt hs.1, hs.2⟩ x
        (fun y ↦ (upto y).trans eq.symm.le)
      obtain ⟨zpos, -, zder⟩ := clock_barrier c ε T s hc he hs.2.le
      refine ⟨d, _, hd, zder.hasDerivWithinAt, ?_⟩
      rw [eq] at hle
      calc d ≤ c * z s ^ 2 := hle
        _ < (c + ε) * z s ^ 2 := by gcongr; linarith)
  -- so `S < ε⁻¹` after `t`, contradicting unboundedness
  obtain ⟨x, s, hs, big⟩ := unbounded (max B ε⁻¹)
  rcases lt_or_ge s t with hst | hst
  · have : S x s ≤ B := hB ⟨(x, s), ⟨mem_univ _, hs.1, hst.le⟩, rfl⟩
    linarith [le_max_left B ε⁻¹]
  · have h1 := persist x s ⟨hst, hs.2⟩
    have h2 := (clock_barrier c ε T s hc he hs.2.le).2.1
    linarith [le_max_right B ε⁻¹]

end RicciFlow.MeanCurvatureFlow.BarrierPersists
