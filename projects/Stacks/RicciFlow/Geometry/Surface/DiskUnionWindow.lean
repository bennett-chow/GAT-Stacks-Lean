/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Surface.DiskUnionArea
import RicciFlow.Geometry.Surface.RadialArea

/-!
# The area–perimeter window of a union of equal disks in the plane

Source: the Cohn–Vossen lesson, polar argument (`cohn-vossen.html#polar`, page
`dg-d48ac480adad`), request #49.

Let `c i` (for `i` in a finite nonempty index set) be distinct points of the Euclidean plane
`ℝ²`. For a radius `s`, the quantity studied is the area

`A(s) = area of ⋃ᵢ {p : |p − c i| < s}`

of the union of the open `s`-disks (Lebesgue measure, Euclidean distance in coordinates). Fix a
cutoff `R` and let `ρᵢ(θ) = exitRadius (fun j ↦ c j − c i) R θ` be the radius at which the ray
from `c i` in direction `θ` leaves the nearest-centre cell of `c i`, capped at `R`. The exposed
perimeter is the length of the part of the `s`-circles that lies inside the cells:

`L(s) = ∑ᵢ ∫_{(−π, π]} (s if s < ρᵢ(θ), else 0) dθ`,

the arc-length element on the circle of radius `s` being `s dθ`.

**Theorem** (`diskUnion_window`). If `0 < a` and `b < R`, then `A` and `L` are continuous on
`[a, b]`, and `A′(s) = L(s)` for every `s ∈ (a, b)`.

No genericity is assumed: tangencies and triple points are allowed, so `A′ = L` holds through
the radii where the disks first touch. These are the first three conjuncts of
`SurfaceArea.Window` for flat disk unions, with `B = A` the area and `L` the boundary length.

The proof joins two earlier results.
1. `volume_real_diskUnion_eq_sum_polar` writes `A(s)` for `0 < s < R` as the polar sum
   `∑ᵢ ∫_{(−π,π]} ∫_0^{min(s, ρᵢ θ)} r dr dθ`. Injectivity of `c` is used here.
2. `radialArea_window` gives continuity and `B′ = L` for any polar sum of this shape, with a
   continuous bounded density and a null tie set `{θ : ρᵢ(θ) = s}`. We use the density
   `J(r) = max 0 (min R r)`, which is bounded by `R` and equals `r` for `0 ≤ r ≤ R`. Ties are
   null by `volume_exitRadius_sub_eq_zero`, since every `s ∈ [a, b]` has `0 < s < R`.
On the open interval `(0, R)` the polar sum with density `J` equals `A`, and `J(s) = s`, so the
conclusions transfer to `A` and `L`.
-/

namespace RicciFlow.Geometry.Surface

open MeasureTheory Set

/-- **Area–perimeter window for a union of equal disks.** For distinct centres `c i` in `ℝ²`
and radii in `[a, b]` with `0 < a` and `b < R`, the area `A(s)` of the union of the open
`s`-disks and the exposed perimeter `L(s) = ∑ᵢ ∫_{(−π,π]} s · 1[s < ρᵢ(θ)] dθ` are continuous on
`[a, b]`, and `A′(s) = L(s)` on `(a, b)`. Here `ρᵢ` is the exit radius of the ray from `c i`
from its nearest-centre cell, capped at `R`.

Hypotheses: injectivity of `c` gives the polar form of `A` and the null tie sets; `0 < a` and
`b < R` keep every radius of the window inside `(0, R)`, where the cap `R` is invisible and the
tie sets are null. If `b < a` the window is empty and the statement holds trivially. -/
theorem diskUnion_window {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → ℝ × ℝ)
    (hc : Function.Injective c) {a b R : ℝ} (ha : 0 < a) (hbR : b < R) :
    ContinuousOn
        (fun s : ℝ => (volume : Measure (ℝ × ℝ)).real
          {p : ℝ × ℝ | ∃ i, (p.1 - (c i).1) ^ 2 + (p.2 - (c i).2) ^ 2 < s ^ 2})
        (Icc a b) ∧
      ContinuousOn
        (fun s : ℝ => ∑ i, ∫ θ in Ioc (-Real.pi) Real.pi,
          if s < exitRadius (fun j => c j - c i) R θ then s else 0)
        (Icc a b) ∧
      ∀ s ∈ Ioo a b, HasDerivAt
        (fun s : ℝ => (volume : Measure (ℝ × ℝ)).real
          {p : ℝ × ℝ | ∃ i, (p.1 - (c i).1) ^ 2 + (p.2 - (c i).2) ^ 2 < s ^ 2})
        (∑ i, ∫ θ in Ioc (-Real.pi) Real.pi,
          if s < exitRadius (fun j => c j - c i) R θ then s else 0)
        s := by
  classical
  rcases lt_or_ge b a with hba | hab
  · -- the window is empty
    refine ⟨?_, ?_, fun s hs => absurd (hs.1.trans hs.2) (not_lt.2 hba.le)⟩ <;>
      simp [Icc_eq_empty_of_lt hba]
  have hR : 0 < R := by linarith
  have hρ : ∀ i, Measurable (exitRadius (fun j => c j - c i) R) := fun i =>
    (exitRadius_measurable_nonneg _ hR.le).1
  have hρ0 : ∀ i θ, 0 ≤ exitRadius (fun j => c j - c i) R θ := fun i =>
    (exitRadius_measurable_nonneg _ hR.le).2
  have hJ : ∀ _i : ι, Continuous (Function.uncurry fun r (_θ : ℝ) => max 0 (min R r)) :=
    fun _ => continuous_const.max (continuous_const.min continuous_fst)
  have hM : ∀ (_i : ι) (r _θ : ℝ), |max 0 (min R r)| ≤ R := fun _ r _ => by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le hR.le (min_le_left _ _)
  have ties : ∀ i, ∀ s ∈ Icc a b, volume.restrict (Ioc (-Real.pi) Real.pi)
      {θ | exitRadius (fun j => c j - c i) R θ = s} = 0 := fun i s hs =>
    nonpos_iff_eq_zero.1 <| (Measure.restrict_apply_le _ _).trans
      (volume_exitRadius_sub_eq_zero c hc i R (ha.trans_le hs.1) (hs.2.trans_lt hbR).ne).le
  obtain ⟨hB, hL, hD⟩ := radialArea_window (volume.restrict (Ioc (-Real.pi) Real.pi))
    (fun i => exitRadius (fun j => c j - c i) R) hρ hρ0
    (fun _ r _ => max 0 (min R r)) hJ R hM ties
  -- on `(0, R)` the polar density `max 0 (min R r)` is `r` where it is integrated
  have hA : ∀ s, 0 < s → s < R →
      (volume : Measure (ℝ × ℝ)).real
          {p : ℝ × ℝ | ∃ i, (p.1 - (c i).1) ^ 2 + (p.2 - (c i).2) ^ 2 < s ^ 2} =
        ∑ i, ∫ θ, (∫ r in (0 : ℝ)..min s (exitRadius (fun j => c j - c i) R θ),
          max 0 (min R r)) ∂(volume.restrict (Ioc (-Real.pi) Real.pi)) := by
    intro s hs hsR
    rw [volume_real_diskUnion_eq_sum_polar c hc hs hsR]
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Filter.Eventually.of_forall
      fun θ => intervalIntegral.integral_congr fun r hr => ?_)
    have h0 : 0 ≤ min s (exitRadius (fun j => c j - c i) R θ) := le_min hs.le (hρ0 i θ)
    rw [uIcc_of_le h0] at hr
    have hrR : r ≤ R := hr.2.trans ((min_le_left _ _).trans hsR.le)
    simp [min_eq_right hrR, max_eq_right hr.1]
  have hLeq : ∀ s, 0 < s → s < R →
      (∑ i, ∫ θ in Ioc (-Real.pi) Real.pi,
          if s < exitRadius (fun j => c j - c i) R θ then s else 0) =
        ∑ i, ∫ θ, (if s < exitRadius (fun j => c j - c i) R θ then max 0 (min R s) else 0)
          ∂(volume.restrict (Ioc (-Real.pi) Real.pi)) := by
    intro s hs hsR
    simp [min_eq_right hsR.le, max_eq_right hs.le]
  refine ⟨hB.congr fun s hs => hA s (ha.trans_le hs.1) (hs.2.trans_lt hbR),
    hL.congr fun s hs => hLeq s (ha.trans_le hs.1) (hs.2.trans_lt hbR), fun s hs => ?_⟩
  have hs0 : 0 < s := ha.trans hs.1
  have hsR : s < R := hs.2.trans hbR
  rw [hLeq s hs0 hsR]
  refine (hD s hs).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs0 hsR] with t ht
  exact hA t ht.1 ht.2

end RicciFlow.Geometry.Surface
