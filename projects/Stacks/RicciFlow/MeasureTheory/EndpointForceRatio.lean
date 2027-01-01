/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Endpoint forces on a segment and the maximal estimate for two measures

Source: the page "A maximal estimate for two measures",
`/geometric-measure-theory/good-centers.html` (Geometric Measure Theory, Chapter 11, §5),
items `#ends`, `#maximum`, `#theorem`, `#proof` and `#compare`.

**The example.** Take the segment `[-1, 1]` on a line, with multiplicity one. Its weight `μ` is
length, and the total variation `β` of its first variation is a unit mass at each end. For an
interior centre `x` and a radius `r`, the closed ball `[x - r, x + r]` meets the segment in an
interval of length `len x r = min 1 (x + r) - max (-1) (x - r)` and contains
`ends x r ∈ {0, 1, 2}` endpoints. The ratio `ratio x r = ends x r / len x r` is
`β(B_r(x)) / μ(B_r(x))`. Write `h = 1 - |x|` for the distance to the nearer end.

* `ends_len_piecewise` (item `#maximum`): for `r < h` no end is inside and the length is `2r`;
  for `h ≤ r < 2 - h` (here `2 - h = 1 + |x|`) one end is inside and the length is `r + h`;
  for `r ≥ 2 - h` both ends are inside and the length is `2`.
* `isGreatest_ratio` (item `#ends`): over radii `r > 0` the largest ratio is
  `max 1 (1 / (2h))`. It is attained at first contact `r = h` when `h ≤ 1/2`, and at
  `r = 2 - h` (ratio one) when `h ≥ 1/2`.
* `badSet_eq`, `volume_badSet` (item `#ends`): for `Λ ≥ 1` the centres with some ratio above
  `Λ` are the two end intervals of length `1/(2Λ)` each, with total length `1/Λ`. At `Λ = 1`
  these are the intervals `(-1, -1/2)` and `(1/2, 1)`; only the flat part `|x| ≤ 1/2` sits at
  the threshold without exceeding it.
* `badSet_eq_of_lt_one`: for `Λ < 1` every interior centre is bad (ratio one at large radii),
  so the threshold must be at least the large-radius ratio.

**The summation step** (item `#proof` and the paragraph after the fold-out `#measurable`, in
section `#bound`). `overlap_chain` proves the chain
`Λ μ(A) ≤ Λ ∑ μ(B_j) ≤ ∑ β(B_j) ≤ N β(K)` for finitely many measurable sets `B_j ⊆ K` covering
`A`, each with `Λ μ(B_j) ≤ β(B_j)`, whose indicator functions sum to at most `N` at every point
of a measurable `K`. The measures are arbitrary (values in `[0, ∞]`); `β` may be singular with
respect to `μ`, as on the segment. The selection of the balls by the Besicovitch covering lemma
(overlap `15ⁿ`, Mathlib's `Besicovitch` namespace), the countable version and the
measurability of the bad set are not proved here.

**The good-ball limit** (item `#compare`). `mass_lower_bound`: if a real function `M`
(the mass `μ(B_s(x))`) satisfies the corrected monotonicity comparison
`e^{Λ s} M(s) / (ω s^m) ≤ e^{Λ r} M(r) / (ω r^m)` for all `0 < s < r`, and
`M(s) / (ω s^m)` tends to a density `θ ≥ d` as `s ↓ 0`, then `M(r) ≥ d ω r^m e^{-Λ r}`. Here
`ω > 0` (the volume of the unit `m`-ball on the page) and `r > 0`. The comparison inequality
itself (corrected monotonicity) is a hypothesis, not proved here.
-/

namespace RicciFlow.MeasureTheory.EndpointForceRatio

open _root_.MeasureTheory

/-- The length `μ(B_r(x))` of `[-1, 1] ∩ [x - r, x + r]`, as `min 1 (x + r) - max (-1) (x - r)`.
It is the true length when `x ∈ (-1, 1)` and `r ≥ 0`. -/
noncomputable def len (x r : ℝ) : ℝ := min 1 (x + r) - max (-1) (x - r)

/-- The endpoint mass `β(B_r(x))`: the number of ends `±1` of the segment lying in the closed
ball `[x - r, x + r]` (each end carries unit mass). -/
noncomputable def ends (x r : ℝ) : ℝ :=
  (if |x + 1| ≤ r then 1 else 0) + (if |x - 1| ≤ r then 1 else 0)

/-- The ratio `β(B_r(x)) / μ(B_r(x)) = ends x r / len x r` of endpoint mass to length. -/
noncomputable def ratio (x r : ℝ) : ℝ := ends x r / len x r

/-- Piecewise values for an interior centre `x ∈ (-1, 1)`, with `h = 1 - |x|` the distance to
the nearer end and `1 + |x| = 2 - h` the distance to the farther end:
for `r < h`, no end and length `2r`; for `h ≤ r < 2 - h`, one end and length `r + h`;
for `r ≥ 2 - h`, both ends and length `2`. -/
theorem ends_len_piecewise (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (∀ r : ℝ, r < 1 - |x| → ends x r = 0 ∧ len x r = 2 * r) ∧
    (∀ r : ℝ, 1 - |x| ≤ r → r < 1 + |x| → ends x r = 1 ∧ len x r = r + (1 - |x|)) ∧
    (∀ r : ℝ, 1 + |x| ≤ r → ends x r = 2 ∧ len x r = 2) := by
  obtain ⟨h1, h2⟩ := hx
  have ha : |x + 1| = x + 1 := abs_of_pos (by linarith)
  have hb : |x - 1| = 1 - x := by rw [abs_of_neg (by linarith)]; ring
  have hlo : x ≤ |x| := le_abs_self x
  have hlo' : -x ≤ |x| := neg_le_abs x
  refine ⟨fun r hr => ?_, fun r hr hr' => ?_, fun r hr => ?_⟩
  · have c1 : ¬ x + 1 ≤ r := by linarith
    have c2 : ¬ 1 - x ≤ r := by linarith
    refine ⟨by simp only [ends, ha, hb, c1, c2, ↓reduceIte]; norm_num, ?_⟩
    unfold len
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · rcases abs_choice x with e | e
    · rw [e] at hr hr' ⊢
      have c1 : ¬ x + 1 ≤ r := by linarith
      have c2 : 1 - x ≤ r := hr
      refine ⟨by simp only [ends, ha, hb, c1, c2, ↓reduceIte]; norm_num, ?_⟩
      unfold len
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · rw [e] at hr hr' ⊢
      have c1 : x + 1 ≤ r := by linarith
      have c2 : ¬ 1 - x ≤ r := by linarith
      refine ⟨by simp only [ends, ha, hb, c1, c2, ↓reduceIte]; norm_num, ?_⟩
      unfold len
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  · have c1 : x + 1 ≤ r := by linarith
    have c2 : 1 - x ≤ r := by linarith
    refine ⟨by simp only [ends, ha, hb, c1, c2, ↓reduceIte]; norm_num, ?_⟩
    unfold len
    rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    ring

/-- The worst ball (page item `#ends`): for an interior centre `x ∈ (-1, 1)` with
`h = 1 - |x|`, the largest value of `β(B_r(x)) / μ(B_r(x))` over radii `r > 0` is
`max 1 (1 / (2h))`, and it is attained. -/
theorem isGreatest_ratio (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    IsGreatest (Set.range fun r : Set.Ioi (0 : ℝ) => ratio x r)
      (max 1 (1 / (2 * (1 - |x|)))) := by
  obtain ⟨hA, hB, hC⟩ := ends_len_piecewise x hx
  have hh : 0 < 1 - |x| := by rw [sub_pos, abs_lt]; exact ⟨hx.1, hx.2⟩
  have hx0 : 0 ≤ |x| := abs_nonneg x
  constructor
  · rcases le_or_gt (1 - |x|) (1 / 2) with h | h
    · have hle : 1 ≤ 1 / (2 * (1 - |x|)) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      refine ⟨⟨1 - |x|, hh⟩, ?_⟩
      obtain ⟨e1, e2⟩ := hB (1 - |x|) le_rfl (by linarith)
      change ratio x (1 - |x|) = _
      rw [ratio, e1, e2, max_eq_right hle, ← two_mul]
    · have hle : 1 / (2 * (1 - |x|)) ≤ 1 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      refine ⟨⟨1 + |x|, show (0 : ℝ) < 1 + |x| by positivity⟩, ?_⟩
      obtain ⟨e1, e2⟩ := hC (1 + |x|) le_rfl
      change ratio x (1 + |x|) = _
      rw [ratio, e1, e2, max_eq_left hle, div_self two_ne_zero]
  · rintro _ ⟨⟨r, hr⟩, rfl⟩
    change ratio x r ≤ _
    rcases lt_or_ge r (1 - |x|) with h1 | h1
    · obtain ⟨e1, _⟩ := hA r h1
      rw [ratio, e1, zero_div]
      exact zero_le_one.trans (le_max_left _ _)
    · rcases lt_or_ge r (1 + |x|) with h2 | h2
      · obtain ⟨e1, e2⟩ := hB r h1 h2
        rw [ratio, e1, e2]
        exact (one_div_le_one_div_of_le (by linarith) (by linarith)).trans (le_max_right _ _)
      · obtain ⟨e1, e2⟩ := hC r h2
        rw [ratio, e1, e2, div_self two_ne_zero]
        exact le_max_left _ _

/-- A centre `x ∈ (-1, 1)` has a radius with ratio above `Λ` exactly when the largest ratio
`max 1 (1 / (2h))` exceeds `Λ`. -/
private lemma exists_ratio_gt_iff (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (Λ : ℝ) :
    (∃ r > 0, Λ < ratio x r) ↔ Λ < max 1 (1 / (2 * (1 - |x|))) := by
  obtain ⟨hmem, hub⟩ := isGreatest_ratio x hx
  constructor
  · rintro ⟨r, hr, h⟩
    exact lt_of_lt_of_le h (hub (Set.mem_range_self (⟨r, hr⟩ : Set.Ioi (0 : ℝ))))
  · intro h
    obtain ⟨⟨r, hr⟩, e⟩ := hmem
    have e' : ratio x r = max 1 (1 / (2 * (1 - |x|))) := e
    exact ⟨r, hr, e' ▸ h⟩

/-- For positive `Λ` and `h`: `Λ < 1 / (2h)` if and only if `h < 1 / (2Λ)`. -/
private lemma lt_one_div_two_mul_iff {Λ h : ℝ} (hΛ : 0 < Λ) (hh : 0 < h) :
    Λ < 1 / (2 * h) ↔ h < 1 / (2 * Λ) := by
  rw [lt_div_iff₀ (by linarith), lt_div_iff₀ (by linarith),
    show Λ * (2 * h) = h * (2 * Λ) by ring]

/-- The bad set on the segment (page item `#ends`): for `Λ ≥ 1`, the interior centres having
some radius `r > 0` with `β(B_r(x)) > Λ μ(B_r(x))` are exactly the two end intervals
`(-1, -1 + 1/(2Λ))` and `(1 - 1/(2Λ), 1)`. The hypothesis `Λ ≥ 1` makes the constant
`1` in `max 1 (1/(2h))` harmless. -/
theorem badSet_eq (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    {x : ℝ | x ∈ Set.Ioo (-1 : ℝ) 1 ∧ ∃ r > 0, Λ < ratio x r} =
      Set.Ioo (-1) (-1 + 1 / (2 * Λ)) ∪ Set.Ioo (1 - 1 / (2 * Λ)) 1 := by
  have hΛ0 : 0 < Λ := by linarith
  have hc0 : 0 < 1 / (2 * Λ) := by positivity
  have hc1 : 1 / (2 * Λ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  ext x
  constructor
  · rintro ⟨hx, hr⟩
    have hh : 0 < 1 - |x| := by rw [sub_pos, abs_lt]; exact ⟨hx.1, hx.2⟩
    rw [exists_ratio_gt_iff x hx] at hr
    have h1 : Λ < 1 / (2 * (1 - |x|)) := by
      rcases lt_max_iff.mp hr with h | h
      · linarith
      · exact h
    rw [lt_one_div_two_mul_iff hΛ0 hh] at h1
    rcases abs_choice x with e | e
    · rw [e] at h1
      exact Or.inr ⟨by linarith, hx.2⟩
    · rw [e] at h1
      exact Or.inl ⟨hx.1, by linarith⟩
  · intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hx : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨h1, by linarith⟩
      have hh : 0 < 1 - |x| := by rw [sub_pos, abs_lt]; exact ⟨hx.1, hx.2⟩
      refine ⟨hx, (exists_ratio_gt_iff x hx Λ).mpr (lt_max_iff.mpr (Or.inr ?_))⟩
      rw [lt_one_div_two_mul_iff hΛ0 hh, abs_of_neg (by linarith)]
      linarith
    · have hx : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, h2⟩
      have hh : 0 < 1 - |x| := by rw [sub_pos, abs_lt]; exact ⟨hx.1, hx.2⟩
      refine ⟨hx, (exists_ratio_gt_iff x hx Λ).mpr (lt_max_iff.mpr (Or.inr ?_))⟩
      rw [lt_one_div_two_mul_iff hΛ0 hh, abs_of_pos (by linarith)]
      linarith

/-- The total length of the bad set (page item `#ends`): for `Λ ≥ 1` the interior centres with
some radius where the endpoint mass exceeds `Λ` times the length have Lebesgue measure `1/Λ`. -/
theorem volume_badSet (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    volume {x : ℝ | x ∈ Set.Ioo (-1 : ℝ) 1 ∧ ∃ r > 0, Λ < ratio x r} =
      ENNReal.ofReal (1 / Λ) := by
  have hΛ0 : 0 < Λ := by linarith
  have hc0 : 0 < 1 / (2 * Λ) := by positivity
  have hc1 : 1 / (2 * Λ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hdisj : Disjoint (Set.Ioo (-1) (-1 + 1 / (2 * Λ))) (Set.Ioo (1 - 1 / (2 * Λ)) 1) :=
    Set.disjoint_left.mpr fun a ha hb => by linarith [ha.2, hb.1]
  rw [badSet_eq Λ hΛ, measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  field_simp
  ring

/-- Contrast: below threshold one every centre is bad. For `Λ < 1`, each `x ∈ (-1, 1)` has a
radius (`r = 2`, where both ends are inside and the length is `2`) with ratio `1 > Λ`. -/
theorem badSet_eq_of_lt_one (Λ : ℝ) (hΛ : Λ < 1) :
    {x : ℝ | x ∈ Set.Ioo (-1 : ℝ) 1 ∧ ∃ r > 0, Λ < ratio x r} = Set.Ioo (-1) 1 := by
  ext x
  constructor
  · rintro ⟨hx, -⟩
    exact hx
  · intro hx
    have hax : |x| < 1 := abs_lt.mpr ⟨hx.1, hx.2⟩
    obtain ⟨e1, e2⟩ := (ends_len_piecewise x hx).2.2 2 (by linarith)
    refine ⟨hx, 2, two_pos, ?_⟩
    rw [ratio, e1, e2, div_self two_ne_zero]
    exact hΛ

/-- The summation step of the maximal estimate (page item `#proof` and the paragraph after
the fold-out `#measurable` in section `#bound`), for a finite family. Let `μ, β` be measures,
`B_j` (`j ∈ s`) measurable sets inside a measurable `K` that cover `A`,
with `Λ μ(B_j) ≤ β(B_j)` for each `j` (the selected bad balls), and suppose the indicator
functions of the `B_j` add up to at most `N` at every point of `K` (bounded overlap).
Then `Λ μ(A) ≤ Λ ∑ μ(B_j) ≤ ∑ β(B_j) ≤ N β(K)`. The first step uses the cover and subadditivity,
the second the bad-ball inequalities, the third integrates the overlap bound against `β`
(the indicator sum vanishes outside `K` since `B_j ⊆ K`). -/
theorem overlap_chain {α ι : Type*} [MeasurableSpace α] (μ β : Measure α) (s : Finset ι)
    (B : ι → Set α) (A K : Set α) (Λ N : ENNReal) (hB : ∀ j ∈ s, MeasurableSet (B j))
    (hK : MeasurableSet K) (hBK : ∀ j ∈ s, B j ⊆ K) (hA : A ⊆ ⋃ j ∈ s, B j)
    (hbad : ∀ j ∈ s, Λ * μ (B j) ≤ β (B j))
    (hN : ∀ y ∈ K, (∑ j ∈ s, (B j).indicator (1 : α → ENNReal) y) ≤ N) :
    Λ * μ A ≤ Λ * (∑ j ∈ s, μ (B j)) ∧ Λ * (∑ j ∈ s, μ (B j)) ≤ (∑ j ∈ s, β (B j)) ∧
      (∑ j ∈ s, β (B j)) ≤ N * β K := by
  refine ⟨?_, ?_, ?_⟩
  · gcongr
    exact (measure_mono hA).trans (measure_biUnion_finset_le s B)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum hbad
  · calc (∑ j ∈ s, β (B j))
        = ∫⁻ y, (∑ j ∈ s, (B j).indicator (1 : α → ENNReal) y) ∂β := by
          rw [lintegral_finsetSum s fun j hj => measurable_one.indicator (hB j hj)]
          exact Finset.sum_congr rfl fun j hj => (lintegral_indicator_one (hB j hj)).symm
      _ ≤ ∫⁻ y, K.indicator (fun _ => N) y ∂β := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ K
          · rw [Set.indicator_of_mem hy]
            exact hN y hy
          · rw [Set.indicator_of_notMem hy, Finset.sum_eq_zero fun j hj =>
              Set.indicator_of_notMem (fun hyB => hy (hBK j hj hyB)) _]
      _ = N * β K := lintegral_indicator_const hK N

/-- The good-ball lower bound by letting `s ↓ 0` (page item `#compare`). Let `M s` stand for the
mass `μ(B_s(x))`, `ω > 0` for the volume of the unit `m`-ball and `r > 0`. Assume the corrected
monotonicity comparison `e^{Λ s} M(s) / (ω s^m) ≤ e^{Λ r} M(r) / (ω r^m)` for every `0 < s < r`,
and that the mass ratio `M(s) / (ω s^m)` tends to `θ` as `s ↓ 0`, with `d ≤ θ`. Then
`M(r) ≥ d ω r^m e^{-Λ r}`. Since `e^{Λ s} → 1`, the left side of the comparison tends to `θ`;
multiplying by `ω r^m e^{-Λ r} > 0` gives the bound. No sign condition on `Λ` or `d` is needed. -/
theorem mass_lower_bound (Λ ω d θ r : ℝ) (m : ℕ) (M : ℝ → ℝ) (hω : 0 < ω) (hr : 0 < r)
    (hmono : ∀ s ∈ Set.Ioo 0 r,
      Real.exp (Λ * s) * M s / (ω * s ^ m) ≤ Real.exp (Λ * r) * M r / (ω * r ^ m))
    (hlim : Filter.Tendsto (fun s => M s / (ω * s ^ m)) (nhdsWithin 0 (Set.Ioi 0)) (nhds θ))
    (hd : d ≤ θ) :
    d * ω * r ^ m * Real.exp (-(Λ * r)) ≤ M r := by
  have he : Filter.Tendsto (fun s => Real.exp (Λ * s)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h0 : Continuous fun s : ℝ => Real.exp (Λ * s) := by fun_prop
    simpa using (h0.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim2 : Filter.Tendsto (fun s => Real.exp (Λ * s) * M s / (ω * s ^ m))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 * θ)) :=
    (he.mul hlim).congr fun s => (mul_div_assoc _ _ _).symm
  have hle : θ ≤ Real.exp (Λ * r) * M r / (ω * r ^ m) := by
    have h := le_of_tendsto hlim2
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hr) fun s hs => hmono s hs)
    rwa [one_mul] at h
  have hpos : 0 < ω * r ^ m := by positivity
  rw [le_div_iff₀ hpos] at hle
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc d * ω * r ^ m = d * (ω * r ^ m) := by ring
    _ ≤ θ * (ω * r ^ m) := mul_le_mul_of_nonneg_right hd hpos.le
    _ ≤ Real.exp (Λ * r) * M r := hle
    _ = M r * Real.exp (Λ * r) := mul_comm _ _

end RicciFlow.MeasureTheory.EndpointForceRatio
