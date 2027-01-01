/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Elementary steps in subdividing currents into small boxes

Source: Geometry and Topology Stacks Project, Geometric Measure Theory, Chapter 7, §14,
"Subdividing currents into small boxes" (`geometric-measure-theory/boxes.html`, sections
`#cut`, `#limit`, `#boundary`, `#simultaneous` and `#repeat`).

The subdivision lemma on that page cuts a weakly null sequence of integral currents `T_j`
along coordinate planes `x_ℓ = t`. Currents, mass measures and slices are not formalized
here. This file proves the real-variable and measure-theoretic steps that the proof uses.

* `cut_reading_abs_le` (`#cut`). Two opposite unit segments at `x = -h` and `x = h` read a
  one-form `α = P dx + Q dy` as `T_h(α) = ∫₀¹ (Q(-h,y) - Q(h,y)) dy`. If `|∂ₓQ| ≤ L`
  everywhere, then `|T_h(α)| ≤ 2 h L` (mean value theorem in `x`, then integrate in `y`).
* `countable_charged_levels`, `exists_uncharged_level` (`#limit`). For an s-finite measure
  `ν` on `ℝⁿ` (modelled as `Fin n → ℝ`) only countably many planes `x_ℓ = t` have positive
  `ν`-measure; so every nonempty open interval `(a, b)` contains a level `t` with
  `ν {x_ℓ = t} = 0`.
* `tendsto_strip`, `tendsto_strip_zero` (`#limit`). For a finite measure `ν` and a
  measurable set `K`, the strips `F_η = K ∩ {|x_ℓ - t| ≤ η}` with `η = 1/(k+1)` satisfy
  `ν(F_η) → ν(K ∩ {x_ℓ = t})` as `k → ∞`; hence `ν(F_η) → 0` at an uncharged level.
  Only this sequence of widths is treated, not the full limit `η ↓ 0`.
* `ae_liminf_sum_lt_top`, `exists_subseq_bounded` (`#boundary`, `#simultaneous`). If
  measurable `s_{j,i} ≥ 0` (`i = 1, …, N`) satisfy `∫_I ∑ᵢ s_{j,i} ≤ M < ∞` for all `j`,
  then Fatou's lemma gives `liminf_j ∑ᵢ s_{j,i}(t) < ∞` for Lebesgue-a.e. `t ∈ I`; at such a
  `t` one subsequence `φ` and one finite bound `B` give `s_{φ(k),i}(t) ≤ B` for all `k, i`.
* `pairSeq_liminf_and_sum` (`#simultaneous`). The pairs `(j, 0)` (`j` even) and `(0, j)`
  (`j` odd) have both coordinate lower limits `0`, yet their sum `j` tends to `∞`. So the
  sum must be put inside the lower limit.
* `moved_levels_ordered`, `box_diameter_lt` (`#repeat`). Levels moved by less than `b/4`
  from the grid `c₀ + k b` stay strictly increasing with gaps in `(b/2, 3b/2)`; and a box
  with `n` side lengths in `[0, 2b]` has diagonal `√(∑ wᵢ²) ≤ √n · 2b`, which is `< ε` when
  `b < ε / (2√n)`.
-/

namespace RicciFlow.MeasureTheory.BoxSubdivisionSteps

open _root_.MeasureTheory Filter Topology
open scoped ENNReal

/-- **A cut can undo cancellation (`#cut`), the uncut reading.** Let `Q : ℝ → ℝ → ℝ` be the
`dy`-coefficient of a one-form, differentiable in `x` for each `y`, with
`|∂ₓQ(x,y)| ≤ L` everywhere. For `h ≥ 0` the two opposite unit segments at `x = -h` (up) and
`x = h` (down) read the form as `∫₀¹ (Q(-h,y) - Q(h,y)) dy`, and this has absolute value at
most `2 h L`. Proof: the mean value theorem in `x` on `[-h, h]` bounds the integrand by
`L · 2h` for each `y`; integrate over `y ∈ [0, 1]`. No integrability hypothesis is needed
(Lean's interval integral of a non-integrable function is `0`). -/
theorem cut_reading_abs_le {Q : ℝ → ℝ → ℝ} {L h : ℝ}
    (hd : ∀ x y, DifferentiableAt ℝ (fun x => Q x y) x)
    (hL : ∀ x y, |deriv (fun x => Q x y) x| ≤ L) (hh : 0 ≤ h) :
    |(∫ y in (0 : ℝ)..1, (Q (-h) y - Q h y))| ≤ 2 * h * L := by
  have hpt : ∀ y, ‖Q (-h) y - Q h y‖ ≤ 2 * h * L := by
    intro y
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun x => Q x y)
      (s := Set.univ) (fun x _ => hd x y) (fun x _ => by simpa [Real.norm_eq_abs] using hL x y)
      convex_univ (Set.mem_univ h) (Set.mem_univ (-h))
    have hdist : ‖-h - h‖ = 2 * h := by
      rw [Real.norm_eq_abs, show -h - h = -(2 * h) by ring, abs_neg, abs_of_nonneg (by linarith)]
    rw [hdist] at hmv
    calc ‖Q (-h) y - Q h y‖ ≤ L * (2 * h) := hmv
      _ = 2 * h * L := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (fun y _ => hpt y)
  simpa [Real.norm_eq_abs] using hint

/-- **Charged levels are countable (`#limit`).** For an s-finite measure `ν` on `ℝⁿ`
(written `Fin n → ℝ`) and a coordinate `ℓ`, the set of levels `t` whose plane
`{x | x ℓ = t}` has positive `ν`-measure is countable. The planes for distinct `t` are
disjoint; this is Mathlib's `Measure.countable_meas_level_set_pos` for `g x = x ℓ`. -/
theorem countable_charged_levels {n : ℕ} (ν : Measure (Fin n → ℝ)) [SFinite ν] (ℓ : Fin n) :
    {t : ℝ | 0 < ν {x | x ℓ = t}}.Countable :=
  Measure.countable_meas_level_set_pos (measurable_pi_apply ℓ)

/-- **An uncharged level in every interval (`#limit`).** For an s-finite measure `ν` on
`Fin n → ℝ`, a coordinate `ℓ` and `a < b`, some `t ∈ (a, b)` has `ν {x | x ℓ = t} = 0`.
Proof: the charged levels form a countable set (`countable_charged_levels`), which has
Lebesgue measure zero, while `(a, b)` has Lebesgue measure `b - a > 0`. -/
theorem exists_uncharged_level {n : ℕ} (ν : Measure (Fin n → ℝ)) [SFinite ν] (ℓ : Fin n)
    {a b : ℝ} (hab : a < b) : ∃ t ∈ Set.Ioo a b, ν {x | x ℓ = t} = 0 := by
  by_contra hcon
  have hsub : Set.Ioo a b ⊆ {t : ℝ | 0 < ν {x | x ℓ = t}} := by
    intro t ht
    by_contra h0
    exact hcon ⟨t, ht, nonpos_iff_eq_zero.mp (not_lt.mp h0)⟩
  have h1 := measure_mono (μ := volume) hsub
  rw [(countable_charged_levels ν ℓ).measure_zero volume, Real.volume_Ioo] at h1
  have hpos : 0 < ENNReal.ofReal (b - a) := ENNReal.ofReal_pos.mpr (by linarith)
  exact absurd h1 (not_le.mpr hpos)

/-- **Strip limit (`#limit`).** Let `ν` be a finite measure on `Fin n → ℝ`, `K` a measurable
set, `ℓ` a coordinate and `t ∈ ℝ`. The closed strips `F_η = K ∩ {x | |x ℓ - t| ≤ η}` at the
widths `η = 1/(k+1)` decrease to `K ∩ {x | x ℓ = t}`, so by continuity of the finite measure
`ν` from above, `ν(F_{1/(k+1)}) → ν(K ∩ {x ℓ = t})` as `k → ∞`. Only this sequence of widths
is treated here. -/
theorem tendsto_strip {n : ℕ} (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν]
    {K : Set (Fin n → ℝ)} (hK : MeasurableSet K) (ℓ : Fin n) (t : ℝ) :
    Tendsto (fun k : ℕ => ν (K ∩ {x | |x ℓ - t| ≤ 1 / ((k : ℝ) + 1)})) atTop
      (𝓝 (ν (K ∩ {x | x ℓ = t}))) := by
  have hmeas : ∀ k : ℕ, MeasurableSet (K ∩ {x : Fin n → ℝ | |x ℓ - t| ≤ 1 / ((k : ℝ) + 1)}) :=
    fun k => hK.inter (measurableSet_le (by fun_prop) measurable_const)
  have hanti : Antitone (fun k : ℕ => K ∩ {x : Fin n → ℝ | |x ℓ - t| ≤ 1 / ((k : ℝ) + 1)}) :=
    fun k m hkm x hx => ⟨hx.1, show |x ℓ - t| ≤ 1 / ((k : ℝ) + 1) from
      le_trans hx.2 (Nat.one_div_le_one_div hkm)⟩
  have hinter : (⋂ k : ℕ, K ∩ {x : Fin n → ℝ | |x ℓ - t| ≤ 1 / ((k : ℝ) + 1)}) =
      K ∩ {x | x ℓ = t} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hx
      have h0 : |x ℓ - t| = 0 := by
        by_contra hne
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne))
        exact absurd (hx k).2 (not_le.mpr hk)
      exact ⟨(hx 0).1, sub_eq_zero.mp (abs_eq_zero.mp h0)⟩
    · rintro ⟨hxK, hx⟩ k
      refine ⟨hxK, ?_⟩
      rw [hx, sub_self, abs_zero]
      positivity
  have h := tendsto_measure_iInter_atTop (μ := ν) (fun k => (hmeas k).nullMeasurableSet) hanti
    ⟨0, measure_ne_top ν _⟩
  rw [hinter] at h
  exact h

/-- **Strip limit at an uncharged level (`#limit`).** If moreover the plane `{x | x ℓ = t}`
is `ν`-null, then `ν(K ∩ {|x ℓ - t| ≤ 1/(k+1)}) → 0`. This is `tendsto_strip`, since
`K ∩ {x ℓ = t}` is contained in the null plane. -/
theorem tendsto_strip_zero {n : ℕ} (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν]
    {K : Set (Fin n → ℝ)} (hK : MeasurableSet K) (ℓ : Fin n) (t : ℝ)
    (hν : ν {x | x ℓ = t} = 0) :
    Tendsto (fun k : ℕ => ν (K ∩ {x | |x ℓ - t| ≤ 1 / ((k : ℝ) + 1)})) atTop (𝓝 0) := by
  have h := tendsto_strip ν hK ℓ t
  rwa [measure_mono_null Set.inter_subset_right hν] at h

/-- **Fatou selection of a level (`#boundary`, `#simultaneous`).** Let
`s j i : ℝ → [0, ∞]` (`j ∈ ℕ`, `i ∈ Fin N`) be measurable, think of `s j i t` as the slice
mass of the `i`-th piece of `T_j` at level `t`, and suppose
`∫_I (∑ᵢ s j i t) dt ≤ M` for every `j`, with `M < ∞`. Then for Lebesgue-almost every
`t ∈ I`, `liminf_j ∑ᵢ s j i t < ∞`. Proof: Fatou's lemma (`lintegral_liminf_le`) bounds
`∫_I liminf_j ∑ᵢ s j i` by `liminf_j ∫_I ∑ᵢ s j i ≤ M < ∞`, and a measurable function with
finite integral is a.e. finite. The set `I` need not be measurable. -/
theorem ae_liminf_sum_lt_top {N : ℕ} {s : ℕ → Fin N → ℝ → ℝ≥0∞}
    (hs : ∀ j i, Measurable (s j i)) {I : Set ℝ} {M : ℝ≥0∞} (hM : M < ⊤)
    (hbound : ∀ j, (∫⁻ t in I, (∑ i, s j i t)) ≤ M) :
    ∀ᵐ t ∂(volume.restrict I), liminf (fun j => (∑ i, s j i t)) atTop < ⊤ := by
  have hmeas : ∀ j, Measurable (fun t => ∑ i, s j i t) :=
    fun j => Finset.measurable_sum _ fun i _ => hs j i
  have hfatou := lintegral_liminf_le (μ := volume.restrict I) (u := atTop) hmeas
  have hlim : liminf (fun j => ∫⁻ t in I, (∑ i, s j i t)) atTop ≤ M :=
    liminf_le_of_frequently_le' (Frequently.of_forall hbound)
  exact ae_lt_top (Measurable.liminf hmeas) (lt_of_le_of_lt (hfatou.trans hlim) hM).ne

/-- **One subsequence for all pieces (`#simultaneous`).** If `u j i ∈ [0, ∞]`
(`i ∈ Fin N`) satisfy `liminf_j ∑ᵢ u j i < ∞`, then there are a strictly increasing
`φ : ℕ → ℕ` and a finite `B` with `u (φ k) i ≤ B` for all `k` and all `i`. Proof: pick
`B` strictly between the lower limit and `∞`; infinitely many `j` have `∑ᵢ u j i < B`;
extract them as `φ`; each summand is at most the sum because all terms are `≥ 0`. -/
theorem exists_subseq_bounded {N : ℕ} {u : ℕ → Fin N → ℝ≥0∞}
    (h : liminf (fun j => (∑ i, u j i)) atTop < ⊤) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ k i, u (φ k) i ≤ B := by
  obtain ⟨B, hlt, hB⟩ := exists_between h
  have hfreq : ∃ᶠ j in atTop, (∑ i, u j i) < B :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
  obtain ⟨φ, hφ, hφB⟩ := extraction_of_frequently_atTop hfreq
  refine ⟨φ, hφ, B, hB, fun k i => ?_⟩
  exact (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)).trans (hφB k).le

/-- The pairs of `#simultaneous`: `(j, 0)` for even `j` and `(0, j)` for odd `j`, in
`[0, ∞] × [0, ∞]`. -/
noncomputable def pairSeq (j : ℕ) : ℝ≥0∞ × ℝ≥0∞ :=
  if Even j then ((j : ℝ≥0∞), 0) else (0, (j : ℝ≥0∞))

/-- **Why the sum goes inside the lower limit (`#simultaneous`).** For `pairSeq`, each
coordinate has lower limit `0` (it vanishes along the odd, resp. even, indices), but the sum
of the two coordinates equals `j` and tends to `∞`. So no subsequence bounds the sum,
although each coordinate separately has finite lower limit. -/
theorem pairSeq_liminf_and_sum :
    liminf (fun j => (pairSeq j).1) atTop = 0 ∧ liminf (fun j => (pairSeq j).2) atTop = 0 ∧
      Tendsto (fun j => (pairSeq j).1 + (pairSeq j).2) atTop (𝓝 ⊤) := by
  refine ⟨?_, ?_, ?_⟩
  · refine le_antisymm (liminf_le_of_frequently_le' ?_) zero_le
    refine frequently_atTop.mpr fun a => ⟨2 * a + 1, by omega, ?_⟩
    simp [pairSeq]
  · refine le_antisymm (liminf_le_of_frequently_le' ?_) zero_le
    refine frequently_atTop.mpr fun a => ⟨2 * a, by omega, ?_⟩
    simp [pairSeq]
  · have hsum : (fun j => (pairSeq j).1 + (pairSeq j).2) = fun j : ℕ => (j : ℝ≥0∞) := by
      funext j
      unfold pairSeq
      split_ifs <;> simp
    rw [hsum]
    exact ENNReal.tendsto_nat_nhds_top

/-- **Moved levels stay ordered (`#repeat`).** Let `b > 0` be the grid step and
`c₀ + k b` (`k ∈ ℕ`) the grid points. If each chosen level `d k` lies within `b/4` of
`c₀ + k b`, then consecutive levels satisfy `b/2 < d (k+1) - d k < 3b/2`; in particular
`d k < d (k+1)`, and the gap is below the page's bound `b + 2(b/4) = 3b/2 < 2b`. -/
theorem moved_levels_ordered {b c₀ : ℝ} {d : ℕ → ℝ} (hb : 0 < b)
    (hd : ∀ k : ℕ, |d k - (c₀ + k * b)| < b / 4) (k : ℕ) :
    d k < d (k + 1) ∧ b / 2 < d (k + 1) - d k ∧ d (k + 1) - d k < 3 * b / 2 := by
  have h1 := abs_lt.mp (hd k)
  have h2 := abs_lt.mp (hd (k + 1))
  simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h2
  refine ⟨?_, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Small boxes (`#repeat`).** Let `w : Fin n → ℝ` be the side lengths of a box, with
`0 ≤ w i ≤ 2b`. Its diagonal (the Euclidean diameter of the box) satisfies
`√(∑ᵢ wᵢ²) ≤ √n · 2b`, and if `b < ε / (2√n)` with `ε > 0` then `√n · 2b < ε`.
The hypothesis `ε > 0` is used only when `n = 0`. -/
theorem box_diameter_lt {n : ℕ} {ε b : ℝ} {w : Fin n → ℝ} (hε : 0 < ε)
    (hb : b < ε / (2 * Real.sqrt n)) (hw0 : ∀ i, 0 ≤ w i) (hw : ∀ i, w i ≤ 2 * b) :
    Real.sqrt (∑ i, w i ^ 2) ≤ Real.sqrt n * (2 * b) ∧ Real.sqrt n * (2 * b) < ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hε]
  · have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hb0 : 0 ≤ 2 * b := (hw0 ⟨0, hn⟩).trans (hw ⟨0, hn⟩)
    constructor
    · have hsum : (∑ i, w i ^ 2) ≤ n * (2 * b) ^ 2 := by
        calc (∑ i, w i ^ 2) ≤ ∑ _i : Fin n, (2 * b) ^ 2 :=
              Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hw0 i) (hw i) 2
          _ = n * (2 * b) ^ 2 := by simp
      calc Real.sqrt (∑ i, w i ^ 2) ≤ Real.sqrt (n * (2 * b) ^ 2) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt n * (2 * b) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hb0]
    · have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt n)).mp hb
      rw [show Real.sqrt n * (2 * b) = b * (2 * Real.sqrt n) by ring]
      exact hlt

end RicciFlow.MeasureTheory.BoxSubdivisionSteps
