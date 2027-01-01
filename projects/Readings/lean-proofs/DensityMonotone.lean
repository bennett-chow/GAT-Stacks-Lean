/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-! # Density from a monotone mass ratio

Source: Geometric Measure Theory, Chapter 10, §1, "The stationary monotonicity formula"
(`geometric-measure-theory/monotonicity`), paragraphs "Density at every point" and
"Why is density upper semicontinuous in the center?".

Let `μ` be a measure on a (pseudo)metric space `X`, let `m` be a real exponent and let
`U ⊆ X` be open. For a center `p` and a radius `t > 0` the *mass ratio* is
`A_p(t) = μ(B_t(p)) / t^m`, where `B_t(p)` is the **closed** ball. It is a value in
`[0, ∞]`. Call a radius `t` *admissible* at `p` if `t > 0` and `B_t(p) ⊆ U`.

The monotonicity formula for a stationary varifold says that `A_p` is nondecreasing on the
admissible radii, for every `p ∈ U`. We take exactly this as the hypothesis:
for every `p ∈ U` and `0 < s < t` with `B_t(p) ⊆ U`, `A_p(s) ≤ A_p(t)`.
Under it we prove:

* (a) the limit `Θ(p) = lim_{t ↓ 0} A_p(t)` exists in `[0, ∞]` and equals the infimum of
  `A_p` over admissible radii (`tendsto_massRatio_density`, `density_eq_iInf`); it is finite
  when `μ` is locally finite (`density_lt_top`);
* (b) the same limit is obtained with open balls (`tendsto_openMassRatio_density`): squeeze
  `μ(B_s(p)) ≤ μ(ball p t) ≤ μ(B_t(p))` for `s < t`, without any assumption that spheres
  carry no mass;
* (c) `p ↦ Θ(p)` is upper semicontinuous on `U` (`upperSemicontinuousOn_density`), by the page's
  argument: `B_t(q) ⊆ B_b(p)` for `q` near `p` and `t < b`, so
  `Θ(q) ≤ μ(B_b(p)) / t^m`, and then `t ↑ b` changes only the denominator.

Normalization. The page's density is `Θ^m(μ, p) = Θ(p) / ω_m`, with `ω_m` the volume of the
unit `m`-ball. Dividing by the positive constant `ω_m` does not affect any of the statements,
so we work with the unnormalized `Θ` throughout. No sign condition on `m` is needed.
-/

open MeasureTheory Metric Filter Topology Set

open scoped ENNReal

namespace RicciFlow.MeasureTheory.DensityMonotone

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The mass ratio `A_p(t) = μ(closedBall p t) / t^m ∈ [0, ∞]` of the closed ball of radius `t`
about `p`. It is unnormalized: the page's ratio divides further by `ω_m`. The power `t ^ m` is
the real power, positive for `t > 0`; only radii `t > 0` are ever used. -/
noncomputable def massRatio (μ : Measure X) (m : ℝ) (p : X) (t : ℝ) : ℝ≥0∞ :=
  μ (closedBall p t) / ENNReal.ofReal (t ^ m)

/-- The (unnormalized) `m`-density of `μ` at `p`: the lower limit of the closed-ball mass ratio
`A_p(t)` as `t ↓ 0`. Under the monotonicity hypothesis this lower limit is an actual limit
(`tendsto_massRatio_density`). The page's `Θ^m(μ, p)` equals `density μ m p / ω_m`. -/
noncomputable def density (μ : Measure X) (m : ℝ) (p : X) : ℝ≥0∞ :=
  liminf (massRatio μ m p) (𝓝[>] 0)

section

variable {μ : Measure X} {m : ℝ} {U : Set X} {p : X}

/-- A positive radius has a nonzero power `t ^ m` in `ℝ≥0∞`, for any real exponent `m`. -/
private lemma ofReal_rpow_ne_zero {t : ℝ} (ht : 0 < t) : ENNReal.ofReal (t ^ m) ≠ 0 := by
  simpa using Real.rpow_pos_of_pos ht m

omit [MeasurableSpace X] in
/-- Every point of an open set has an admissible radius. -/
lemma exists_admissible (hU : IsOpen U) (hp : p ∈ U) : ∃ b, 0 < b ∧ closedBall p b ⊆ U :=
  nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hp)

/-- On admissible radii the ratio tends, as `t ↓ 0`, to its infimum over admissible radii. -/
lemma tendsto_massRatio_iInf (hU : IsOpen U)
    (hmono : ∀ q ∈ U, ∀ s t : ℝ, 0 < s → s < t → closedBall q t ⊆ U →
      massRatio μ m q s ≤ massRatio μ m q t)
    (hp : p ∈ U) :
    Tendsto (massRatio μ m p) (𝓝[>] 0)
      (𝓝 (⨅ (t : ℝ) (_ : 0 < t ∧ closedBall p t ⊆ U), massRatio μ m p t)) := by
  refine tendsto_order.2 ⟨fun l hl => ?_, fun y hy => ?_⟩
  · obtain ⟨b, hb, hbU⟩ := exists_admissible hU hp
    filter_upwards [Ioo_mem_nhdsGT hb] with t ht
    exact hl.trans_le (iInf₂_le t ⟨ht.1, (closedBall_subset_closedBall ht.2.le).trans hbU⟩)
  · obtain ⟨t₀, hlt⟩ := iInf_lt_iff.1 hy
    obtain ⟨ht₀, hlt⟩ := iInf_lt_iff.1 hlt
    filter_upwards [Ioo_mem_nhdsGT ht₀.1] with t ht
    exact (hmono p hp t t₀ ht.1 ht.2 ht₀.2).trans_lt hlt

/-- **(a) Existence of the density.** If the closed-ball mass ratio is nondecreasing in the
admissible radius at every point of the open set `U` (hypothesis `hmono`, the conclusion of the
monotonicity formula), then at each `p ∈ U` the ratio `A_p(t) = μ(B_t(p)) / t^m` converges, as
`t ↓ 0`, to the density `Θ(p) = density μ m p ∈ [0, ∞]`. Only `hmono` at the center `p` is used:
for small `t` the ratio lies between its infimum over admissible radii and any one value. -/
theorem tendsto_massRatio_density (μ : Measure X) (m : ℝ) {U : Set X} {p : X} (hU : IsOpen U)
    (hmono : ∀ q ∈ U, ∀ s t : ℝ, 0 < s → s < t → closedBall q t ⊆ U →
      massRatio μ m q s ≤ massRatio μ m q t)
    (hp : p ∈ U) :
    Tendsto (massRatio μ m p) (𝓝[>] 0) (𝓝 (density μ m p)) := by
  have h := tendsto_massRatio_iInf hU hmono hp
  rwa [density, h.liminf_eq]

/-- **(a) The density is the infimum of the ratios.** Under the monotonicity hypothesis `hmono`,
the density at `p ∈ U` equals the infimum of `A_p(t) = μ(B_t(p)) / t^m` over all admissible
radii `t`, that is `t > 0` with `B_t(p) ⊆ U`. In particular `Θ(p) ≤ A_p(b)` for each such `b`. -/
theorem density_eq_iInf (μ : Measure X) (m : ℝ) {U : Set X} {p : X} (hU : IsOpen U)
    (hmono : ∀ q ∈ U, ∀ s t : ℝ, 0 < s → s < t → closedBall q t ⊆ U →
      massRatio μ m q s ≤ massRatio μ m q t)
    (hp : p ∈ U) :
    density μ m p = ⨅ (t : ℝ) (_ : 0 < t ∧ closedBall p t ⊆ U), massRatio μ m p t := by
  rw [density, (tendsto_massRatio_iInf hU hmono hp).liminf_eq]

/-- The density at `p ∈ U` is at most the mass ratio at any admissible radius. -/
lemma density_le_massRatio (hU : IsOpen U)
    (hmono : ∀ q ∈ U, ∀ s t : ℝ, 0 < s → s < t → closedBall q t ⊆ U →
      massRatio μ m q s ≤ massRatio μ m q t)
    (hp : p ∈ U) {t : ℝ} (ht : 0 < t) (htU : closedBall p t ⊆ U) :
    density μ m p ≤ massRatio μ m p t := by
  rw [density_eq_iInf μ m hU hmono hp]
  exact iInf₂_le t ⟨ht, htU⟩

/-- **(a) The density is finite** for a locally finite measure (for instance the weight of a
varifold, which is a Radon measure). Local finiteness gives an admissible radius `t` with
`μ(B_t(p)) < ∞`; monotonicity (`hmono`) then gives `Θ(p) ≤ μ(B_t(p)) / t^m < ∞`. -/
theorem density_lt_top (μ : Measure X) [IsLocallyFiniteMeasure μ] (m : ℝ) {U : Set X} {p : X}
    (hU : IsOpen U)
    (hmono : ∀ q ∈ U, ∀ s t : ℝ, 0 < s → s < t → closedBall q t ⊆ U →
      massRatio μ m q s ≤ massRatio μ m q t)
    (hp : p ∈ U) :
    density μ m p < ⊤ := by
  obtain ⟨V, hV, hVfin⟩ := μ.finiteAt_nhds p
  obtain ⟨t, ht, htUV⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (hU.mem_nhds hp) hV)
  refine (density_le_massRatio hU hmono hp ht (htUV.trans inter_subset_left)).trans_lt ?_
  exact ENNReal.div_lt_top
    ((measure_mono (htUV.trans inter_subset_right)).trans_lt hVfin).ne (ofReal_rpow_ne_zero ht)

/-- `s ↦ ofReal (s ^ m)` is continuous at a positive radius. -/
private lemma tendsto_ofReal_rpow {t : ℝ} (ht : 0 < t) (l : Filter ℝ) (hl : l ≤ 𝓝 t) :
    Tendsto (fun s : ℝ => ENNReal.ofReal (s ^ m)) l (𝓝 (ENNReal.ofReal (t ^ m))) :=
  ((ENNReal.continuous_ofReal.tendsto _).comp
    (Real.continuousAt_rpow_const t m (Or.inl ht.ne')).tendsto).mono_left hl

/-- The density is at most the open-ball ratio at an admissible radius: for `0 < s < t`,
`Θ(p) s^m ≤ μ(B_s(p)) ≤ μ(ball p t)` by monotonicity, and letting `s ↑ t` gives
`Θ(p) t^m ≤ μ(ball p t)`. No assumption on the mass of the sphere of radius `t` is needed. -/
lemma density_le_openMassRatio (hU : IsOpen U)
    (hmono : ∀ q ∈ U, ∀ s t : ℝ, 0 < s → s < t → closedBall q t ⊆ U →
      massRatio μ m q s ≤ massRatio μ m q t)
    (hp : p ∈ U) {t : ℝ} (ht : 0 < t) (htU : closedBall p t ⊆ U) :
    density μ m p ≤ μ (ball p t) / ENNReal.ofReal (t ^ m) := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ofReal_rpow_ne_zero ht)) (Or.inl ENNReal.ofReal_ne_top)]
  have hlim : Tendsto (fun s : ℝ => density μ m p * ENNReal.ofReal (s ^ m)) (𝓝[<] t)
      (𝓝 (density μ m p * ENNReal.ofReal (t ^ m))) :=
    ENNReal.Tendsto.const_mul (tendsto_ofReal_rpow ht _ nhdsWithin_le_nhds)
      (Or.inl (ofReal_rpow_ne_zero ht))
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  have hsU : closedBall p s ⊆ U := (closedBall_subset_closedBall hs.2.le).trans htU
  have h1 := density_le_massRatio hU hmono hp hs.1 hsU
  rw [massRatio, ENNReal.le_div_iff_mul_le (Or.inl (ofReal_rpow_ne_zero hs.1))
    (Or.inl ENNReal.ofReal_ne_top)] at h1
  exact h1.trans (measure_mono (closedBall_subset_ball hs.2))

/-- **(b) Open balls give the same density.** Under the monotonicity hypothesis `hmono`, for
`p ∈ U` the open-ball ratio `μ(ball p t) / t^m` also tends to `Θ(p)` as `t ↓ 0`. It is squeezed
between `Θ(p)` (`density_le_openMassRatio`) and the closed-ball ratio `A_p(t)`
(since `ball p t ⊆ B_t(p)`), which tends to `Θ(p)` by (a). -/
theorem tendsto_openMassRatio_density (μ : Measure X) (m : ℝ) {U : Set X} {p : X}
    (hU : IsOpen U)
    (hmono : ∀ q ∈ U, ∀ s t : ℝ, 0 < s → s < t → closedBall q t ⊆ U →
      massRatio μ m q s ≤ massRatio μ m q t)
    (hp : p ∈ U) :
    Tendsto (fun t : ℝ => μ (ball p t) / ENNReal.ofReal (t ^ m)) (𝓝[>] 0)
      (𝓝 (density μ m p)) := by
  obtain ⟨b, hb, hbU⟩ := exists_admissible hU hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_massRatio_density μ m hU hmono hp) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hb] with t ht
    exact density_le_openMassRatio hU hmono hp ht.1
      ((closedBall_subset_closedBall ht.2.le).trans hbU)
  · exact Eventually.of_forall fun t =>
      ENNReal.div_le_div_right (measure_mono ball_subset_closedBall) _

/-- **(c), pointwise form.** Under `hmono`, the density is upper semicontinuous at each `p ∈ U`.
Given `y > Θ(p)`, pick an admissible `b` with `μ(B_b(p)) / b^m < y`, then `t < b` with
`μ(B_b(p)) / t^m < y` (only the denominator moves; no null-sphere assumption). For `q` with
`dist q p < b - t`, `B_t(q) ⊆ B_b(p) ⊆ U`, so `t` is admissible at `q` and
`Θ(q) ≤ μ(B_t(q)) / t^m ≤ μ(B_b(p)) / t^m < y`. -/
lemma upperSemicontinuousAt_density (hU : IsOpen U)
    (hmono : ∀ q ∈ U, ∀ s t : ℝ, 0 < s → s < t → closedBall q t ⊆ U →
      massRatio μ m q s ≤ massRatio μ m q t)
    (hp : p ∈ U) :
    UpperSemicontinuousAt (density μ m) p := by
  intro y hy
  rw [density_eq_iInf μ m hU hmono hp] at hy
  obtain ⟨b, hlt⟩ := iInf_lt_iff.1 hy
  obtain ⟨⟨hb, hbU⟩, hlt⟩ := iInf_lt_iff.1 hlt
  have hlim : Tendsto (fun t : ℝ => μ (closedBall p b) / ENNReal.ofReal (t ^ m)) (𝓝[<] b)
      (𝓝 (massRatio μ m p b)) := by
    exact ENNReal.Tendsto.const_div (tendsto_ofReal_rpow hb _ nhdsWithin_le_nhds)
      (Or.inl ENNReal.ofReal_ne_top)
  obtain ⟨t, hty, ht⟩ :=
    ((hlim.eventually (gt_mem_nhds hlt)).and (Ioo_mem_nhdsLT hb)).exists
  filter_upwards [ball_mem_nhds p (sub_pos.2 ht.2)] with q hq
  have hsub : closedBall q t ⊆ closedBall p b := by
    refine closedBall_subset_closedBall' ?_
    rw [mem_ball] at hq
    linarith
  have hqU : q ∈ U := hbU (hsub (mem_closedBall_self ht.1.le))
  calc density μ m q ≤ massRatio μ m q t :=
        density_le_massRatio hU hmono hqU ht.1 (hsub.trans hbU)
    _ ≤ μ (closedBall p b) / ENNReal.ofReal (t ^ m) :=
        ENNReal.div_le_div_right (measure_mono hsub) _
    _ < y := hty

/-- **(c) Upper semicontinuity of the density.** If the closed-ball mass ratio is nondecreasing
in the admissible radius at every point of the open set `U` (hypothesis `hmono`), then
`p ↦ Θ(p)` is upper semicontinuous on `U`: `limsup_{q → p} Θ(q) ≤ Θ(p)`. Here `hmono` is used
at the nearby centers `q`, not only at `p`; see `upperSemicontinuousAt_density`. -/
theorem upperSemicontinuousOn_density (μ : Measure X) (m : ℝ) {U : Set X} (hU : IsOpen U)
    (hmono : ∀ q ∈ U, ∀ s t : ℝ, 0 < s → s < t → closedBall q t ⊆ U →
      massRatio μ m q s ≤ massRatio μ m q t) :
    UpperSemicontinuousOn (density μ m) U := fun _ hp =>
  (upperSemicontinuousAt_density hU hmono hp).upperSemicontinuousWithinAt U

end

end RicciFlow.MeasureTheory.DensityMonotone
