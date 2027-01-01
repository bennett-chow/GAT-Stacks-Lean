/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Surface.ExitRadius
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The area of one cell of a disk union in polar form

Put a centre at the origin of the Euclidean plane, and let `d j` be the offsets of the other
centres. The open `s`-disk about the origin, intersected with the strict nearest-centre cell of
the origin, is
`{p : |p|² < s² and |p|² < |p − d j|² for all j}`.
Here `|·|` is the Euclidean norm, written in coordinates, not the sup norm of `ℝ × ℝ`.
For `0 < s < R`, its Lebesgue area is the polar integral
`∫_{-π}^{π} ∫_0^{min s (ρ θ)} r dr dθ`, with `ρ = exitRadius d R`.
On a ray `p = r u(θ)` the cell condition reads `2 r ⟨u, d j⟩ < |d j|²`. For `r < s < R` this is
exactly `r < exitRadius d R θ`.

Summed over the centres, and using that the strict cells are disjoint and cover the plane up to
the null bisectors, this identifies `B s` in `radialArea_hasDerivAt` with the area of the union
of the open `s`-disks.
-/

namespace RicciFlow.Geometry.Surface

open MeasureTheory

/-- Ray characterization of the cell condition, one offset. -/
private lemma ray_one (d : ℝ × ℝ) (hd : d ≠ 0) {R r θ : ℝ} (hr : 0 < r) (hrR : r < R) :
    (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 <
        (r * Real.cos θ - d.1) ^ 2 + (r * Real.sin θ - d.2) ^ 2 ↔ r < exitTime d R θ := by
  have hdd : 0 < d.1 ^ 2 + d.2 ^ 2 := by
    rcases d with ⟨a, b⟩
    by_contra h
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hd (by simp [ha, hb])
  have key : (r * Real.cos θ - d.1) ^ 2 + (r * Real.sin θ - d.2) ^ 2 -
      ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) =
      (d.1 ^ 2 + d.2 ^ 2) - 2 * r * (d.1 * Real.cos θ + d.2 * Real.sin θ) := by ring
  unfold exitTime
  split_ifs with h
  · rw [lt_min_iff, lt_div_iff₀ (by positivity)]
    constructor
    · intro h1; exact ⟨hrR, by linarith⟩
    · intro h1; linarith [h1.2]
  · replace h := not_lt.mp h
    constructor
    · intro _; exact hrR
    · intro _; nlinarith

/-- Ray characterization of the cell. -/
private lemma ray_mem {ι : Type*} [Fintype ι] [Nonempty ι] (d : ι → ℝ × ℝ)
    (hd : ∀ j, d j ≠ 0) {R s : ℝ} (hs : 0 < s) (hsR : s < R) {r θ : ℝ} (hr : 0 < r) :
    ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < s ^ 2 ∧
      ∀ j, (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 <
        (r * Real.cos θ - (d j).1) ^ 2 + (r * Real.sin θ - (d j).2) ^ 2) ↔
      r < min s (exitRadius d R θ) := by
  have hn : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    have := Real.cos_sq_add_sin_sq θ
    linear_combination r ^ 2 * this
  rw [lt_min_iff, exitRadius, Finset.lt_inf'_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hrs : r < s := by
      rw [hn] at h1; nlinarith
    exact ⟨hrs, fun j _ => (ray_one (d j) (hd j) hr (by linarith)).1 (h2 j)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [hn]; nlinarith, fun j => ?_⟩
    exact (ray_one (d j) (hd j) hr (by linarith)).2 (h2 j (Finset.mem_univ _))

/-- Polar integral of the subgraph of a bounded measurable radius function. -/
private lemma polar_lintegral_eq (g : ℝ → ℝ) (hg : Measurable g) (h0 : ∀ θ, 0 ≤ g θ) {s : ℝ}
    (hgs : ∀ θ, g θ ≤ s) :
    ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * Set.indicator {q : ℝ × ℝ | q.1 < g q.2} 1 p =
      ENNReal.ofReal (∫ θ in Set.Ioc (-Real.pi) Real.pi, ∫ r in (0 : ℝ)..g θ, r) := by
  have hS : MeasurableSet {q : ℝ × ℝ | q.1 < g q.2} :=
    measurableSet_lt measurable_fst (hg.comp measurable_snd)
  have hF : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 * Set.indicator {q : ℝ × ℝ | q.1 < g q.2} 1 p :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (measurable_one.indicator hS)
  have inner : ∀ θ, ∫⁻ r in Set.Ioi 0,
      ENNReal.ofReal r * Set.indicator {q : ℝ × ℝ | q.1 < g q.2} 1 (r, θ) =
        ENNReal.ofReal (∫ r in (0 : ℝ)..g θ, r) := by
    intro θ
    have e : ∀ r, ENNReal.ofReal r * Set.indicator {q : ℝ × ℝ | q.1 < g q.2} 1 (r, θ) =
        Set.indicator (Set.Iio (g θ)) (fun r => ENNReal.ofReal r) r := by
      intro r
      by_cases h : r < g θ
      · simp [Set.indicator_of_mem, h]
      · simp [Set.indicator_of_notMem, h]
    simp_rw [e]
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Set.Iio_inter_Ioi, intervalIntegral.integral_of_le (h0 θ),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ofReal_integral_eq_lintegral_ofReal]
    · exact (continuous_id.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    · exact ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => hr.1.le
  have hid : (fun θ => ∫ r in (0 : ℝ)..g θ, r) = fun θ => g θ ^ 2 / 2 := by
    funext θ
    simp [integral_id]
  have outer_int : IntegrableOn (fun θ => ∫ r in (0 : ℝ)..g θ, r)
      (Set.Ioo (-Real.pi) Real.pi) := by
    rw [hid]
    refine Measure.integrableOn_of_bounded (M := s ^ 2 / 2) measure_Ioo_lt_top.ne
      ((hg.pow_const 2).div_const 2).aestronglyMeasurable
      (ae_of_all _ fun θ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have := h0 θ
    have := hgs θ
    gcongr
  change ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, _ = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _ hF.aemeasurable]
  simp_rw [inner]
  rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ofReal_integral_eq_lintegral_ofReal outer_int]
  rw [hid]
  exact ae_of_all _ fun θ => by positivity

/-- **Area of one cell of the disk union in polar coordinates.** -/
theorem volume_cell_eq_polar {ι : Type*} [Fintype ι] [Nonempty ι] (d : ι → ℝ × ℝ)
    (hd : ∀ j, d j ≠ 0) {R s : ℝ} (hs : 0 < s) (hsR : s < R) :
    volume {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < s ^ 2 ∧
        ∀ j, p.1 ^ 2 + p.2 ^ 2 < (p.1 - (d j).1) ^ 2 + (p.2 - (d j).2) ^ 2} =
      ENNReal.ofReal (∫ θ in Set.Ioc (-Real.pi) Real.pi,
        ∫ r in (0 : ℝ)..min s (exitRadius d R θ), r) := by
  set S := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < s ^ 2 ∧
        ∀ j, p.1 ^ 2 + p.2 ^ 2 < (p.1 - (d j).1) ^ 2 + (p.2 - (d j).2) ^ 2} with hSdef
  have hSo : IsOpen S := by
    simp only [hSdef, Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) (by fun_prop))
  obtain ⟨hmeas, hnn⟩ := exitRadius_measurable_nonneg d (R := R) (by linarith)
  rw [← lintegral_indicator_one hSo.measurableSet, ← lintegral_comp_polarCoord_symm]
  rw [← polar_lintegral_eq (fun θ => min s (exitRadius d R θ)) (measurable_const.min hmeas)
    (fun θ => le_min hs.le (hnn θ)) (s := s) (fun θ => min_le_left _ _)]
  refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
  obtain ⟨r, θ⟩ := p
  have hr : 0 < r := hp.1
  have key := ray_mem d hd hs hsR (θ := θ) hr
  simp only [smul_eq_mul, polarCoord_symm_apply]
  by_cases h : r < min s (exitRadius d R θ)
  · have hm : (r * Real.cos θ, r * Real.sin θ) ∈ S := key.2 h
    rw [Set.indicator_of_mem hm,
      Set.indicator_of_mem (show (r, θ) ∈ {q : ℝ × ℝ | q.1 < min s (exitRadius d R q.2)} from h)]
    simp
  · have hm : (r * Real.cos θ, r * Real.sin θ) ∉ S := fun hm => h (key.1 hm)
    rw [Set.indicator_of_notMem hm,
      Set.indicator_of_notMem (show (r, θ) ∉ {q : ℝ × ℝ | q.1 < min s (exitRadius d R q.2)} from h)]

end RicciFlow.Geometry.Surface
