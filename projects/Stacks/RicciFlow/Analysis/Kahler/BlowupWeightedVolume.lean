/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.Kahler.BlowupPushforward
import RicciFlow.Analysis.Kahler.MonomialIntegrability

/-!
# Weighted volumes in the blow-up chart, and three concurrent lines

Let `q : ℂ² → ℂ²`, `q(x, z) = (x, x z)`, be the standard chart of the blow-up of `ℂ²` at the
origin, and let `λ` be Lebesgue measure on `ℂ² = ℝ⁴`. The real Jacobian determinant of `q` is
`|x|²` (`RicciFlow.Kahler.det_fderiv_blowupChart`).

**Adapted volume.** Let `σ = w λ` be a weighted volume on `ℂ²`, with a measurable density
`w ≥ 0` (values in `[0, ∞]`). Put `f = |x|² · (w ∘ q)` on the chart. Then `q_*(f λ) = σ` on all
Borel sets (`map_blowupChart_withDensity_comp`). So the density of `σ` read in the chart is the
pulled-back density times the Jacobian `|x|²`. The proof tests on a measurable set `A` and applies
the change of variables `RicciFlow.Kahler.lintegral_blowupChart` to `g = 1_A w`.

**Three concurrent lines.** For a real coefficient `c`, let
`w_c(x, y) = |x|^{-2c} |y|^{-2c} |y - 2x|^{-2c}`,
the weight of the divisor `c (L₁ + L₂ + L₃)` with the three lines `x = 0`, `y = 0`, `y = 2x`
through the origin. For `x ≠ 0`, since `|x z| = |x| |z|` and `|x z - 2x| = |x| |z - 2|`,
`|x|² w_c(x, x z) = |x|^{2 - 6c} |z|^{-2c} |z - 2|^{-2c}`
(`normSq_mul_threeLines_blowupChart`). Writing `|x|^{2 - 6c} = (|x|²)^{1 - 3c}`, the exceptional
divisor `E = {x = 0}` carries the exponent `a_E = 1 - 3c`: the `+1` is the Jacobian, the `-3c`
comes from the three lines. The strict transforms of `y = 0` and `y = 2x` are `z = 0` and `z = 2`.

**Chart klt test.** On the polydisk `D × D`, `D = {|z| < 1}`, one has `1 < |z - 2| < 3`, so the
factor `|z - 2|^{-2c}` lies between two positive constants. The rest is a product of
one-variable weights, integrable on `D × D` exactly when each factor is integrable on `D`
(`integrable_prod_mul_iff`). By `RicciFlow.Kahler.integrableOn_norm_rpow_unitDisk_iff`
(`|x|^{2γ}` is integrable on `D` iff `γ > -1`), the chart weight is integrable on `D × D` iff
`1 - 3c > -1` and `-c > -1`, that is iff `c < 2/3` (`integrableOn_threeLinesChart_iff`).
The number `2/3` is the log canonical threshold of three concurrent lines in the plane
(a standard fact; on a full neighbourhood of the origin it is not proved here).

**Back on `ℂ²`.** The chart maps `D × D` onto the cone `{|y| < |x| < 1}` up to the null line
`x = 0`. Hence `∫_{|y| < |x| < 1} w_c dλ` equals the chart integral
(`lintegral_threeLines_cone`) and is finite iff `c < 2/3`
(`lintegral_threeLines_cone_lt_top_iff`). The cone is half of a punctured neighbourhood of the
origin; the other half `{|x| < |y|}` is covered by the second chart `(x, y) = (u y, y)`. That
second half, and so the integrability of `w_c` on a full neighbourhood of the origin, is
**not proved here**.

Contrasts (in the checks file): for `c = 7/10` each line alone is klt (`-2c > -2`) but
`a_E = -11/10 < -1`, so the triple point is not; without the Jacobian the exponent would be
`-3c` and the threshold `1/3`, which is false.

Junk values: Lean sets `0 ^ s = 0` for `s ≠ 0` and `0 ^ 0 = 1`, so for `c ≠ 0` the weight
`w_c` vanishes (it is not `∞`) on the three lines, while `w_0 = 1` everywhere, including on
the lines. These lines are null sets, so their values change no integral.

Source: Differential Geometry Stacks Project,
`/threetheorems/foundations/kahler-ricci-flow/analytic-minimal-model-program/`
`lean-klt-divisor-step.html#advance` (the adapted volume `i_* σ = q_*(f V)` with
`f = u ∏ ρᵢ^{aᵢ}`, here `ρ_E = |x|²`, `a_E = 1 - 3c`, `ρ = |z|²`, `a = -c` in the chart).
-/

namespace RicciFlow.Kahler

open MeasureTheory Metric Set

/-- **Adapted volume in the blow-up chart.** Let `σ = w λ` be Lebesgue measure on `ℂ² = ℝ⁴` with
a measurable density `w : ℂ² → [0, ∞]`. In the chart `q(x, z) = (x, x z)` put
`f = |x|² · (w ∘ q)`. Then `q_*(f λ) = σ` on all Borel sets. The factor `|x|²` is the real
Jacobian of `q`. Measurability of `w` is used to apply `lintegral_blowupChart` to `1_A w`. -/
theorem map_blowupChart_withDensity_comp (w : ℂ × ℂ → ENNReal) (hw : Measurable w) :
    Measure.map (fun p : ℂ × ℂ => (p.1, p.1 * p.2))
        ((volume : Measure (ℂ × ℂ)).withDensity
          fun p => ENNReal.ofReal (Complex.normSq p.1) * w (p.1, p.1 * p.2)) =
      (volume : Measure (ℂ × ℂ)).withDensity w := by
  have hq : Measurable fun p : ℂ × ℂ => (p.1, p.1 * p.2) := by fun_prop
  ext A hA
  rw [Measure.map_apply hq hA, withDensity_apply _ (hq hA), withDensity_apply _ hA,
    ← lintegral_indicator hA, ← lintegral_indicator (hq hA),
    lintegral_blowupChart _ (hw.indicator hA)]
  congr 1 with p
  by_cases h : (p.1, p.1 * p.2) ∈ A
  · rw [indicator_of_mem h, indicator_of_mem (s := (fun p : ℂ × ℂ => (p.1, p.1 * p.2)) ⁻¹' A) h]
  · rw [indicator_of_notMem h,
      indicator_of_notMem (s := (fun p : ℂ × ℂ => (p.1, p.1 * p.2)) ⁻¹' A) h, mul_zero]

/-- **The three-line weight in the chart.** Let `w_c(x, y) = |x|^{-2c} |y|^{-2c} |y - 2x|^{-2c}`
(lines `x = 0`, `y = 0`, `y = 2x`). For `x ≠ 0`, the chart density
`|x|² w_c(x, x z)` equals `|x|^{2 - 6c} |z|^{-2c} |z - 2|^{-2c}`. So the exceptional divisor
`x = 0` has exponent `a_E = 1 - 3c` in `(|x|²)^{a_E}`. The hypothesis `x ≠ 0` lets us split
`|x|^{2 - 6c}` into powers of `|x| > 0`. -/
theorem normSq_mul_threeLines_blowupChart (c : ℝ) (x z : ℂ) (hx : x ≠ 0) :
    Complex.normSq x * (‖x‖ ^ (-2 * c) * ‖x * z‖ ^ (-2 * c) * ‖x * z - 2 * x‖ ^ (-2 * c)) =
      ‖x‖ ^ (2 - 6 * c) * ‖z‖ ^ (-2 * c) * ‖z - 2‖ ^ (-2 * c) := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h2 : ‖x * z - 2 * x‖ = ‖x‖ * ‖z - 2‖ := by
    rw [← norm_mul]; ring_nf
  have h6 : ‖x‖ ^ (2 - 6 * c) =
      ‖x‖ ^ (2 : ℕ) * ‖x‖ ^ (-2 * c) * ‖x‖ ^ (-2 * c) * ‖x‖ ^ (-2 * c) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx', ← Real.rpow_add hx', ← Real.rpow_add hx']
    norm_num
    ring_nf
  rw [norm_mul, h2, Real.mul_rpow hx'.le (norm_nonneg _), Real.mul_rpow hx'.le (norm_nonneg _),
    Complex.normSq_eq_norm_sq, h6]
  ring

/-- On the unit disk `D`, the factor `|z - 2|^s` is at most `3^{|s|}`, for every real `s`.
Indeed `1 < |z - 2| < 3` on `D`; for `s ≥ 0` use `|z - 2| ≤ 3`, for `s < 0` use `|z - 2| ≥ 1`. -/
theorem rpow_norm_sub_two_le (s : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z - 2‖ ^ s ≤ 3 ^ |s| := by
  rw [mem_ball, dist_zero_right] at hz
  have h1 : 1 ≤ ‖z - 2‖ := by
    have := norm_sub_norm_le (2 : ℂ) z
    rw [norm_sub_rev] at this
    norm_num at this
    linarith
  have h3 : ‖z - 2‖ ≤ 3 := by
    have := norm_sub_le z 2
    norm_num at this
    linarith
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    exact Real.rpow_le_rpow (norm_nonneg _) h3 hs
  · exact (Real.rpow_le_one_of_one_le_of_nonpos h1 hs.le).trans
      (Real.one_le_rpow (by norm_num) (abs_nonneg s))

/-- `|z - 2| > 0` on the unit disk (indeed `|z - 2| ≥ 2 - |z| > 1`). -/
theorem norm_sub_two_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < ‖z - 2‖ := by
  rw [mem_ball, dist_zero_right] at hz
  have := norm_sub_norm_le (2 : ℂ) z
  rw [norm_sub_rev] at this
  norm_num at this
  linarith

/-- **Products of one-variable functions.** Let `f` on `α` and `g` on `β` be measurable real
functions whose absolute values have nonzero integral. Then `f(a) g(b)` is integrable for the
product measure iff `f` and `g` are integrable. The nonzero hypotheses are needed: if
`∫ |g| = 0` the product vanishes a.e. whatever `f` is
(a remark, not proved here). The proof multiplies the two Lebesgue
integrals of `|f|` and `|g|` (`lintegral_prod_mul`). -/
theorem integrable_prod_mul_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {f : α → ℝ} {g : β → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf0 : ∫⁻ a, ‖f a‖ₑ ∂μ ≠ 0)
    (hg0 : ∫⁻ b, ‖g b‖ₑ ∂ν ≠ 0) :
    Integrable (fun p : α × β => f p.1 * g p.2) (μ.prod ν) ↔ Integrable f μ ∧ Integrable g ν := by
  refine ⟨fun h => ?_, fun h => h.1.mul_prod h.2⟩
  have hfin : ∫⁻ p, ‖f p.1 * g p.2‖ₑ ∂(μ.prod ν) < ⊤ := h.2
  simp only [enorm_mul] at hfin
  rw [lintegral_prod_mul hf.enorm.aemeasurable hg.enorm.aemeasurable] at hfin
  rcases ENNReal.mul_lt_top_iff.1 hfin with h' | h' | h'
  · exact ⟨⟨hf.aestronglyMeasurable, h'.1⟩, ⟨hg.aestronglyMeasurable, h'.2⟩⟩
  · exact absurd h' hf0
  · exact absurd h' hg0

/-- The power `|z|^s` has nonzero integral of its absolute value on the unit disk: it is
positive off the null point `z = 0`, and the disk has positive area. -/
theorem lintegral_enorm_rpow_unitDisk_ne_zero (s : ℝ) :
    ∫⁻ z in ball (0 : ℂ) 1, ‖‖z‖ ^ s‖ₑ ≠ 0 := by
  rw [Ne, lintegral_eq_zero_iff (by fun_prop)]
  intro h
  have h0 : ∀ᵐ z : ℂ ∂(volume.restrict (ball (0 : ℂ) 1)), z ≠ 0 :=
    ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (0 : ℂ)))
  have hfalse : ∀ᵐ _z : ℂ ∂(volume.restrict (ball (0 : ℂ) 1)), False := by
    filter_upwards [h, h0] with z hz hz0
    have hpos : 0 < ‖z‖ ^ s := Real.rpow_pos_of_pos (norm_pos_iff.2 hz0) s
    exact hpos.ne' (enorm_eq_zero.1 hz)
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at hfalse
  exact (measure_ball_pos volume (0 : ℂ) one_pos).ne' hfalse

/-- **Chart klt test for three concurrent lines.** The chart density
`|x|^{2 - 6c} |z|^{-2c} |z - 2|^{-2c}` is integrable on the polydisk `D × D` iff `c < 2/3`.
The factor `|z - 2|^{-2c}` is bounded above and below by positive constants on `D`
(`rpow_norm_sub_two_le`), so it does not affect integrability. The rest is the product of
`(|x|²)^{1 - 3c}` and `(|z|²)^{-c}`, integrable iff `1 - 3c > -1` and `-c > -1`. No sign
condition on `c` is needed. -/
theorem integrableOn_threeLinesChart_iff (c : ℝ) :
    IntegrableOn (fun p : ℂ × ℂ => ‖p.1‖ ^ (2 - 6 * c) * ‖p.2‖ ^ (-2 * c) * ‖p.2 - 2‖ ^ (-2 * c))
        (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) ↔
      c < 2 / 3 := by
  set B := ball (0 : ℂ) 1
  have hBB : MeasurableSet (B ×ˢ B) := measurableSet_ball.prod measurableSet_ball
  have hbd : ∀ s : ℝ, ∀ᵐ p : ℂ × ℂ ∂(volume.restrict (B ×ˢ B)), ‖‖p.2 - 2‖ ^ s‖ ≤ 3 ^ |s| := by
    intro s
    filter_upwards [ae_restrict_mem hBB] with p hp
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact rpow_norm_sub_two_le s hp.2
  have hmeas : ∀ s : ℝ, Measurable fun p : ℂ × ℂ => ‖p.2 - 2‖ ^ s := fun s => by fun_prop
  have step1 : IntegrableOn
      (fun p : ℂ × ℂ => ‖p.1‖ ^ (2 - 6 * c) * ‖p.2‖ ^ (-2 * c) * ‖p.2 - 2‖ ^ (-2 * c)) (B ×ˢ B) ↔
      IntegrableOn (fun p : ℂ × ℂ => ‖p.1‖ ^ (2 - 6 * c) * ‖p.2‖ ^ (-2 * c)) (B ×ˢ B) := by
    constructor
    · intro hF
      refine (Integrable.bdd_mul hF (hmeas (2 * c)).aestronglyMeasurable (hbd (2 * c))).congr ?_
      filter_upwards [ae_restrict_mem hBB] with p hp
      have hpos := norm_sub_two_pos hp.2
      have h1 : ‖p.2 - 2‖ ^ (2 * c) * ‖p.2 - 2‖ ^ (-2 * c) = 1 := by
        rw [← Real.rpow_add hpos]
        ring_nf
        exact Real.rpow_zero _
      linear_combination (‖p.1‖ ^ (2 - 6 * c) * ‖p.2‖ ^ (-2 * c)) * h1
    · intro hgh
      exact hgh.mul_bdd (hmeas (-2 * c)).aestronglyMeasurable (hbd (-2 * c))
  have step2 : IntegrableOn (fun p : ℂ × ℂ => ‖p.1‖ ^ (2 - 6 * c) * ‖p.2‖ ^ (-2 * c)) (B ×ˢ B) ↔
      IntegrableOn (fun x : ℂ => ‖x‖ ^ (2 - 6 * c)) B ∧
        IntegrableOn (fun z : ℂ => ‖z‖ ^ (-2 * c)) B := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integrable_prod_mul_iff (by fun_prop) (by fun_prop)
      (lintegral_enorm_rpow_unitDisk_ne_zero _) (lintegral_enorm_rpow_unitDisk_ne_zero _)
  have e1 : (2 - 6 * c) = 2 * (1 - 3 * c) := by ring
  have e2 : (-2 * c) = 2 * (-c) := by ring
  rw [step1, step2, e1, e2, integrableOn_norm_rpow_unitDisk_iff,
    integrableOn_norm_rpow_unitDisk_iff]
  constructor
  · rintro ⟨h1, _⟩
    linarith
  · intro h
    constructor <;> linarith

/-- **The three-line weight on the cone `{|y| < |x| < 1}`.** The integral of
`w_c(x, y) = |x|^{-2c} |y|^{-2c} |y - 2x|^{-2c}` over the cone equals the integral of the chart
density `|x|^{2 - 6c} |z|^{-2c} |z - 2|^{-2c}` over the polydisk `D × D`. The chart
`q(x, z) = (x, x z)` maps `D × D` minus the null line `x = 0` onto the cone, and the Jacobian is
`|x|²` (`lintegral_blowupChart`, `normSq_mul_threeLines_blowupChart`). -/
theorem lintegral_threeLines_cone (c : ℝ) :
    ∫⁻ p in {p : ℂ × ℂ | ‖p.1‖ < 1 ∧ ‖p.2‖ < ‖p.1‖},
        ENNReal.ofReal (‖p.1‖ ^ (-2 * c) * ‖p.2‖ ^ (-2 * c) * ‖p.2 - 2 * p.1‖ ^ (-2 * c)) =
      ∫⁻ p in ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1,
        ENNReal.ofReal (‖p.1‖ ^ (2 - 6 * c) * ‖p.2‖ ^ (-2 * c) * ‖p.2 - 2‖ ^ (-2 * c)) := by
  have hA : MeasurableSet {p : ℂ × ℂ | ‖p.1‖ < 1 ∧ ‖p.2‖ < ‖p.1‖} := by
    change MeasurableSet ({p : ℂ × ℂ | ‖p.1‖ < 1} ∩ {p : ℂ × ℂ | ‖p.2‖ < ‖p.1‖})
    exact (measurableSet_lt (by fun_prop) measurable_const).inter
      (measurableSet_lt (by fun_prop) (by fun_prop))
  have hBB : MeasurableSet (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) :=
    measurableSet_ball.prod measurableSet_ball
  have hw : Measurable fun p : ℂ × ℂ =>
      ENNReal.ofReal (‖p.1‖ ^ (-2 * c) * ‖p.2‖ ^ (-2 * c) * ‖p.2 - 2 * p.1‖ ^ (-2 * c)) := by
    fun_prop
  rw [← lintegral_indicator hA, lintegral_blowupChart _ (hw.indicator hA),
    ← lintegral_indicator hBB]
  refine lintegral_congr_ae ?_
  have h0 : ∀ᵐ p : ℂ × ℂ ∂volume, p.1 ≠ 0 := by
    rw [ae_iff]
    simpa using volume_blowupChart_exceptional
  filter_upwards [h0] with p hp
  have hx := norm_pos_iff.2 hp
  have hmem : (p.1, p.1 * p.2) ∈ {p : ℂ × ℂ | ‖p.1‖ < 1 ∧ ‖p.2‖ < ‖p.1‖} ↔
      p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 := by
    simp only [mem_ofPred_eq, mem_prod, mem_ball, dist_zero_right, norm_mul,
      mul_lt_iff_lt_one_right hx]
  by_cases h : p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1
  · rw [indicator_of_mem (hmem.2 h), indicator_of_mem h,
      ← ENNReal.ofReal_mul (Complex.normSq_nonneg _)]
    congr 1
    exact normSq_mul_threeLines_blowupChart c p.1 p.2 hp
  · rw [indicator_of_notMem (mt hmem.1 h), indicator_of_notMem h, mul_zero]

/-- **Finiteness on the cone.** `∫_{|y| < |x| < 1} w_c dλ < ∞` iff `c < 2/3`, for the three-line
weight `w_c(x, y) = |x|^{-2c} |y|^{-2c} |y - 2x|^{-2c}`. This combines
`lintegral_threeLines_cone` with the chart test `integrableOn_threeLinesChart_iff`. The other
half `{|x| < |y|}` of a neighbourhood of the origin is not treated here. -/
theorem lintegral_threeLines_cone_lt_top_iff (c : ℝ) :
    ∫⁻ p in {p : ℂ × ℂ | ‖p.1‖ < 1 ∧ ‖p.2‖ < ‖p.1‖},
        ENNReal.ofReal (‖p.1‖ ^ (-2 * c) * ‖p.2‖ ^ (-2 * c) * ‖p.2 - 2 * p.1‖ ^ (-2 * c)) < ⊤ ↔
      c < 2 / 3 := by
  rw [lintegral_threeLines_cone, ← integrableOn_threeLinesChart_iff, IntegrableOn, Integrable,
    and_iff_right (by fun_prop), hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => by positivity)]

end RicciFlow.Kahler
