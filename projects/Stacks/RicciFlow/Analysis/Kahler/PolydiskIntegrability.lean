/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Integrability of monomial weights on the unit polydisk

Let `P = {z ∈ ℂⁿ : |z_i| < 1 for every i}` be the open unit polydisk, with Lebesgue measure
(the product of the area measures on the factors `ℂ ≅ ℝ²`), and let `γ_1, …, γ_n` be real.
The monomial weight `∏ᵢ |z_i|^{2γ_i}` is integrable on `P` if and only if `γ_i > -1` for
every `i`, and then
`∫_P ∏ᵢ |z_i|^{2γ_i} = ∏ᵢ π / (γ_i + 1)`.

This is the local integrability test behind klt monomial singularities (DG Stacks worker
request #50): a divisor `∑ aᵢ {zᵢ = 0}` with simple normal crossings is klt near the
origin exactly when `∏ᵢ |zᵢ|^{-2aᵢ}` is locally integrable, i.e. `aᵢ < 1` for all `i`.

*Proof.* One variable: in polar coordinates `z = r e^{iθ}`, the area element is
`r dr dθ`, so `∫_{|z|<1} |z|^{2γ} = 2π ∫_0^1 r^{2γ+1} dr`. This is finite exactly when
`2γ + 1 > -1`, i.e. `γ > -1`, and then equals `2π / (2γ + 2) = π / (γ + 1)`. In Lean the
polar step is Mathlib's `integral_fun_norm_addHaar` (dimension `2`, area of the unit disk
`π`). Several variables: the polydisk is a product of disks and the weight is a product of
one-variable weights, so Fubini (`integral_fintype_prod_eq_prod`) gives the product formula.
For the converse we use the same factorization for lower Lebesgue integrals: every factor
integral is nonzero, so a finite product forces every factor to be finite.
-/

open MeasureTheory Set

namespace RicciFlow.Kahler


/-- **One variable, integrability.** On the open unit disk `{z ∈ ℂ : |z| < 1}` with area
measure, the radial weight `|z|^{2γ}` (real power, any real `γ`) is integrable if and only if
`γ > -1`. Polar coordinates turn the question into the integrability of `r · r^{2γ}` on
`(0, 1)`, and `r^{2γ+1}` is integrable there exactly when `2γ + 1 > -1`. -/
theorem integrableOn_norm_rpow_ball_iff (γ : ℝ) :
    IntegrableOn (fun z : ℂ => ‖z‖ ^ (2 * γ)) (Metric.ball 0 1) ↔ -1 < γ := by
  refine (integrableOn_fun_norm_addHaar (volume : Measure ℂ)
    (f := fun y : ℝ => y ^ (2 * γ))).trans ?_
  rw [Complex.finrank_real_complex,
    integrableOn_congr_fun (g := fun y : ℝ => y ^ (2 * γ + 1)) ?_ measurableSet_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  · constructor <;> intro h <;> linarith
  · intro y hy
    simp only [smul_eq_mul]
    rw [Real.rpow_add hy.1, Real.rpow_one]
    norm_num
    ring

/-- **One variable, value.** For `γ > -1`, `∫_{|z|<1} |z|^{2γ} dA = π / (γ + 1)`.
In polar coordinates this is `2π ∫_0^1 r^{2γ+1} dr = 2π / (2γ + 2)`; the hypothesis
`γ > -1` makes the exponent `2γ + 1 > -1`, so the endpoint `r = 0` contributes `0`. -/
theorem integral_norm_rpow_ball {γ : ℝ} (hγ : -1 < γ) :
    ∫ z in Metric.ball (0 : ℂ) 1, ‖z‖ ^ (2 * γ) = Real.pi / (γ + 1) := by
  have h1 : ∫ z in Metric.ball (0 : ℂ) 1, ‖z‖ ^ (2 * γ)
      = ∫ z : ℂ, (Iio (1 : ℝ)).indicator (fun y : ℝ => y ^ (2 * γ)) ‖z‖ := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    congr 1
    ext z
    simp [Set.indicator]
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ ℂ - 1) •
        (Iio (1 : ℝ)).indicator (fun y : ℝ => y ^ (2 * γ)) y
      = ∫ y in Ioo (0 : ℝ) 1, y ^ (2 * γ + 1) := by
    rw [← Ioi_inter_Iio, ← setIntegral_indicator measurableSet_Iio]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    by_cases hy1 : y < 1
    · simp only [Complex.finrank_real_complex, Set.indicator, mem_Iio, hy1, ite_true,
        smul_eq_mul]
      rw [Real.rpow_add hy, Real.rpow_one]
      norm_num
      ring
    · simp [Set.indicator, hy1]
  have h3 : ∫ y in Ioo (0 : ℝ) 1, y ^ (2 * γ + 1) = 1 / (2 * γ + 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith))]
    rw [Real.zero_rpow (by linarith), Real.one_rpow]
    ring_nf
  have h4 : volume.real (Metric.ball (0 : ℂ) 1) = Real.pi := by
    simp [measureReal_def, Complex.volume_ball]
  rw [h1, integral_fun_norm_addHaar, h4, h2, h3, Complex.finrank_real_complex]
  have : γ + 1 ≠ 0 := by linarith
  rw [show (2 : ℝ) * γ + 2 = 2 * (γ + 1) by ring]
  simp only [nsmul_eq_mul, smul_eq_mul]
  field_simp
  norm_num


/-- **Tonelli for `n` factors** (lower Lebesgue integral). For measurable
`fᵢ : α → [0, ∞]`, the integral of `x ↦ ∏ᵢ fᵢ(xᵢ)` over `αⁿ` with the product measure equals
`∏ᵢ ∫ fᵢ dμᵢ`, with values in `[0, ∞]` (so `∞ · 0 = 0`). Induction on `n`, splitting off the
first coordinate; measurability is used for Tonelli on each two-factor product. -/
theorem lintegral_fin_prod_eq_prod {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : Fin n → Measure α) [∀ i, SigmaFinite (μ i)] (f : Fin n → α → ENNReal)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → α, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero]
    simp only [Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, cast_eq, Fin.zero_succAbove]
    have hg : Measurable fun y : Fin n → α => ∏ i, f i.succ (y i) :=
      Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    rw [lintegral_prod_mul (f := f 0) (g := fun y : Fin n → α => ∏ i, f i.succ (y i))
      (hf 0).aemeasurable hg.aemeasurable, ih _ _ fun i => hf i.succ]

/-- **Tonelli for a finite index type** (lower Lebesgue integral). The same product formula
as `lintegral_fin_prod_eq_prod`, with coordinates indexed by any finite type `ι`; we
reindex by `Fin (card ι)`, which preserves the product measure. -/
theorem lintegral_fintype_prod_eq_prod {α : Type*} [MeasurableSpace α] {ι : Type*} [Fintype ι]
    (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)] (f : ι → α → ENNReal)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ι → α, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  let e := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft μ e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact lintegral_fin_prod_eq_prod _ _ fun i => hf _

/-- Lebesgue measure on `ℂ^ι` restricted to the unit polydisk `∏ᵢ {|zᵢ| < 1}` is the product
of the area measures restricted to the unit disk. -/
theorem restrict_polydisk (ι : Type*) [Fintype ι] :
    (volume : Measure (ι → ℂ)).restrict (univ.pi fun _ => Metric.ball (0 : ℂ) 1)
      = Measure.pi fun _ => (volume : Measure ℂ).restrict (Metric.ball 0 1) := by
  rw [volume_pi, Measure.restrict_pi_pi]

/-- If `γ ≤ -1`, then `∫_{|z|<1} |z|^{2γ} dA = ∞` as a lower Lebesgue integral: the weight is
measurable, so finiteness of this integral would contradict
`integrableOn_norm_rpow_ball_iff`. -/
theorem lintegral_enorm_ball_eq_top {γ : ℝ} (hγ : ¬ -1 < γ) :
    ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖‖z‖ ^ (2 * γ)‖ₑ = ⊤ := by
  have hi := (integrableOn_norm_rpow_ball_iff γ).not.2 hγ
  by_contra h
  exact hi ⟨(measurable_norm.pow_const _).aestronglyMeasurable, lt_top_iff_ne_top.2 h⟩

/-- For every real `γ`, the lower integral `∫_{|z|<1} |z|^{2γ} dA` is nonzero: it is
`π / (γ + 1) > 0` when `γ > -1` and `∞` otherwise. This rules out `∞ · 0` cancellations in
the product formula. -/
theorem lintegral_enorm_ball_ne_zero (γ : ℝ) :
    ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖‖z‖ ^ (2 * γ)‖ₑ ≠ 0 := by
  by_cases hγ : -1 < γ
  · rw [← ofReal_integral_norm_eq_lintegral_enorm
      ((integrableOn_norm_rpow_ball_iff γ).2 hγ)]
    have : ∀ z : ℂ, ‖‖z‖ ^ (2 * γ)‖ = ‖z‖ ^ (2 * γ) := fun z =>
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)
    simp_rw [this, integral_norm_rpow_ball hγ]
    have : 0 < γ + 1 := by linarith
    positivity
  · rw [lintegral_enorm_ball_eq_top hγ]
    exact ENNReal.top_ne_zero

/-- **Polydisk integral.** If `γᵢ > -1` for every `i`, then on the open unit polydisk
`P = ∏ᵢ {|zᵢ| < 1} ⊂ ℂ^ι` with Lebesgue measure,
`∫_P ∏ᵢ |zᵢ|^{2γᵢ} = ∏ᵢ π / (γᵢ + 1)`.
Fubini factors the integral into one-variable integrals, and the hypothesis `γᵢ > -1` is
used in `integral_norm_rpow_ball` to evaluate each factor. -/
theorem integral_prod_norm_rpow_polydisk {ι : Type*} [Fintype ι] (γ : ι → ℝ)
    (hγ : ∀ i, -1 < γ i) :
    ∫ z in univ.pi (fun _ => Metric.ball (0 : ℂ) 1), ∏ i, ‖z i‖ ^ (2 * γ i)
      = ∏ i, Real.pi / (γ i + 1) := by
  rw [restrict_polydisk]
  refine (integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun i (z : ℂ) => ‖z‖ ^ (2 * γ i))).trans ?_
  exact Finset.prod_congr rfl fun i _ => integral_norm_rpow_ball (hγ i)

/-- **Polydisk integrability.** On the open unit polydisk `P = ∏ᵢ {|zᵢ| < 1} ⊂ ℂ^ι` with
Lebesgue measure, the monomial weight `∏ᵢ |zᵢ|^{2γᵢ}` is integrable if and only if `γᵢ > -1`
for every `i`. If all `γᵢ > -1`, a product of integrable one-variable factors is integrable.
Conversely, the lower integral of the weight is `∏ᵢ ∫_{|z|<1} |z|^{2γᵢ}`; every factor is
nonzero, so if some `γⱼ ≤ -1` the factor `j` is `∞` and so is the product. -/
theorem integrableOn_prod_norm_rpow_polydisk_iff {ι : Type*} [Fintype ι] (γ : ι → ℝ) :
    IntegrableOn (fun z : ι → ℂ => ∏ i, ‖z i‖ ^ (2 * γ i))
      (univ.pi fun _ => Metric.ball (0 : ℂ) 1) ↔ ∀ i, -1 < γ i := by
  rw [IntegrableOn, restrict_polydisk]
  constructor
  · intro h j
    by_contra hj
    have hfin := h.hasFiniteIntegral
    rw [HasFiniteIntegral] at hfin
    simp_rw [enorm_eq_nnnorm, nnnorm_prod, ENNReal.ofNNReal_finsetProd, ← enorm_eq_nnnorm] at hfin
    rw [lintegral_fintype_prod_eq_prod _ (fun i (z : ℂ) => ‖‖z‖ ^ (2 * γ i)‖ₑ)
      (fun i => (measurable_norm.pow_const _).enorm)] at hfin
    refine absurd hfin (not_lt.2 (top_le_iff.2 ?_))
    exact WithTop.prod_eq_top (Finset.mem_univ j) (lintegral_enorm_ball_eq_top hj)
      (fun i _ => lintegral_enorm_ball_ne_zero (γ i))
  · intro h
    exact Integrable.fintype_prod (f := fun i (z : ℂ) => ‖z‖ ^ (2 * γ i))
      fun i => (integrableOn_norm_rpow_ball_iff _).2 (h i)

end RicciFlow.Kahler
