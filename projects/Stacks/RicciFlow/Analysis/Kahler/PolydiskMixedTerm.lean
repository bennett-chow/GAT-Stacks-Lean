/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.Kahler.PolydiskIntegrability

/-! # The mixed term `f^p J^{1-p}` on the unit polydisk

Let `P = {z ∈ ℂⁿ : |z_i| < 1 for every i}` be the open unit polydisk with Lebesgue measure.
Fix real exponents `a_i`, `b_i` and a real `p`, and put
`m_i = p a_i - (p - 1) b_i`.

* **Exact mixed term.** The function
  `(∏ᵢ |z_i|^{2a_i})^p (∏ᵢ |z_i|^{2b_i})^{1-p}` is integrable on `P` if and only if
  `m_i > -1` for every `i`, and then its integral is `∏ᵢ π / (m_i + 1)`.
* **Sharp comparison.** Let `p ≥ 1`, and let `f`, `J` be measurable functions comparable to
  the monomials: `cf ∏ |z_i|^{2a_i} ≤ f ≤ Cf ∏ |z_i|^{2a_i}` and
  `c ∏ |z_i|^{2b_i} ≤ J ≤ C ∏ |z_i|^{2b_i}` almost everywhere on `P`, with positive
  constants. Then `f^p J^{1-p}` is integrable on `P` if and only if `m_i > -1` for every `i`.
  So the integrability test cannot be weakened.
* **Explicit exponent.** If `a_i > -1` for every `i` (the klt condition for `f`), then
  `p₀ = 1 + 1 / (1 + Σᵢ |b_i - a_i| / (a_i + 1))` satisfies `p₀ > 1` and `m_i > -1` for
  every `i` at `p = p₀`.

This is the step of the klt divisor argument
(`threetheorems/foundations/kahler-ricci-flow/analytic-minimal-model-program/`
`lean-klt-divisor-step.html#advance`, DG Stacks worker request #50) that bounds
`∫ J (f / J)^p = ∫ f^p J^{1-p}` for some `p > 1`. The site already publishes the sufficiency
half (`Real.jacobian_chart_bound`, `Real.exists_klt_exponent`, `Real.jacobian_ratio_power`,
`MeasureTheory.integrable_crossing_power`, `HasKltCharts.integrable`); here we add the
converse, the exact value and the explicit exponent.

*Proof.* Off the coordinate hyperplanes `{z_i = 0}`, a null set, every `|z_i|` is positive,
so `(|z_i|^{2a_i})^p (|z_i|^{2b_i})^{1-p} = |z_i|^{2(p a_i + (1-p) b_i)} = |z_i|^{2m_i}`.
Hence the mixed term equals the monomial `∏ᵢ |z_i|^{2m_i}` almost everywhere, and the
polydisk test (`integrableOn_prod_norm_rpow_polydisk_iff`, `integral_prod_norm_rpow_polydisk`)
applies. For the comparison, `t ↦ t^p` is increasing (`p ≥ 0`) and `t ↦ t^{1-p}` is
decreasing on `(0, ∞)` (`1 - p ≤ 0`). So the upper bound on `f` and the *lower* bound on `J`
give `f^p J^{1-p} ≤ Cf^p c^{1-p} · (mixed term)`, and the lower bound on `f` and the *upper*
bound on `J` give `f^p J^{1-p} ≥ cf^p C^{1-p} · (mixed term)`. For the explicit exponent,
with `δ = p₀ - 1 = 1/(1+S)` we have `m_i + 1 = (a_i + 1) - δ (b_i - a_i)` and
`δ |b_i - a_i| < a_i + 1` because `|b_i - a_i| / (a_i + 1) ≤ S < 1 + S`.
-/

open MeasureTheory Set

namespace RicciFlow.Kahler

/-- Almost every point of `ℂ^ι` (Lebesgue measure) has all coordinates nonzero: each
coordinate hyperplane `{z_i = 0}` is a null set, and there are finitely many. -/
theorem ae_forall_coord_ne_zero (ι : Type*) [Fintype ι] :
    ∀ᵐ z : ι → ℂ ∂(volume : Measure (ι → ℂ)), ∀ i, z i ≠ 0 := by
  rw [volume_pi]
  exact Filter.eventually_all.2 fun i => Measure.ae_eval_ne _ i 0

/-- **Pointwise identity for the mixed term.** If every coordinate `z_i` is nonzero, then
`(∏ᵢ |z_i|^{2a_i})^p (∏ᵢ |z_i|^{2b_i})^{1-p} = ∏ᵢ |z_i|^{2(p a_i - (p-1) b_i)}`.
Positivity of `|z_i|` is used for `r^x r^y = r^{x+y}`; at `z_i = 0` this can fail
(for instance `0^0 = 1`). -/
theorem mixed_eq_prod_norm_rpow {ι : Type*} [Fintype ι] (a b : ι → ℝ) (p : ℝ) {z : ι → ℂ}
    (hz : ∀ i, z i ≠ 0) :
    (∏ i, ‖z i‖ ^ (2 * a i)) ^ p * (∏ i, ‖z i‖ ^ (2 * b i)) ^ (1 - p)
      = ∏ i, ‖z i‖ ^ (2 * (p * a i - (p - 1) * b i)) := by
  have h0 : ∀ (γ : ι → ℝ) i, i ∈ Finset.univ → 0 ≤ ‖z i‖ ^ (2 * γ i) :=
    fun γ i _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.finsetProd_rpow _ _ (h0 a), ← Real.finsetProd_rpow _ _ (h0 b),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hr : 0 < ‖z i‖ := norm_pos_iff.2 (hz i)
  rw [← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
  congr 1
  ring

/-- Almost everywhere on the unit polydisk, the mixed term equals the monomial
`∏ᵢ |z_i|^{2m_i}` with `m_i = p a_i - (p-1) b_i` (by `mixed_eq_prod_norm_rpow` off the
coordinate hyperplanes). -/
theorem mixed_ae_eq_prod_norm_rpow {ι : Type*} [Fintype ι] (a b : ι → ℝ) (p : ℝ) :
    (fun z : ι → ℂ => (∏ i, ‖z i‖ ^ (2 * a i)) ^ p * (∏ i, ‖z i‖ ^ (2 * b i)) ^ (1 - p))
      =ᵐ[volume.restrict (univ.pi fun _ => Metric.ball (0 : ℂ) 1)]
    fun z => ∏ i, ‖z i‖ ^ (2 * (p * a i - (p - 1) * b i)) :=
  (ae_restrict_of_ae (ae_forall_coord_ne_zero ι)).mono fun _ hz =>
    mixed_eq_prod_norm_rpow a b p hz

/-- **Exact mixed term, integrability.** On the open unit polydisk `P ⊂ ℂ^ι` with Lebesgue
measure, for any real `a_i`, `b_i`, `p`, the mixed term
`(∏ᵢ |z_i|^{2a_i})^p (∏ᵢ |z_i|^{2b_i})^{1-p}` is integrable if and only if
`m_i = p a_i - (p-1) b_i > -1` for every `i`. No sign condition on `p` is needed: the mixed
term is the monomial `∏ᵢ |z_i|^{2m_i}` almost everywhere. -/
theorem integrableOn_mixed_polydisk_iff {ι : Type*} [Fintype ι] (a b : ι → ℝ) (p : ℝ) :
    IntegrableOn
      (fun z : ι → ℂ => (∏ i, ‖z i‖ ^ (2 * a i)) ^ p * (∏ i, ‖z i‖ ^ (2 * b i)) ^ (1 - p))
      (univ.pi fun _ => Metric.ball (0 : ℂ) 1) ↔
    ∀ i, -1 < p * a i - (p - 1) * b i :=
  (integrable_congr (mixed_ae_eq_prod_norm_rpow a b p)).trans
    (integrableOn_prod_norm_rpow_polydisk_iff _)

/-- **Exact mixed term, value.** If `m_i = p a_i - (p-1) b_i > -1` for every `i`, then
`∫_P (∏ᵢ |z_i|^{2a_i})^p (∏ᵢ |z_i|^{2b_i})^{1-p} = ∏ᵢ π / (m_i + 1)`.
The hypothesis is used to evaluate each one-variable factor `∫_{|z|<1} |z|^{2m_i}`. -/
theorem integral_mixed_polydisk {ι : Type*} [Fintype ι] (a b : ι → ℝ) (p : ℝ)
    (hm : ∀ i, -1 < p * a i - (p - 1) * b i) :
    ∫ z in univ.pi (fun _ => Metric.ball (0 : ℂ) 1),
        (∏ i, ‖z i‖ ^ (2 * a i)) ^ p * (∏ i, ‖z i‖ ^ (2 * b i)) ^ (1 - p)
      = ∏ i, Real.pi / (p * a i - (p - 1) * b i + 1) :=
  (integral_congr_ae (mixed_ae_eq_prod_norm_rpow a b p)).trans
    (integral_prod_norm_rpow_polydisk _ hm)

/-- **Sharp comparison for `f^p J^{1-p}`.** Let `p ≥ 1` and let `f`, `J` be a.e. strongly
measurable on the unit polydisk `P`, with positive constants `c, C, cf, Cf` such that a.e.
on `P`
`cf ∏ |z_i|^{2a_i} ≤ f ≤ Cf ∏ |z_i|^{2a_i}` and `c ∏ |z_i|^{2b_i} ≤ J ≤ C ∏ |z_i|^{2b_i}`.
Then `f^p J^{1-p}` is integrable on `P` if and only if `p a_i - (p-1) b_i > -1` for all `i`.

Sufficiency uses the upper bound on `f` (with `p ≥ 0`) and the lower bound on `J` (with
`1 - p ≤ 0`, so `t ↦ t^{1-p}` is decreasing), plus measurability of `f`, `J`. Necessity uses
the lower bound on `f` and the upper bound on `J`; then the mixed term is at most
`(cf^p C^{1-p})⁻¹ f^p J^{1-p}`. Both reduce to `integrableOn_mixed_polydisk_iff`. -/
theorem integrableOn_mixed_comparison_iff {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    {p c C cf Cf : ℝ} {f J : (ι → ℂ) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (univ.pi fun _ => Metric.ball (0 : ℂ) 1)))
    (hJ_meas : AEStronglyMeasurable J (volume.restrict (univ.pi fun _ => Metric.ball (0 : ℂ) 1)))
    (hp : 1 ≤ p) (hc : 0 < c) (hC : 0 < C) (hcf : 0 < cf) (hCf : 0 < Cf)
    (hf : ∀ᵐ z ∂volume.restrict (univ.pi fun _ => Metric.ball (0 : ℂ) 1),
      cf * ∏ i, ‖z i‖ ^ (2 * a i) ≤ f z ∧ f z ≤ Cf * ∏ i, ‖z i‖ ^ (2 * a i))
    (hJ : ∀ᵐ z ∂volume.restrict (univ.pi fun _ => Metric.ball (0 : ℂ) 1),
      c * ∏ i, ‖z i‖ ^ (2 * b i) ≤ J z ∧ J z ≤ C * ∏ i, ‖z i‖ ^ (2 * b i)) :
    IntegrableOn (fun z => f z ^ p * J z ^ (1 - p)) (univ.pi fun _ => Metric.ball (0 : ℂ) 1) ↔
      ∀ i, -1 < p * a i - (p - 1) * b i := by
  have hp0 : 0 ≤ p := by linarith
  have hq : 1 - p ≤ 0 := by linarith
  have hprod : ∀ (γ : ι → ℝ) (z : ι → ℂ), (∀ i, z i ≠ 0) → 0 < ∏ i, ‖z i‖ ^ (2 * γ i) :=
    fun γ z hz => Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (norm_pos_iff.2 (hz i)) _
  have hgood := ae_restrict_of_ae (μ := volume)
    (s := univ.pi fun _ => Metric.ball (0 : ℂ) 1) (ae_forall_coord_ne_zero ι)
  rw [← integrableOn_mixed_polydisk_iff a b p]
  constructor
  · -- Necessity: the mixed term is bounded by a constant multiple of `f^p J^{1-p}`.
    intro h
    have hK : 0 < cf ^ p * C ^ (1 - p) :=
      mul_pos (Real.rpow_pos_of_pos hcf _) (Real.rpow_pos_of_pos hC _)
    refine Integrable.mono' (h.const_mul (cf ^ p * C ^ (1 - p))⁻¹) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      fun_prop
    filter_upwards [hgood, hf, hJ] with z hz hfz hJz
    have hA := hprod a z hz
    have hB := hprod b z hz
    have hJpos : 0 < J z := lt_of_lt_of_le (mul_pos hc hB) hJz.1
    have h1 : (cf * ∏ i, ‖z i‖ ^ (2 * a i)) ^ p ≤ f z ^ p :=
      Real.rpow_le_rpow (mul_pos hcf hA).le hfz.1 hp0
    have h2 : (C * ∏ i, ‖z i‖ ^ (2 * b i)) ^ (1 - p) ≤ J z ^ (1 - p) :=
      Real.rpow_le_rpow_of_nonpos hJpos hJz.2 hq
    rw [Real.mul_rpow hcf.le hA.le] at h1
    rw [Real.mul_rpow hC.le hB.le] at h2
    have h3 := mul_le_mul h1 h2
      (mul_nonneg (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg hB.le _))
      (Real.rpow_nonneg ((mul_pos hcf hA).le.trans hfz.1) _)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hB.le _)),
      le_inv_mul_iff₀ hK]
    calc cf ^ p * C ^ (1 - p) *
          ((∏ i, ‖z i‖ ^ (2 * a i)) ^ p * (∏ i, ‖z i‖ ^ (2 * b i)) ^ (1 - p))
        = cf ^ p * (∏ i, ‖z i‖ ^ (2 * a i)) ^ p *
          (C ^ (1 - p) * (∏ i, ‖z i‖ ^ (2 * b i)) ^ (1 - p)) := by ring
      _ ≤ f z ^ p * J z ^ (1 - p) := h3
  · -- Sufficiency: `f^p J^{1-p}` is bounded by a constant multiple of the mixed term.
    intro h
    refine Integrable.mono' (h.const_mul (Cf ^ p * c ^ (1 - p))) ?_ ?_
    · exact ((hf_meas.aemeasurable.pow_const p).mul
        (hJ_meas.aemeasurable.pow_const (1 - p))).aestronglyMeasurable
    filter_upwards [hgood, hf, hJ] with z hz hfz hJz
    have hA := hprod a z hz
    have hB := hprod b z hz
    have hf0 : 0 ≤ f z := (mul_pos hcf hA).le.trans hfz.1
    have hJ0 : 0 ≤ J z := (mul_pos hc hB).le.trans hJz.1
    have h1 : f z ^ p ≤ (Cf * ∏ i, ‖z i‖ ^ (2 * a i)) ^ p :=
      Real.rpow_le_rpow hf0 hfz.2 hp0
    have h2 : J z ^ (1 - p) ≤ (c * ∏ i, ‖z i‖ ^ (2 * b i)) ^ (1 - p) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hc hB) hJz.1 hq
    rw [Real.mul_rpow hCf.le hA.le] at h1
    rw [Real.mul_rpow hc.le hB.le] at h2
    have h3 := mul_le_mul h1 h2 (Real.rpow_nonneg hJ0 _)
      (mul_nonneg (Real.rpow_nonneg hCf.le _) (Real.rpow_nonneg hA.le _))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hf0 _) (Real.rpow_nonneg hJ0 _))]
    calc f z ^ p * J z ^ (1 - p)
        ≤ Cf ^ p * (∏ i, ‖z i‖ ^ (2 * a i)) ^ p *
          (c ^ (1 - p) * (∏ i, ‖z i‖ ^ (2 * b i)) ^ (1 - p)) := h3
      _ = Cf ^ p * c ^ (1 - p) *
          ((∏ i, ‖z i‖ ^ (2 * a i)) ^ p * (∏ i, ‖z i‖ ^ (2 * b i)) ^ (1 - p)) := by ring

/-- **Explicit exponent.** If `a_i > -1` for every `i` (the klt condition), put
`S = Σᵢ |b_i - a_i| / (a_i + 1) ≥ 0` and `p₀ = 1 + 1 / (1 + S)`. Then `p₀ > 1`, and
`m_i = p₀ a_i - (p₀ - 1) b_i > -1` for every `i`. Indeed, with `δ = p₀ - 1 = 1/(1+S) > 0`,
`m_i + 1 = (a_i + 1) - δ (b_i - a_i) ≥ (a_i + 1) - δ |b_i - a_i|`, and
`δ |b_i - a_i| < a_i + 1` because the single term `|b_i - a_i| / (a_i + 1)` is at most
`S < 1 + S`. The hypothesis `a_i > -1` makes each denominator `a_i + 1` positive. -/
theorem explicit_mixed_exponent {ι : Type*} [Fintype ι] (a b : ι → ℝ) (ha : ∀ i, -1 < a i) :
    let p₀ := 1 + 1 / (1 + ∑ i, |b i - a i| / (a i + 1))
    1 < p₀ ∧ ∀ i, -1 < p₀ * a i - (p₀ - 1) * b i := by
  dsimp only
  have hpos : ∀ i, 0 < a i + 1 := fun i => by linarith [ha i]
  set S := ∑ i, |b i - a i| / (a i + 1) with hS_def
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (hpos i).le
  have hδ : 0 < 1 / (1 + S) := by positivity
  refine ⟨by linarith, fun i => ?_⟩
  have ht : |b i - a i| / (a i + 1) ≤ S :=
    Finset.single_le_sum (f := fun j => |b j - a j| / (a j + 1))
      (fun j _ => div_nonneg (abs_nonneg _) (hpos j).le) (Finset.mem_univ i)
  have key : 1 / (1 + S) * |b i - a i| < a i + 1 := by
    have h1 : |b i - a i| ≤ S * (a i + 1) := by rwa [div_le_iff₀ (hpos i)] at ht
    have h2 : (a i + 1) * (1 + S) = (a i + 1) + S * (a i + 1) := by ring
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by linarith)]
    linarith [hpos i]
  have hle := mul_le_mul_of_nonneg_left (le_abs_self (b i - a i)) hδ.le
  have heq : (1 + 1 / (1 + S)) * a i - (1 + 1 / (1 + S) - 1) * b i
      = a i - 1 / (1 + S) * (b i - a i) := by ring
  rw [heq]
  linarith

end RicciFlow.Kahler
