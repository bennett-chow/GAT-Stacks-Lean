/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.GradientEnergyDifference
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic


/-! Integral Cauchy--Schwarz for actual tangent vectors and scalar gradients,
with quantitative lower-limit and bounded-energy pairing estimates. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator

/-- Cauchy--Schwarz for actual varying tangent vectors integrated on one
observation. All three integrability requirements are retained explicitly. -/
theorem integral_metric_inner_sq_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (a : X → M)
    (V W : ∀ x, TangentSpace I (a x))
    (hV : Integrable (fun x => g.inner (a x) (V x) (V x)) μ)
    (hW : Integrable (fun x => g.inner (a x) (W x) (W x)) μ)
    (hVW : Integrable (fun x => g.inner (a x) (V x) (W x)) μ) :
    (∫ x, g.inner (a x) (V x) (W x) ∂μ) ^ 2 ≤
      (∫ x, g.inner (a x) (V x) (V x) ∂μ) *
        ∫ x, g.inner (a x) (W x) (W x) ∂μ := by
  have hpoint (t : ℝ) (x : X) : 0 ≤
      g.inner (a x) (V x) (V x) * (t * t) +
        2 * g.inner (a x) (V x) (W x) * t + g.inner (a x) (W x) (W x) := by
    have hh := metric_inner_self_nonneg g (a x) (t • V x + W x)
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul] at hh
    rw [g.symm (a x) (W x) (V x)] at hh
    nlinarith only [hh]
  have hquad (t : ℝ) : 0 ≤
      (∫ x, g.inner (a x) (V x) (V x) ∂μ) * (t * t) +
        2 * (∫ x, g.inner (a x) (V x) (W x) ∂μ) * t +
          ∫ x, g.inner (a x) (W x) (W x) ∂μ := by
    have hh : 0 ≤ ∫ x, g.inner (a x) (V x) (V x) * (t * t) +
        2 * g.inner (a x) (V x) (W x) * t + g.inner (a x) (W x) (W x) ∂μ :=
      MeasureTheory.integral_nonneg (fun x => hpoint t x)
    have hi : Integrable (fun x => g.inner (a x) (V x) (V x) * (t * t) +
        2 * g.inner (a x) (V x) (W x) * t) μ :=
      (hV.mul_const (t * t)).add ((hVW.const_mul 2).mul_const t)
    rw [integral_add hi hW, integral_add (hV.mul_const (t * t))
      ((hVW.const_mul 2).mul_const t), integral_mul_const, integral_mul_const,
      integral_const_mul] at hh
    exact hh
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith only [hd]

/-- Integral Cauchy--Schwarz for actual scalar gradients on an observation. -/
theorem integral_grad_pairing_sq_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (a : X → M) (u v : M → ℝ)
    (hu : Integrable (fun x => normGradSqFun g u (a x)) μ)
    (hv : Integrable (fun x => normGradSqFun g v (a x)) μ)
    (hpair : Integrable (fun x =>
      g.inner (a x) (gradFun g u (a x)) (gradFun g v (a x))) μ) :
    (∫ x, g.inner (a x) (gradFun g u (a x)) (gradFun g v (a x)) ∂μ) ^ 2 ≤
      (∫ x, normGradSqFun g u (a x) ∂μ) * ∫ x, normGradSqFun g v (a x) ∂μ := by
  exact integral_metric_inner_sq_le (I := I) g μ a
    (fun x => gradFun g u (a x)) (fun x => gradFun g v (a x)) hu hv hpair

/-- A convergent pairing and a bounded test energy force a quantitative lower
bound for the lower limit of the source energies. The positive denominator is
explicit, so diverging source energy causes no multiplication-by-infinity issue. -/
theorem pairing_sq_div_le_liminf_energy
    (A B p : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) {pLim Bmax : ℝ}
    (hp : Tendsto p atTop (𝓝 pLim)) (hB : 0 < Bmax)
    (hlimsup : ∀ ε > 0, ∀ᶠ n in atTop, B n ≤ Bmax + ε)
    (hpair : ∀ n, p n ^ 2 ≤ A n * B n) :
    ENNReal.ofReal (pLim ^ 2 / Bmax) ≤
      Filter.liminf (fun n => ENNReal.ofReal (A n)) atTop := by
  have hε (ε : ℝ) (hε : 0 < ε) : ENNReal.ofReal (pLim ^ 2 / (Bmax + ε)) ≤
      Filter.liminf (fun n => ENNReal.ofReal (A n)) atTop := by
    have hden : 0 < Bmax + ε := add_pos hB hε
    have hlim : Tendsto (fun n => ENNReal.ofReal (p n ^ 2 / (Bmax + ε))) atTop
        (𝓝 (ENNReal.ofReal (pLim ^ 2 / (Bmax + ε)))) :=
      ENNReal.tendsto_ofReal ((hp.pow 2).div_const _)
    rw [← hlim.liminf_eq]
    refine Filter.liminf_le_liminf ?_
    filter_upwards [hlimsup ε hε] with n hn
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ hden).mpr
    exact (hpair n).trans (mul_le_mul_of_nonneg_left hn (hA n))
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (pLim ^ 2 / (Bmax + 1 / (n + 1 : ℝ))))
      atTop (𝓝 (ENNReal.ofReal (pLim ^ 2 / Bmax))) := by
    apply ENNReal.tendsto_ofReal
    have hcont : ContinuousAt (fun t : ℝ => pLim ^ 2 / (Bmax + t)) 0 :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id)
        (by simpa only [add_zero] using hB.ne')
    convert hcont.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) using 1 <;>
      first | rfl | simp only [add_zero]
  exact le_of_tendsto ht (Eventually.of_forall fun n => hε _ (by positivity))

end RicciFlow.Analysis.Estimates

namespace RicciFlow.Analysis.Estimates

/-- A bounded source energy and vanishing test energy annihilate every
convergent pairing satisfying the actual Cauchy--Schwarz bound. -/
theorem pairing_eq_zero_of_vanishing_test_energy
    (A B p : ℕ → ℝ) {C pLim : ℝ}
    (hA : ∀ᶠ n in atTop, A n ≤ C) (hB : ∀ n, 0 ≤ B n)
    (hBlim : Tendsto B atTop (𝓝 0)) (hp : Tendsto p atTop (𝓝 pLim))
    (hpair : ∀ n, p n ^ 2 ≤ A n * B n) : pLim = 0 := by
  have hbound : ∀ᶠ n in atTop, p n ^ 2 ≤ C * B n := by
    filter_upwards [hA] with n hn
    exact (hpair n).trans (mul_le_mul_of_nonneg_right hn (hB n))
  have hh := le_of_tendsto_of_tendsto (hp.pow 2) (hBlim.const_mul C) hbound
  simp only [mul_zero] at hh
  nlinarith only [hh, sq_nonneg pLim]

end RicciFlow.Analysis.Estimates

namespace RicciFlow.Analysis.Estimates

/-- Uniform source energy and an upper test-energy limit bound the limiting
pairing, including the case of zero test energy. -/
theorem pairing_sq_le_of_energy_bounds
    (A B p : ℕ → ℝ) {C pLim Bmax : ℝ}
    (hC : 0 ≤ C) (hA : ∀ᶠ n in atTop, A n ≤ C) (hB : ∀ n, 0 ≤ B n)
    (hp : Tendsto p atTop (𝓝 pLim))
    (hlimsup : ∀ ε > 0, ∀ᶠ n in atTop, B n ≤ Bmax + ε)
    (hpair : ∀ n, p n ^ 2 ≤ A n * B n) : pLim ^ 2 ≤ C * Bmax := by
  have hε (ε : ℝ) (hε : 0 < ε) : pLim ^ 2 ≤ C * (Bmax + ε) := by
    apply le_of_tendsto (hp.pow 2)
    filter_upwards [hA, hlimsup ε hε] with n hn hBn
    exact (hpair n).trans ((mul_le_mul_of_nonneg_right hn (hB n)).trans
      (mul_le_mul_of_nonneg_left hBn hC))
  have ht : Tendsto (fun n : ℕ => C * (Bmax + 1 / (n + 1 : ℝ)))
      atTop (𝓝 (C * Bmax)) := by
    have hcont : ContinuousAt (fun t : ℝ => C * (Bmax + t)) 0 := by fun_prop
    convert hcont.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) using 1 <;>
      first | rfl | simp only [add_zero]
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (Eventually.of_forall fun n => hε _ (by positivity))

end RicciFlow.Analysis.Estimates
