module

public import GenericTypeI.Defs.Blackbox12Preview
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Group.Convolution
public import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
public import DifferentialGeometry.Geometry.Operator.Laplacian.Euclidean

/-!
# Positive-Dimensional ($n = 1$) Euclidean Gaussian Non-Vacuity Witnesses
for Repaired Black Boxes 1 & 2

This module (`GenericTypeI.Defs.Blackbox12Witness`, namespace `GenericTypeI.Audit`) adapts the
genuine positive-dimensional ($n = 1$) static Euclidean Gaussian `MetricFlow` / `MetricFlowPair`
construction from `x-p1-bb12-refuter-v2` directly to the repaired definitions in
`DGExt.Geometry.Flow.RicciFlow.MetricFlow.Tangent` and `GenericTypeI.Defs.Blackbox12Preview`:

1. **Genuine Positive-Dimensional ($n = 1$) Static Euclidean Gaussian `MetricFlow` &
   `MetricFlowPair`** (`euclideanOneMetricFlow`, `euclideanOneMetricFlowPair`,
   `euclideanOneZeroMetricFlowPair`), with spatial slices isometric to the Euclidean line
   $\mathbb{R}$ (`Module.finrank ℝ ℝ = 1`) and 1D Gaussian conjugate heat kernel measures
   $\nu_{(x, t); s} = \mathcal{N}(x, 2(t - s))$ with density
   $(4\pi(t - s))^{-1/2} \exp(-(y - x)^2 / (4(t - s)))$, proving unconditionally (`nu_self`,
   `phi_lipschitz`, `reproduction`, `IsStaticMetricFlow`, `IsIntrinsic`, and exact $H_1 = 4$
   concentration `IsHConcentrated (hnConcentrationConst 1)`).
2. **Positive-Dimensional ($n = 1$) Non-Vacuity of Repaired Black Box 1 Hypotheses & Conclusions**
   (`euclideanOneRegularPointChart`, `euclideanOne_regularPartOfDim_one`,
   `euclideanOneSpacetimeData`, `euclideanOneSpacetimePairData`,
   `bamCompactSec9_4Hypotheses_euclideanOne`, `smoothConvergenceSet_euclideanOne_eq_univ`,
   `smoothConvergenceSet_euclideanOne_nonempty`, `isChartSmoothCloseAt_euclideanOne_id`).
3. **Non-Vacuity Witnesses & Refutation-Resolution Verification for Repaired Black Box 2**
   (`tendsto_variance_euclideanOneZeroMu`, `euclideanOneZero_pairNashEntropy_eq_zero`,
   `noncollapsedMetricFlowPair_euclideanOneZero`,
   `isGeneralNoncollapsedSmoothFLimit_pointIioZero`,
   `parabolicRescale_I_eq_Ioo`, `parabolicRescale_I_eq_Ico`,
   `isLeftOpenInterval_parabolicRescale_Ioo`, `isLUB_parabolicRescale_Ioo_zero`,
   `isChartSmoothCloseAt_pointIicZero_endpoint_id`,
   `isChartSmoothCloseAt_pointIicZero_endpoint_wild`,
   `not_isClosedRicciFlowPairRepresentation_pointIicZero`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped ENNReal NNReal Topology Manifold ContDiff

namespace GenericTypeI.Audit

universe u

/-!
## Part 1: Genuine Positive-Dimensional ($n = 1$) Static Euclidean Gaussian `MetricFlow` &
`MetricFlowPair`
-/

/-! ### Strict monotonicity, range, and inverse of `bamlerErf` -/

/-- `bamlerErf` is differentiable everywhere on $\mathbb{R}$. -/
theorem differentiable_bamlerErf : Differentiable ℝ bamlerErf :=
  fun x => (hasDerivAt_bamlerErf x).differentiableAt

/-- The derivative of `bamlerErf` at $x$ is `bamlerErfIntegrand x > 0`. -/
theorem deriv_bamlerErf (x : ℝ) : deriv bamlerErf x = bamlerErfIntegrand x :=
  (hasDerivAt_bamlerErf x).deriv

/-- Bamler's error function $\Phi = \mathrm{bamlerErf} : \mathbb{R} \to (0, 1)$ is strictly
increasing on $\mathbb{R}$. -/
theorem strictMono_bamlerErf : StrictMono bamlerErf := by
  apply strictMono_of_deriv_pos
  intro x
  rw [deriv_bamlerErf]
  exact bamlerErfIntegrand_pos x

/-- Every $y \in (0, 1)$ lies in the range of `bamlerErf`. -/
theorem exists_bamlerErf_eq {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∃ x : ℝ, bamlerErf x = y := by
  obtain ⟨a, ha⟩ := (tendsto_bamlerErf_atBot.eventually (gt_mem_nhds hy.1)).exists
  obtain ⟨b, hb⟩ := (tendsto_bamlerErf_atTop.eventually (lt_mem_nhds hy.2)).exists
  have hab : a ≤ b := strictMono_bamlerErf.le_iff_le.mp (ha.le.trans hb.le)
  have hy_mem : y ∈ Icc (bamlerErf a) (bamlerErf b) := ⟨ha.le, hb.le⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab continuous_bamlerErf.continuousOn hy_mem
  exact ⟨x, hx⟩

open Classical in
/-- The inverse $\Phi^{-1} : (0, 1) \to \mathbb{R}$ of Bamler's error function `bamlerErf`,
extended by $0$ outside $(0, 1)$. -/
def bamlerErfInv (y : ℝ) : ℝ :=
  if hy : y ∈ Ioo (0 : ℝ) 1 then (exists_bamlerErf_eq hy).choose else 0

/-- Right-inverse identity $\Phi(\Phi^{-1}(y)) = y$ for all $y \in (0, 1)$. -/
@[simp]
theorem bamlerErf_bamlerErfInv {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    bamlerErf (bamlerErfInv y) = y := by
  unfold bamlerErfInv
  rw [dite_eq_left_of_eq_true (eq_true hy)]
  exact (exists_bamlerErf_eq hy).choose_spec

/-- Left-inverse identity $\Phi^{-1}(\Phi(x)) = x$ for all $x \in \mathbb{R}$. -/
@[simp]
theorem bamlerErfInv_bamlerErf (x : ℝ) :
    bamlerErfInv (bamlerErf x) = x := by
  have hx : bamlerErf x ∈ Ioo (0 : ℝ) 1 := ⟨bamlerErf_pos x, bamlerErf_lt_one x⟩
  exact strictMono_bamlerErf.injective (bamlerErf_bamlerErfInv hx)

/-! ### Exact Gaussian measure and convolution identities for `bamlerErf` -/

/-- The standard Ricci-flow Gaussian density `gaussianPDFReal 0 2` of mean $0$ and variance $2$
equals `bamlerErfIntegrand`. -/
theorem gaussianPDFReal_zero_two_eq_bamlerErfIntegrand (x : ℝ) :
    gaussianPDFReal 0 (2 : ℝ≥0) x = bamlerErfIntegrand x := by
  rw [gaussianPDFReal_def, bamlerErfIntegrand]
  dsimp only
  have h4 : (2 : ℝ) * Real.pi * ((2 : ℝ≥0) : ℝ) = 4 * Real.pi := by
    push_cast
    ring
  rw [h4, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]
  have hexp : -(x - 0) ^ 2 / (2 * ((2 : ℝ≥0) : ℝ)) = -x ^ 2 / 4 := by
    push_cast
    ring
  rw [hexp]
  congr 2
  ring

/-- Under `gaussianReal 0 2`, the measure of $(-\infty, w]$ is `ENNReal.ofReal (bamlerErf w)`. -/
theorem gaussianReal_zero_two_Iic (w : ℝ) :
    gaussianReal 0 (2 : ℝ≥0) (Iic w) = ENNReal.ofReal (bamlerErf w) := by
  rw [gaussianReal_apply_eq_integral 0 (by norm_num : (2 : ℝ≥0) ≠ 0) (Iic w),
    bamlerErf_eq_integral_Iic]
  congr 1
  refine setIntegral_congr_fun measurableSet_Iic fun x _ => ?_
  exact gaussianPDFReal_zero_two_eq_bamlerErfIntegrand x

/-- Pushing `gaussianReal 0 2` forward by $z \mapsto x + \sqrt{\tau} z$ for $\tau > 0$ yields
`gaussianReal x (Real.toNNReal (2 * τ))`. -/
theorem gaussianReal_zero_two_map_add_mul_sqrt {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    (gaussianReal 0 (2 : ℝ≥0)).map (fun z : ℝ => x + Real.sqrt τ * z) =
      gaussianReal x (Real.toNNReal (2 * τ)) := by
  have hcomp : (fun z : ℝ => x + Real.sqrt τ * z) =
      (fun u : ℝ => x + u) ∘ (fun z : ℝ => Real.sqrt τ * z) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · ring
  · ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_ofNat, Real.sq_sqrt hτ.le,
      Real.coe_toNNReal', max_eq_left (by positivity : (0 : ℝ) ≤ 2 * τ)]
    ring

/-- Pushing `gaussianReal 0 2` forward by $z \mapsto x - \sqrt{\tau} z$ for $\tau > 0$ yields
`gaussianReal x (Real.toNNReal (2 * τ))`. -/
theorem gaussianReal_zero_two_map_sub_mul_sqrt {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    (gaussianReal 0 (2 : ℝ≥0)).map (fun z : ℝ => x - Real.sqrt τ * z) =
      gaussianReal x (Real.toNNReal (2 * τ)) := by
  have hcomp : (fun z : ℝ => x - Real.sqrt τ * z) =
      (fun u : ℝ => x - u) ∘ (fun z : ℝ => Real.sqrt τ * z) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_sub]
  congr 1
  · ring
  · ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_ofNat, Real.sq_sqrt hτ.le,
      Real.coe_toNNReal', max_eq_left (by positivity : (0 : ℝ) ≤ 2 * τ)]
    ring

/-- Under `gaussianReal x (Real.toNNReal (2 * τ))` ($\tau > 0$), the measure of $(-\infty, w]$ is
`ENNReal.ofReal (bamlerErf ((w - x) / Real.sqrt τ))`. -/
theorem gaussianReal_Iic_of_pos {τ : ℝ} (hτ : 0 < τ) (x w : ℝ) :
    gaussianReal x (Real.toNNReal (2 * τ)) (Iic w) =
      ENNReal.ofReal (bamlerErf ((w - x) / Real.sqrt τ)) := by
  have hσ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  rw [← gaussianReal_zero_two_map_add_mul_sqrt hτ x,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  have hpre : (fun z : ℝ => x + Real.sqrt τ * z) ⁻¹' Iic w =
      Iic ((w - x) / Real.sqrt τ) := by
    ext z
    simp only [mem_preimage, mem_Iic]
    rw [le_div_iff₀ hσ]
    constructor <;> intro h <;> linarith
  rw [hpre, gaussianReal_zero_two_Iic]

/-- Under `gaussianReal x (Real.toNNReal (2 * τ))` ($\tau > 0$), the measure of $[w, \infty)$ is
`ENNReal.ofReal (bamlerErf ((x - w) / Real.sqrt τ))`. -/
theorem gaussianReal_Ici_of_pos {τ : ℝ} (hτ : 0 < τ) (x w : ℝ) :
    gaussianReal x (Real.toNNReal (2 * τ)) (Ici w) =
      ENNReal.ofReal (bamlerErf ((x - w) / Real.sqrt τ)) := by
  have hσ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  rw [← gaussianReal_zero_two_map_sub_mul_sqrt hτ x,
    Measure.map_apply (by fun_prop) measurableSet_Ici]
  have hpre : (fun z : ℝ => x - Real.sqrt τ * z) ⁻¹' Ici w =
      Iic ((x - w) / Real.sqrt τ) := by
    ext z
    simp only [mem_preimage, mem_Ici, mem_Iic]
    rw [le_div_iff₀ hσ]
    constructor <;> intro h <;> linarith
  rw [hpre, gaussianReal_zero_two_Iic]

/-- Bochner integral of $\mathbf{1}_{(-\infty, w]}$ against `gaussianReal x (Real.toNNReal (2 * τ))`
($\tau > 0$). -/
theorem integral_indicator_Iic_gaussianReal {τ : ℝ} (hτ : 0 < τ) (x w : ℝ) :
    (∫ y : ℝ, (Iic w).indicator (fun _ => (1 : ℝ)) y
      ∂gaussianReal x (Real.toNNReal (2 * τ))) =
    bamlerErf ((w - x) / Real.sqrt τ) := by
  rw [integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one,
    Measure.real_def, gaussianReal_Iic_of_pos hτ x w,
    ENNReal.toReal_ofReal (bamlerErf_pos _).le]

/-- Bochner integral of $\mathbf{1}_{[w, \infty)}$ against `gaussianReal x (Real.toNNReal (2 * τ))`
($\tau > 0$). -/
theorem integral_indicator_Ici_gaussianReal {τ : ℝ} (hτ : 0 < τ) (x w : ℝ) :
    (∫ y : ℝ, (Ici w).indicator (fun _ => (1 : ℝ)) y
      ∂gaussianReal x (Real.toNNReal (2 * τ))) =
    bamlerErf ((x - w) / Real.sqrt τ) := by
  rw [integral_indicator_const (1 : ℝ) measurableSet_Ici, smul_eq_mul, mul_one,
    Measure.real_def, gaussianReal_Ici_of_pos hτ x w,
    ENNReal.toReal_ofReal (bamlerErf_pos _).le]

/-- Exact Gaussian convolution identity for `bamlerErf` (positive slope): for $\tau, T > 0$ and
$x, y_0 \in \mathbb{R}$,
$$\int_{y \in \mathbb{R}} \Phi\left(\frac{y - y_0}{\sqrt{T}}\right)
  d\mathcal{N}(x, 2\tau)(y) = \Phi\left(\frac{x - y_0}{\sqrt{\tau + T}}\right).$$ -/
theorem integral_bamlerErf_sub_div_sqrt_gaussianReal
    {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) (x y₀ : ℝ) :
    (∫ y : ℝ, bamlerErf ((y - y₀) / Real.sqrt T)
      ∂gaussianReal x (Real.toNNReal (2 * τ))) =
    bamlerErf ((x - y₀) / Real.sqrt (τ + T)) := by
  let vτ : ℝ≥0 := Real.toNNReal (2 * τ)
  let vT : ℝ≥0 := Real.toNNReal (2 * T)
  let f : ℝ → ℝ := fun y => bamlerErf ((y - y₀) / Real.sqrt T)
  have hf_meas : Measurable f :=
    continuous_bamlerErf.measurable.comp (by fun_prop)
  have hf_nonneg : ∀ y : ℝ, 0 ≤ f y := fun y => (bamlerErf_pos _).le
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nonneg) hf_meas.aestronglyMeasurable]
  have hpoint : ∀ y : ℝ,
      ENNReal.ofReal (f y) =
        ∫⁻ z : ℝ, (Iic (0 : ℝ)).indicator 1 ((y₀ - y) + z)
          ∂gaussianReal 0 vT := by
    intro y
    have h1 := gaussianReal_Iic_of_pos hT 0 (y - y₀)
    simp only [sub_zero] at h1
    rw [← h1, ← lintegral_indicator_one measurableSet_Iic]
    refine lintegral_congr fun z => ?_
    have hiff : (y₀ - y) + z ∈ Iic (0 : ℝ) ↔ z ∈ Iic (y - y₀) := by
      simp only [mem_Iic]
      constructor <;> intro h <;> linarith
    by_cases hz : z ∈ Iic (y - y₀)
    · rw [indicator_of_mem hz, indicator_of_mem (hiff.mpr hz)]; rfl
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt hiff.mp hz)]
  simp_rw [hpoint]
  have hmap :
      (∫⁻ y : ℝ,
        (∫⁻ z : ℝ, (Iic (0 : ℝ)).indicator 1 ((y₀ - y) + z)
          ∂gaussianReal 0 vT)
        ∂gaussianReal x vτ) =
      ∫⁻ u : ℝ,
        (∫⁻ z : ℝ, (Iic (0 : ℝ)).indicator 1 (u + z)
          ∂gaussianReal 0 vT)
        ∂(gaussianReal x vτ).map (fun y => y₀ - y) := by
    symm
    refine lintegral_map ?_ (by fun_prop)
    have h_ind : Measurable (fun p : ℝ × ℝ =>
        (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (p.1 + p.2)) :=
      (measurable_one.indicator measurableSet_Iic).comp measurable_add
    exact h_ind.lintegral_prod_right'
  have hconv :
      (∫⁻ u : ℝ,
        (∫⁻ z : ℝ, (Iic (0 : ℝ)).indicator 1 (u + z)
          ∂gaussianReal 0 vT)
        ∂gaussianReal (y₀ - x) vτ) =
      ENNReal.ofReal (bamlerErf ((x - y₀) / Real.sqrt (τ + T))) := by
    rw [← Measure.lintegral_conv (measurable_one.indicator measurableSet_Iic),
      gaussianReal_conv_gaussianReal, add_zero, lintegral_indicator_one measurableSet_Iic]
    have hvsum : vτ + vT = Real.toNNReal (2 * (τ + T)) := by
      dsimp [vτ, vT]
      rw [← Real.toNNReal_add (by positivity) (by positivity), ← mul_add]
    rw [hvsum, gaussianReal_Iic_of_pos (add_pos hτ hT) (y₀ - x) 0, zero_sub, neg_sub]
  rw [hmap, gaussianReal_map_const_sub, hconv,
    ENNReal.toReal_ofReal (bamlerErf_pos _).le]

/-- Exact Gaussian convolution identity for `bamlerErf` (negative slope): for $\tau, T > 0$ and
$x, y_0 \in \mathbb{R}$,
$$\int_{y \in \mathbb{R}} \Phi\left(\frac{y_0 - y}{\sqrt{T}}\right)
  d\mathcal{N}(x, 2\tau)(y) = \Phi\left(\frac{y_0 - x}{\sqrt{\tau + T}}\right).$$ -/
theorem integral_bamlerErf_const_sub_div_sqrt_gaussianReal
    {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) (x y₀ : ℝ) :
    (∫ y : ℝ, bamlerErf ((y₀ - y) / Real.sqrt T)
      ∂gaussianReal x (Real.toNNReal (2 * τ))) =
    bamlerErf ((y₀ - x) / Real.sqrt (τ + T)) := by
  let vτ : ℝ≥0 := Real.toNNReal (2 * τ)
  let vT : ℝ≥0 := Real.toNNReal (2 * T)
  let f : ℝ → ℝ := fun y => bamlerErf ((y₀ - y) / Real.sqrt T)
  have hf_meas : Measurable f :=
    continuous_bamlerErf.measurable.comp (by fun_prop)
  have hf_nonneg : ∀ y : ℝ, 0 ≤ f y := fun y => (bamlerErf_pos _).le
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nonneg) hf_meas.aestronglyMeasurable]
  have hpoint : ∀ y : ℝ,
      ENNReal.ofReal (f y) =
        ∫⁻ z : ℝ, (Iic (0 : ℝ)).indicator 1 ((y - y₀) + z)
          ∂gaussianReal 0 vT := by
    intro y
    have h1 := gaussianReal_Iic_of_pos hT 0 (y₀ - y)
    simp only [sub_zero] at h1
    rw [← h1, ← lintegral_indicator_one measurableSet_Iic]
    refine lintegral_congr fun z => ?_
    have hiff : (y - y₀) + z ∈ Iic (0 : ℝ) ↔ z ∈ Iic (y₀ - y) := by
      simp only [mem_Iic]
      constructor <;> intro h <;> linarith
    by_cases hz : z ∈ Iic (y₀ - y)
    · rw [indicator_of_mem hz, indicator_of_mem (hiff.mpr hz)]; rfl
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt hiff.mp hz)]
  simp_rw [hpoint]
  have hmap :
      (∫⁻ y : ℝ,
        (∫⁻ z : ℝ, (Iic (0 : ℝ)).indicator 1 ((y - y₀) + z)
          ∂gaussianReal 0 vT)
        ∂gaussianReal x vτ) =
      ∫⁻ u : ℝ,
        (∫⁻ z : ℝ, (Iic (0 : ℝ)).indicator 1 (u + z)
          ∂gaussianReal 0 vT)
        ∂(gaussianReal x vτ).map (fun y => y - y₀) := by
    symm
    refine lintegral_map ?_ (by fun_prop)
    have h_ind : Measurable (fun p : ℝ × ℝ =>
        (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (p.1 + p.2)) :=
      (measurable_one.indicator measurableSet_Iic).comp measurable_add
    exact h_ind.lintegral_prod_right'
  have hconv :
      (∫⁻ u : ℝ,
        (∫⁻ z : ℝ, (Iic (0 : ℝ)).indicator 1 (u + z)
          ∂gaussianReal 0 vT)
        ∂gaussianReal (x - y₀) vτ) =
      ENNReal.ofReal (bamlerErf ((y₀ - x) / Real.sqrt (τ + T))) := by
    rw [← Measure.lintegral_conv (measurable_one.indicator measurableSet_Iic),
      gaussianReal_conv_gaussianReal, add_zero, lintegral_indicator_one measurableSet_Iic]
    have hvsum : vτ + vT = Real.toNNReal (2 * (τ + T)) := by
      dsimp [vτ, vT]
      rw [← Real.toNNReal_add (by positivity) (by positivity), ← mul_add]
    rw [hvsum, gaussianReal_Iic_of_pos (add_pos hτ hT) (x - y₀) 0, zero_sub, neg_sub]
  rw [hmap, gaussianReal_map_sub_const, hconv,
    ENNReal.toReal_ofReal (bamlerErf_pos _).le]

/-! ### Karlin–Rubin single-crossing inequality and Gaussian $\Phi$-Lipschitz theorem -/

/-- Pointwise monotone likelihood-ratio inequality for 1D Gaussian densities:
for $v > 0$, $x_2 \le x_1$, and $y_0 \in \mathbb{R}$, if $u(y) \ge g(y)$ for $y < y_0$ and
$u(y) \le g(y)$ for $y > y_0$, then for every $y \in \mathbb{R}$,
$$(u(y) - g(y)) \, p_{x_1}(y) \, p_{x_2}(y_0) \le (u(y) - g(y)) \, p_{x_1}(y_0) \, p_{x_2}(y).$$ -/
theorem gaussianPDFReal_single_crossing_mul_le
    {v : ℝ≥0} (hv : v ≠ 0) {x₁ x₂ y₀ : ℝ} (hx : x₂ ≤ x₁)
    {u g : ℝ → ℝ}
    (h_left : ∀ y < y₀, g y ≤ u y)
    (h_right : ∀ y > y₀, u y ≤ g y)
    (y : ℝ) :
    (u y - g y) * gaussianPDFReal x₁ v y * gaussianPDFReal x₂ v y₀ ≤
      (u y - g y) * gaussianPDFReal x₁ v y₀ * gaussianPDFReal x₂ v y := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h2v_pos : (0 : ℝ) < 2 * (v : ℝ) := by positivity
  let c : ℝ := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  have hc2 : 0 ≤ c * c := mul_self_nonneg c
  have hprod₁ :
      gaussianPDFReal x₁ v y * gaussianPDFReal x₂ v y₀ =
        (c * c) * Real.exp (-((y - x₁) ^ 2 + (y₀ - x₂) ^ 2) / (2 * (v : ℝ))) := by
    simp only [gaussianPDFReal, c]
    have hadd :
        -(y - x₁) ^ 2 / (2 * (v : ℝ)) + -(y₀ - x₂) ^ 2 / (2 * (v : ℝ)) =
          -((y - x₁) ^ 2 + (y₀ - x₂) ^ 2) / (2 * (v : ℝ)) := by ring
    rw [← hadd, Real.exp_add]
    ring
  have hprod₂ :
      gaussianPDFReal x₁ v y₀ * gaussianPDFReal x₂ v y =
        (c * c) * Real.exp (-((y₀ - x₁) ^ 2 + (y - x₂) ^ 2) / (2 * (v : ℝ))) := by
    simp only [gaussianPDFReal, c]
    have hadd :
        -(y₀ - x₁) ^ 2 / (2 * (v : ℝ)) + -(y - x₂) ^ 2 / (2 * (v : ℝ)) =
          -((y₀ - x₁) ^ 2 + (y - x₂) ^ 2) / (2 * (v : ℝ)) := by ring
    rw [← hadd, Real.exp_add]
    ring
  rcases lt_trichotomy y y₀ with hlt | rfl | hgt
  · have hexp_le :
        -((y - x₁) ^ 2 + (y₀ - x₂) ^ 2) / (2 * (v : ℝ)) ≤
          -((y₀ - x₁) ^ 2 + (y - x₂) ^ 2) / (2 * (v : ℝ)) := by
      rw [div_le_div_iff_of_pos_right h2v_pos]
      nlinarith
    have hp_le :
        gaussianPDFReal x₁ v y * gaussianPDFReal x₂ v y₀ ≤
          gaussianPDFReal x₁ v y₀ * gaussianPDFReal x₂ v y := by
      rw [hprod₁, hprod₂]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hc2
    have hug : 0 ≤ u y - g y := sub_nonneg.mpr (h_left y hlt)
    calc (u y - g y) * gaussianPDFReal x₁ v y * gaussianPDFReal x₂ v y₀
        = (u y - g y) * (gaussianPDFReal x₁ v y * gaussianPDFReal x₂ v y₀) := by ring
      _ ≤ (u y - g y) * (gaussianPDFReal x₁ v y₀ * gaussianPDFReal x₂ v y) :=
          mul_le_mul_of_nonneg_left hp_le hug
      _ = (u y - g y) * gaussianPDFReal x₁ v y₀ * gaussianPDFReal x₂ v y := by ring
  · rfl
  · have hexp_ge :
        -((y₀ - x₁) ^ 2 + (y - x₂) ^ 2) / (2 * (v : ℝ)) ≤
          -((y - x₁) ^ 2 + (y₀ - x₂) ^ 2) / (2 * (v : ℝ)) := by
      rw [div_le_div_iff_of_pos_right h2v_pos]
      nlinarith
    have hp_ge :
        gaussianPDFReal x₁ v y₀ * gaussianPDFReal x₂ v y ≤
          gaussianPDFReal x₁ v y * gaussianPDFReal x₂ v y₀ := by
      rw [hprod₁, hprod₂]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_ge) hc2
    have hug : u y - g y ≤ 0 := sub_nonpos.mpr (h_right y hgt)
    calc (u y - g y) * gaussianPDFReal x₁ v y * gaussianPDFReal x₂ v y₀
        = (u y - g y) * (gaussianPDFReal x₁ v y * gaussianPDFReal x₂ v y₀) := by ring
      _ ≤ (u y - g y) * (gaussianPDFReal x₁ v y₀ * gaussianPDFReal x₂ v y) :=
          mul_le_mul_of_nonpos_left hp_ge hug
      _ = (u y - g y) * gaussianPDFReal x₁ v y₀ * gaussianPDFReal x₂ v y := by ring

/-- Every bounded measurable function $u : \mathbb{R} \to \mathbb{R}$ is integrable with respect to
any Gaussian measure `gaussianReal x v`. -/
theorem integrable_gaussianReal_of_bounded
    (x : ℝ) (v : ℝ≥0) {u : ℝ → ℝ} (hu_meas : Measurable u)
    {C : ℝ} (hu_bound : ∀ y : ℝ, |u y| ≤ C) :
    Integrable u (gaussianReal x v) := by
  refine Integrable.of_bound hu_meas.aestronglyMeasurable C (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs]
  exact hu_bound y

/-- **Karlin–Rubin single-crossing inequality for 1D Gaussian measures**:
for $v > 0$, $x_2 \le x_1$, and bounded measurable functions $u, g : \mathbb{R} \to \mathbb{R}$,
if there exists $y_0 \in \mathbb{R}$ such that $g(y) \le u(y)$ for all $y < y_0$ and
$u(y) \le g(y)$ for all $y > y_0$, and
$\int u \, d\mathcal{N}(x_2, v) \le \int g \, d\mathcal{N}(x_2, v)$, then
$$\int u \, d\mathcal{N}(x_1, v) \le \int g \, d\mathcal{N}(x_1, v).$$ -/
theorem gaussianReal_integral_le_of_single_crossing
    {v : ℝ≥0} (hv : v ≠ 0) {x₁ x₂ y₀ : ℝ} (hx : x₂ ≤ x₁)
    {u g : ℝ → ℝ} (hu_meas : Measurable u) (hg_meas : Measurable g)
    {C : ℝ} (hu_bound : ∀ y : ℝ, |u y| ≤ C) (hg_bound : ∀ y : ℝ, |g y| ≤ C)
    (h_left : ∀ y < y₀, g y ≤ u y)
    (h_right : ∀ y > y₀, u y ≤ g y)
    (h_x₂ : (∫ y : ℝ, u y ∂gaussianReal x₂ v) ≤ ∫ y : ℝ, g y ∂gaussianReal x₂ v) :
    (∫ y : ℝ, u y ∂gaussianReal x₁ v) ≤ ∫ y : ℝ, g y ∂gaussianReal x₁ v := by
  have hu₁ : Integrable u (gaussianReal x₁ v) :=
    integrable_gaussianReal_of_bounded x₁ v hu_meas hu_bound
  have hg₁ : Integrable g (gaussianReal x₁ v) :=
    integrable_gaussianReal_of_bounded x₁ v hg_meas hg_bound
  have hu₂ : Integrable u (gaussianReal x₂ v) :=
    integrable_gaussianReal_of_bounded x₂ v hu_meas hu_bound
  have hg₂ : Integrable g (gaussianReal x₂ v) :=
    integrable_gaussianReal_of_bounded x₂ v hg_meas hg_bound
  have hsub₁ : Integrable (fun y => u y - g y) (gaussianReal x₁ v) := hu₁.sub hg₁
  have hsub₂ : Integrable (fun y => u y - g y) (gaussianReal x₂ v) := hu₂.sub hg₂
  have hdens₁ : Integrable (fun y => gaussianPDFReal x₁ v y * (u y - g y)) volume := by
    have h := (integrable_withDensity_iff_integrable_smul₀'
      (measurable_gaussianPDF x₁ v).aemeasurable
      (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp
      (by rwa [← gaussianReal_of_var_ne_zero x₁ hv])
    simpa only [toReal_gaussianPDF, smul_eq_mul] using h
  have hdens₂ : Integrable (fun y => gaussianPDFReal x₂ v y * (u y - g y)) volume := by
    have h := (integrable_withDensity_iff_integrable_smul₀'
      (measurable_gaussianPDF x₂ v).aemeasurable
      (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp
      (by rwa [← gaussianReal_of_var_ne_zero x₂ hv])
    simpa only [toReal_gaussianPDF, smul_eq_mul] using h
  have hint_le :
      gaussianPDFReal x₂ v y₀ * (∫ y : ℝ, (u y - g y) ∂gaussianReal x₁ v) ≤
        gaussianPDFReal x₁ v y₀ * (∫ y : ℝ, (u y - g y) ∂gaussianReal x₂ v) := by
    rw [integral_gaussianReal_eq_integral_smul hv,
      integral_gaussianReal_eq_integral_smul hv]
    simp only [smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono (hdens₁.const_mul _) (hdens₂.const_mul _) fun y => ?_
    have hpt := gaussianPDFReal_single_crossing_mul_le hv hx h_left h_right y
    linarith
  have hsub₂_nonpos : (∫ y : ℝ, (u y - g y) ∂gaussianReal x₂ v) ≤ 0 := by
    rw [integral_sub hu₂ hg₂]
    linarith
  have hp₁_pos : 0 < gaussianPDFReal x₁ v y₀ := gaussianPDFReal_pos x₁ v y₀ hv
  have hp₂_pos : 0 < gaussianPDFReal x₂ v y₀ := gaussianPDFReal_pos x₂ v y₀ hv
  have hrhs_nonpos :
      gaussianPDFReal x₁ v y₀ * (∫ y : ℝ, (u y - g y) ∂gaussianReal x₂ v) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hp₁_pos.le hsub₂_nonpos
  have hlhs_nonpos :
      gaussianPDFReal x₂ v y₀ * (∫ y : ℝ, (u y - g y) ∂gaussianReal x₁ v) ≤ 0 :=
    hint_le.trans hrhs_nonpos
  have hsub₁_nonpos : (∫ y : ℝ, (u y - g y) ∂gaussianReal x₁ v) ≤ 0 :=
    nonpos_of_mul_nonpos_right hlhs_nonpos hp₂_pos
  rw [integral_sub hu₁ hg₁] at hsub₁_nonpos
  linarith

/-- **Antitone single-crossing comparison for 1D Gaussian expectations of `bamlerErf`**:
for $\tau > 0$, $v = \mathrm{Real.toNNReal}\,(2 * \tau)$, $x_2 \le x_1$, and continuous functions
$\alpha, \beta : \mathbb{R} \to \mathbb{R}$ such that $y \mapsto \alpha(y) - \beta(y)$ is antitone
and $\int \Phi(\alpha(y)) \, d\mathcal{N}(x_2, v) = \int \Phi(\beta(y)) \, d\mathcal{N}(x_2, v)$,
we have
$$\int \Phi(\alpha(y)) \, d\mathcal{N}(x_1, v) \le \int \Phi(\beta(y)) \, d\mathcal{N}(x_1, v).$$ -/
theorem gaussianReal_integral_bamlerErf_le_of_antitone_sub
    {τ : ℝ} (hτ : 0 < τ) {x₁ x₂ : ℝ} (hx : x₂ ≤ x₁)
    {α β : ℝ → ℝ} (hα_cont : Continuous α) (hβ_cont : Continuous β)
    (h_anti : Antitone (fun y : ℝ => α y - β y))
    (h_x₂ : (∫ y : ℝ, bamlerErf (α y) ∂gaussianReal x₂ (Real.toNNReal (2 * τ))) =
      ∫ y : ℝ, bamlerErf (β y) ∂gaussianReal x₂ (Real.toNNReal (2 * τ))) :
    (∫ y : ℝ, bamlerErf (α y) ∂gaussianReal x₁ (Real.toNNReal (2 * τ))) ≤
      ∫ y : ℝ, bamlerErf (β y) ∂gaussianReal x₁ (Real.toNNReal (2 * τ)) := by
  let v : ℝ≥0 := Real.toNNReal (2 * τ)
  have hv : v ≠ 0 := by
    intro h0
    have hcoe : (v : ℝ) = 0 := by rw [h0, NNReal.coe_zero]
    simp only [v, Real.coe_toNNReal', max_eq_left (by positivity : (0 : ℝ) ≤ 2 * τ)] at hcoe
    linarith
  let u : ℝ → ℝ := fun y => bamlerErf (α y)
  let g : ℝ → ℝ := fun y => bamlerErf (β y)
  have hu_meas : Measurable u := (continuous_bamlerErf.comp hα_cont).measurable
  have hg_meas : Measurable g := (continuous_bamlerErf.comp hβ_cont).measurable
  have hu_bound : ∀ y : ℝ, |u y| ≤ 1 := fun y => by
    rw [abs_of_pos (bamlerErf_pos (α y))]; exact (bamlerErf_lt_one (α y)).le
  have hg_bound : ∀ y : ℝ, |g y| ≤ 1 := fun y => by
    rw [abs_of_pos (bamlerErf_pos (β y))]; exact (bamlerErf_lt_one (β y)).le
  have hu₁ : Integrable u (gaussianReal x₁ v) :=
    integrable_gaussianReal_of_bounded x₁ v hu_meas hu_bound
  have hg₁ : Integrable g (gaussianReal x₁ v) :=
    integrable_gaussianReal_of_bounded x₁ v hg_meas hg_bound
  have hu₂ : Integrable u (gaussianReal x₂ v) :=
    integrable_gaussianReal_of_bounded x₂ v hu_meas hu_bound
  have hg₂ : Integrable g (gaussianReal x₂ v) :=
    integrable_gaussianReal_of_bounded x₂ v hg_meas hg_bound
  by_cases hall_nonpos : ∀ y : ℝ, α y - β y ≤ 0
  · refine integral_mono hu₁ hg₁ fun y => ?_
    exact strictMono_bamlerErf.monotone (sub_nonpos.mp (hall_nonpos y))
  · by_cases hall_nonneg : ∀ y : ℝ, 0 ≤ α y - β y
    · have hug_nonneg : ∀ y : ℝ, 0 ≤ u y - g y := fun y =>
        sub_nonneg.mpr (strictMono_bamlerErf.monotone (sub_nonneg.mp (hall_nonneg y)))
      have hint_zero : (∫ y : ℝ, (u y - g y) ∂gaussianReal x₂ v) = 0 := by
        rw [integral_sub hu₂ hg₂, h_x₂, sub_self]
      have hae₂ : (fun y => u y - g y) =ᵐ[gaussianReal x₂ v] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hug_nonneg) (hu₂.sub hg₂)).mp hint_zero
      have hac : gaussianReal x₁ v ≪ gaussianReal x₂ v :=
        (gaussianReal_absolutelyContinuous x₁ hv).trans
          (gaussianReal_absolutelyContinuous' x₂ hv)
      have hae₁ : (fun y => u y - g y) =ᵐ[gaussianReal x₁ v] 0 := hac.ae_eq hae₂
      have hint₁ : (∫ y : ℝ, (u y - g y) ∂gaussianReal x₁ v) = 0 := by
        rw [integral_congr_ae hae₁]
        simp
      rw [integral_sub hu₁ hg₁] at hint₁
      linarith
    · push Not at hall_nonpos hall_nonneg
      obtain ⟨a, ha⟩ := hall_nonpos
      obtain ⟨b, hb⟩ := hall_nonneg
      have hab : a ≤ b := by
        by_contra hba
        have hle : α a - β a ≤ α b - β b := h_anti (le_of_not_ge hba)
        linarith
      have h0_mem : (0 : ℝ) ∈ Icc (α b - β b) (α a - β a) := ⟨hb.le, ha.le⟩
      obtain ⟨y₀, _, hy₀⟩ :=
        intermediate_value_Icc' hab (hα_cont.sub hβ_cont).continuousOn h0_mem
      have hy₀' : α y₀ - β y₀ = 0 := hy₀
      refine gaussianReal_integral_le_of_single_crossing (y₀ := y₀) hv hx
        hu_meas hg_meas hu_bound hg_bound
        (fun y hy => ?_) (fun y hy => ?_) h_x₂.le
      · have hle : α y₀ - β y₀ ≤ α y - β y := h_anti hy.le
        exact strictMono_bamlerErf.monotone (by linarith)
      · have hle : α y - β y ≤ α y₀ - β y₀ := h_anti hy.le
        exact strictMono_bamlerErf.monotone (by linarith)

/-- If $u_s : \mathbb{R} \to [0, 1]$ is measurable and $\int u_s \, d\mathcal{N}(x_0, v) = 0$ for
some $x_0 \in \mathbb{R}$ and $v > 0$, then $\int u_s \, d\mathcal{N}(x, v) = 0$ for all
$x \in \mathbb{R}$. -/
theorem gaussianReal_integral_eq_zero_of_eq_zero
    {v : ℝ≥0} (hv : v ≠ 0) {u_s : ℝ → ℝ} (hu_meas : Measurable u_s)
    (hu_range : ∀ y : ℝ, u_s y ∈ Icc (0 : ℝ) 1)
    {x₀ : ℝ} (hx₀ : (∫ y : ℝ, u_s y ∂gaussianReal x₀ v) = 0) (x : ℝ) :
    (∫ y : ℝ, u_s y ∂gaussianReal x v) = 0 := by
  have hu_int₀ : Integrable u_s (gaussianReal x₀ v) :=
    integrable_gaussianReal_of_bounded x₀ v hu_meas fun y => by
      rw [abs_of_nonneg (hu_range y).1]; exact (hu_range y).2
  have hae₀ : u_s =ᵐ[gaussianReal x₀ v] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun y => (hu_range y).1) hu_int₀).mp hx₀
  have hac : gaussianReal x v ≪ gaussianReal x₀ v :=
    (gaussianReal_absolutelyContinuous x hv).trans (gaussianReal_absolutelyContinuous' x₀ hv)
  have hae : u_s =ᵐ[gaussianReal x v] 0 := hac.ae_eq hae₀
  rw [integral_congr_ae hae]
  simp

/-- If $u_s : \mathbb{R} \to [0, 1]$ is measurable and $\int u_s \, d\mathcal{N}(x_0, v) = 1$ for
some $x_0 \in \mathbb{R}$ and $v > 0$, then $\int u_s \, d\mathcal{N}(x, v) = 1$ for all
$x \in \mathbb{R}$. -/
theorem gaussianReal_integral_eq_one_of_eq_one
    {v : ℝ≥0} (hv : v ≠ 0) {u_s : ℝ → ℝ} (hu_meas : Measurable u_s)
    (hu_range : ∀ y : ℝ, u_s y ∈ Icc (0 : ℝ) 1)
    {x₀ : ℝ} (hx₀ : (∫ y : ℝ, u_s y ∂gaussianReal x₀ v) = 1) (x : ℝ) :
    (∫ y : ℝ, u_s y ∂gaussianReal x v) = 1 := by
  let w_s : ℝ → ℝ := fun y => 1 - u_s y
  have hw_meas : Measurable w_s := measurable_const.sub hu_meas
  have hw_range : ∀ y : ℝ, w_s y ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨sub_nonneg.mpr (hu_range y).2, sub_le_self 1 (hu_range y).1⟩
  have hu_int : ∀ z : ℝ, Integrable u_s (gaussianReal z v) := fun z =>
    integrable_gaussianReal_of_bounded z v hu_meas fun y => by
      rw [abs_of_nonneg (hu_range y).1]; exact (hu_range y).2
  have hwx₀ : (∫ y : ℝ, w_s y ∂gaussianReal x₀ v) = 0 := by
    dsimp [w_s]
    rw [integral_sub (integrable_const 1) (hu_int x₀), integral_const,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, hx₀, sub_self]
  have hwx := gaussianReal_integral_eq_zero_of_eq_zero hv hw_meas hw_range hwx₀ x
  dsimp [w_s] at hwx
  rw [integral_sub (integrable_const 1) (hu_int x), integral_const,
    Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul] at hwx
  linarith

/-- **Bamler's $\Phi$-Lipschitz gradient property (Definition 3.1(6)) for the 1D Euclidean
Gaussian heat kernel**:
for any $\tau > 0$, $T \ge 0$, and measurable $u_s : \mathbb{R} \to [0, 1]$ such that if $T > 0$
then $u_s = \Phi \circ f_s$ for some $T^{-1/2}$-Lipschitz $f_s : \mathbb{R} \to \mathbb{R}$, the
function $u_t(x) := \int u_s(y) \, d\mathcal{N}(x, 2\tau)(y)$ is either constant on $\mathbb{R}$
or of the form $u_t = \Phi \circ f_t$ for some $(\tau + T)^{-1/2}$-Lipschitz
$f_t : \mathbb{R} \to \mathbb{R}$. -/
theorem gaussianReal_phi_lipschitz
    {τ T : ℝ} (hτ : 0 < τ) (hT : 0 ≤ T)
    (u_s : ℝ → ℝ) (hu_meas : Measurable u_s)
    (hu_range : ∀ y : ℝ, u_s y ∈ Icc (0 : ℝ) 1)
    (hT_pos : 0 < T → ∃ f_s : ℝ → ℝ,
      LipschitzWith (Real.toNNReal (T ^ (-(1 : ℝ) / 2))) f_s ∧
      u_s = bamlerErf ∘ f_s) :
    let v : ℝ≥0 := Real.toNNReal (2 * τ)
    (∃ c : ℝ, ∀ x : ℝ, (∫ y : ℝ, u_s y ∂gaussianReal x v) = c) ∨
    (∃ f_t : ℝ → ℝ,
      LipschitzWith (Real.toNNReal ((τ + T) ^ (-(1 : ℝ) / 2))) f_t ∧
      ∀ x : ℝ, (∫ y : ℝ, u_s y ∂gaussianReal x v) = bamlerErf (f_t x)) := by
  let v : ℝ≥0 := Real.toNNReal (2 * τ)
  have hv : v ≠ 0 := by
    intro h0
    have hcoe : (v : ℝ) = 0 := by rw [h0, NNReal.coe_zero]
    simp only [v, Real.coe_toNNReal', max_eq_left (by positivity : (0 : ℝ) ≤ 2 * τ)] at hcoe
    linarith
  let u_t : ℝ → ℝ := fun x => ∫ y : ℝ, u_s y ∂gaussianReal x v
  have hu_bound : ∀ y : ℝ, |u_s y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (hu_range y).1]; exact (hu_range y).2
  have hu_int : ∀ x : ℝ, Integrable u_s (gaussianReal x v) := fun x =>
    integrable_gaussianReal_of_bounded x v hu_meas hu_bound
  have hut_range : ∀ x : ℝ, u_t x ∈ Icc (0 : ℝ) 1 := by
    intro x
    refine ⟨integral_nonneg fun y => (hu_range y).1, ?_⟩
    calc u_t x ≤ ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal x v :=
          integral_mono (hu_int x) (integrable_const 1) fun y => (hu_range y).2
      _ = 1 := by simp [Measure.real_def]
  by_cases h0 : ∃ x₀ : ℝ, u_t x₀ = 0
  · obtain ⟨x₀, hx₀⟩ := h0
    left
    exact ⟨0, gaussianReal_integral_eq_zero_of_eq_zero hv hu_meas hu_range hx₀⟩
  · by_cases h1 : ∃ x₀ : ℝ, u_t x₀ = 1
    · obtain ⟨x₀, hx₀⟩ := h1
      left
      exact ⟨1, gaussianReal_integral_eq_one_of_eq_one hv hu_meas hu_range hx₀⟩
    · right
      push Not at h0 h1
      have hut_Ioo : ∀ x : ℝ, u_t x ∈ Ioo (0 : ℝ) 1 := fun x =>
        ⟨lt_of_le_of_ne (hut_range x).1 (h0 x).symm,
          lt_of_le_of_ne (hut_range x).2 (h1 x)⟩
      let f_t : ℝ → ℝ := fun x => bamlerErfInv (u_t x)
      have hft_eq : ∀ x : ℝ, u_t x = bamlerErf (f_t x) := fun x =>
        (bamlerErf_bamlerErfInv (hut_Ioo x)).symm
      refine ⟨f_t, ?_, hft_eq⟩
      have hτT_pos : 0 < τ + T := add_pos_of_pos_of_nonneg hτ hT
      have hpow_eq : (τ + T) ^ (-(1 : ℝ) / 2) = (Real.sqrt (τ + T))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hτT_pos.le]
        congr 1
        ring
      have hstep : ∀ x₁ x₂ : ℝ, x₂ ≤ x₁ →
          |f_t x₁ - f_t x₂| ≤ (τ + T) ^ (-(1 : ℝ) / 2) * (x₁ - x₂) := by
        intro x₁ x₂ hx
        rw [hpow_eq, inv_mul_eq_div]
        rcases eq_or_lt_of_le hT with rfl | hT_lt
        · simp only [add_zero]
          have h_upper : f_t x₁ - f_t x₂ ≤ (x₁ - x₂) / Real.sqrt τ := by
            let y₀ : ℝ := x₂ - Real.sqrt τ * f_t x₂
            let g : ℝ → ℝ := (Ici y₀).indicator (fun _ => (1 : ℝ))
            have hg_meas : Measurable g := measurable_const.indicator measurableSet_Ici
            have hg_bound : ∀ y : ℝ, |g y| ≤ 1 := fun y => by
              by_cases hy : y ∈ Ici y₀ <;> simp [g, hy]
            have h_left : ∀ y < y₀, g y ≤ u_s y := fun y hy => by
              have hnot : y ∉ Ici y₀ := not_le.mpr hy
              dsimp only [g]
              rw [Set.indicator_of_notMem hnot]
              exact (hu_range y).1
            have h_right : ∀ y > y₀, u_s y ≤ g y := fun y hy => by
              have hmem : y ∈ Ici y₀ := hy.le
              dsimp only [g]
              rw [Set.indicator_of_mem hmem]
              exact (hu_range y).2
            have h_x₂ : u_t x₂ ≤ ∫ y : ℝ, g y ∂gaussianReal x₂ v := by
              rw [integral_indicator_Ici_gaussianReal hτ x₂ y₀, hft_eq x₂]
              have harg : (x₂ - y₀) / Real.sqrt τ = f_t x₂ := by
                dsimp [y₀]
                have hne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
                field_simp [hne]
                ring
              rw [harg]
            have h_x₁ := gaussianReal_integral_le_of_single_crossing hv hx
              hu_meas hg_meas hu_bound hg_bound h_left h_right h_x₂
            rw [integral_indicator_Ici_gaussianReal hτ x₁ y₀] at h_x₁
            change u_t x₁ ≤ bamlerErf ((x₁ - y₀) / Real.sqrt τ) at h_x₁
            rw [hft_eq x₁, strictMono_bamlerErf.le_iff_le] at h_x₁
            have harg : (x₁ - y₀) / Real.sqrt τ = f_t x₂ + (x₁ - x₂) / Real.sqrt τ := by
              dsimp [y₀]
              have hne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
              field_simp [hne]
              ring
            linarith
          have h_lower : -((x₁ - x₂) / Real.sqrt τ) ≤ f_t x₁ - f_t x₂ := by
            let y₀ : ℝ := x₂ + Real.sqrt τ * f_t x₂
            let g : ℝ → ℝ := (Iic y₀).indicator (fun _ => (1 : ℝ))
            have hg_meas : Measurable g := measurable_const.indicator measurableSet_Iic
            have hg_bound : ∀ y : ℝ, |g y| ≤ 1 := fun y => by
              by_cases hy : y ∈ Iic y₀ <;> simp [g, hy]
            have h_left : ∀ y < y₀, u_s y ≤ g y := fun y hy => by
              have hmem : y ∈ Iic y₀ := hy.le
              dsimp only [g]
              rw [Set.indicator_of_mem hmem]
              exact (hu_range y).2
            have h_right : ∀ y > y₀, g y ≤ u_s y := fun y hy => by
              have hnot : y ∉ Iic y₀ := not_le.mpr hy
              dsimp only [g]
              rw [Set.indicator_of_notMem hnot]
              exact (hu_range y).1
            have h_x₂ : (∫ y : ℝ, g y ∂gaussianReal x₂ v) ≤ u_t x₂ := by
              rw [integral_indicator_Iic_gaussianReal hτ x₂ y₀, hft_eq x₂]
              have harg : (y₀ - x₂) / Real.sqrt τ = f_t x₂ := by
                dsimp [y₀]
                have hne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
                field_simp [hne]
                ring
              rw [harg]
            have h_x₁ := gaussianReal_integral_le_of_single_crossing hv hx
              hg_meas hu_meas hg_bound hu_bound h_left h_right h_x₂
            rw [integral_indicator_Iic_gaussianReal hτ x₁ y₀] at h_x₁
            change bamlerErf ((y₀ - x₁) / Real.sqrt τ) ≤ u_t x₁ at h_x₁
            rw [hft_eq x₁, strictMono_bamlerErf.le_iff_le] at h_x₁
            have harg : (y₀ - x₁) / Real.sqrt τ = f_t x₂ - (x₁ - x₂) / Real.sqrt τ := by
              dsimp [y₀]
              have hne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
              field_simp [hne]
              ring
            linarith
          exact abs_le.mpr ⟨h_lower, h_upper⟩
        · obtain ⟨f_s, hfs_lip, rfl⟩ := hT_pos hT_lt
          have hT_pow_eq :
              ((Real.toNNReal (T ^ (-(1 : ℝ) / 2)) : ℝ≥0) : ℝ) = (Real.sqrt T)⁻¹ := by
            simp only [Real.coe_toNNReal',
              max_eq_left (by positivity : (0 : ℝ) ≤ T ^ (-(1 : ℝ) / 2)),
              Real.sqrt_eq_rpow, ← Real.rpow_neg hT_lt.le]
            congr 1
            ring
          have hfs_le : ∀ {y₁ y₂ : ℝ}, y₁ ≤ y₂ →
              |f_s y₂ - f_s y₁| ≤ (y₂ - y₁) / Real.sqrt T := by
            intro y₁ y₂ hy
            have hlip := hfs_lip.dist_le_mul y₂ y₁
            simpa only [Real.dist_eq, hT_pow_eq, abs_of_nonneg (sub_nonneg.mpr hy),
              inv_mul_eq_div] using hlip
          have hne_τT : Real.sqrt (τ + T) ≠ 0 := (Real.sqrt_pos.mpr hτT_pos).ne'
          have h_upper : f_t x₁ - f_t x₂ ≤ (x₁ - x₂) / Real.sqrt (τ + T) := by
            let y₀ : ℝ := x₂ - Real.sqrt (τ + T) * f_t x₂
            let β : ℝ → ℝ := fun y => (y - y₀) / Real.sqrt T
            have h_anti : Antitone (fun y : ℝ => f_s y - β y) := by
              intro y₁ y₂ hy
              have h1 : f_s y₂ - f_s y₁ ≤ (y₂ - y₁) / Real.sqrt T :=
                (le_abs_self _).trans (hfs_le hy)
              have h2 : β y₂ - β y₁ = (y₂ - y₁) / Real.sqrt T := by
                dsimp [β]; ring
              linarith
            have h_x₂ : u_t x₂ =
                ∫ y : ℝ, bamlerErf (β y) ∂gaussianReal x₂ v := by
              rw [integral_bamlerErf_sub_div_sqrt_gaussianReal hτ hT_lt x₂ y₀, hft_eq x₂]
              have harg : (x₂ - y₀) / Real.sqrt (τ + T) = f_t x₂ := by
                dsimp [y₀]
                field_simp [hne_τT]
                ring
              rw [harg]
            have h_x₁ := gaussianReal_integral_bamlerErf_le_of_antitone_sub hτ hx
              hfs_lip.continuous (by fun_prop) h_anti h_x₂
            rw [integral_bamlerErf_sub_div_sqrt_gaussianReal hτ hT_lt x₁ y₀] at h_x₁
            change u_t x₁ ≤ bamlerErf ((x₁ - y₀) / Real.sqrt (τ + T)) at h_x₁
            rw [hft_eq x₁, strictMono_bamlerErf.le_iff_le] at h_x₁
            have harg : (x₁ - y₀) / Real.sqrt (τ + T) =
                f_t x₂ + (x₁ - x₂) / Real.sqrt (τ + T) := by
              dsimp [y₀]
              field_simp [hne_τT]
              ring
            linarith
          have h_lower : -((x₁ - x₂) / Real.sqrt (τ + T)) ≤ f_t x₁ - f_t x₂ := by
            let y₀ : ℝ := x₂ + Real.sqrt (τ + T) * f_t x₂
            let α : ℝ → ℝ := fun y => (y₀ - y) / Real.sqrt T
            have h_anti : Antitone (fun y : ℝ => α y - f_s y) := by
              intro y₁ y₂ hy
              have h1 : -((y₂ - y₁) / Real.sqrt T) ≤ f_s y₂ - f_s y₁ :=
                (neg_le_of_abs_le (hfs_le hy))
              have h2 : α y₂ - α y₁ = -((y₂ - y₁) / Real.sqrt T) := by
                dsimp [α]; ring
              linarith
            have h_x₂ : (∫ y : ℝ, bamlerErf (α y) ∂gaussianReal x₂ v) = u_t x₂ := by
              rw [integral_bamlerErf_const_sub_div_sqrt_gaussianReal hτ hT_lt x₂ y₀, hft_eq x₂]
              have harg : (y₀ - x₂) / Real.sqrt (τ + T) = f_t x₂ := by
                dsimp [y₀]
                field_simp [hne_τT]
                ring
              rw [harg]
            have h_x₁ := gaussianReal_integral_bamlerErf_le_of_antitone_sub hτ hx
              (by fun_prop) hfs_lip.continuous h_anti h_x₂
            rw [integral_bamlerErf_const_sub_div_sqrt_gaussianReal hτ hT_lt x₁ y₀] at h_x₁
            change bamlerErf ((y₀ - x₁) / Real.sqrt (τ + T)) ≤ u_t x₁ at h_x₁
            rw [hft_eq x₁, strictMono_bamlerErf.le_iff_le] at h_x₁
            have harg : (y₀ - x₁) / Real.sqrt (τ + T) =
                f_t x₂ - (x₁ - x₂) / Real.sqrt (τ + T) := by
              dsimp [y₀]
              field_simp [hne_τT]
              ring
            linarith
          exact abs_le.mpr ⟨h_lower, h_upper⟩
      refine LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_
      simp only [Real.coe_toNNReal',
        max_eq_left (by positivity : (0 : ℝ) ≤ (τ + T) ^ (-(1 : ℝ) / 2)),
        Real.dist_eq]
      rcases le_total x₂ x₁ with hx | hx
      · simpa only [abs_of_nonneg (sub_nonneg.mpr hx)] using hstep x₁ x₂ hx
      · rw [abs_sub_comm (f_t x₁) (f_t x₂), abs_sub_comm x₁ x₂]
        simpa only [abs_of_nonneg (sub_nonneg.mpr hx)] using hstep x₂ x₁ hx

/-! ### The genuine $1$-dimensional static Euclidean Gaussian `MetricFlow` -/

/-- Spacetime point set $\mathcal{X} = \{(a, t) \in \mathbb{R} \times \mathbb{R} \mid t \in I\}$ of
the $1$-dimensional static Euclidean Gaussian metric flow over $I \subseteq \mathbb{R}$. -/
@[ext]
structure EuclideanOnePoint (I : Set ℝ) where
  /-- Spatial coordinate $a \in \mathbb{R}$. -/
  coord : ℝ
  /-- Time coordinate $t \in \mathbb{R}$. -/
  time : ℝ
  /-- Membership $t \in I$. -/
  time_mem : time ∈ I

/-- Time-function $\mathfrak{t}(a, t) = t$ on `EuclideanOnePoint I`. -/
abbrev euclideanOneTf (I : Set ℝ) (x : EuclideanOnePoint I) : ℝ :=
  x.time

/-- Time-$t$ slice $\mathcal{X}_t =
\{x : \mathrm{EuclideanOnePoint}\,I // \mathfrak{t}(x) = t\}$. -/
abbrev EuclideanOneSlice (I : Set ℝ) (t : ℝ) : Type :=
  MetricFlowSlice (EuclideanOnePoint I) (euclideanOneTf I) t

/-- Spatial coordinate projection $\pi_t : \mathcal{X}_t \to \mathbb{R}$, $\pi_t(a, t) = a$. -/
def euclideanOneSliceCoord (I : Set ℝ) (t : ℝ) (x : EuclideanOneSlice I t) : ℝ :=
  x.1.coord

/-- Injectivity of the spatial coordinate projection $\pi_t : \mathcal{X}_t \to \mathbb{R}$. -/
theorem euclideanOneSliceCoord_injective (I : Set ℝ) (t : ℝ) :
    Function.Injective (euclideanOneSliceCoord I t) := by
  intro x y hxy
  exact Subtype.ext (EuclideanOnePoint.ext hxy (x.2.trans y.2.symm))

/-- Constructor $(a \in \mathbb{R}) \mapsto ((a, t) \in \mathcal{X}_t)$ when $t \in I$. -/
def euclideanOneSliceOfCoord (I : Set ℝ) (t : ℝ) (ht : t ∈ I) (a : ℝ) :
    EuclideanOneSlice I t :=
  ⟨⟨a, t, ht⟩, rfl⟩

@[simp]
theorem euclideanOneSliceCoord_ofCoord (I : Set ℝ) (t : ℝ) (ht : t ∈ I) (a : ℝ) :
    euclideanOneSliceCoord I t (euclideanOneSliceOfCoord I t ht a) = a :=
  rfl

@[simp]
theorem euclideanOneSliceOfCoord_coord (I : Set ℝ) (t : ℝ) (ht : t ∈ I)
    (x : EuclideanOneSlice I t) :
    euclideanOneSliceOfCoord I t ht (euclideanOneSliceCoord I t x) = x := by
  apply euclideanOneSliceCoord_injective I t
  rfl

/-- Equivalence $\mathcal{X}_t \simeq \mathbb{R}$ when $t \in I$. -/
def euclideanOneSliceEquiv (I : Set ℝ) (t : ℝ) (ht : t ∈ I) :
    EuclideanOneSlice I t ≃ ℝ where
  toFun := euclideanOneSliceCoord I t
  invFun := euclideanOneSliceOfCoord I t ht
  left_inv := euclideanOneSliceOfCoord_coord I t ht
  right_inv := euclideanOneSliceCoord_ofCoord I t ht

/-- Metric space structure on `EuclideanOneSlice I t` induced by $\pi_t : \mathcal{X}_t \to
\mathbb{R}$. -/
instance instMetricSpaceEuclideanOneSlice (I : Set ℝ) (t : ℝ) :
    MetricSpace (EuclideanOneSlice I t) :=
  MetricSpace.induced (euclideanOneSliceCoord I t)
    (euclideanOneSliceCoord_injective I t) inferInstance

@[simp]
theorem euclideanOneSlice_dist_eq (I : Set ℝ) (t : ℝ) (x y : EuclideanOneSlice I t) :
    dist x y = |x.1.coord - y.1.coord| :=
  rfl

@[simp]
theorem euclideanOneSlice_edist_eq (I : Set ℝ) (t : ℝ) (x y : EuclideanOneSlice I t) :
    edist x y = edist x.1.coord y.1.coord :=
  rfl

/-- `euclideanOneSliceCoord I t` is an isometry into $\mathbb{R}$. -/
theorem isometry_euclideanOneSliceCoord (I : Set ℝ) (t : ℝ) :
    Isometry (euclideanOneSliceCoord I t) :=
  fun _ _ => rfl

/-- Isometric equivalence $\mathcal{X}_t \simeq_i \mathbb{R}$ when $t \in I$. -/
def euclideanOneSliceIsometryEquiv (I : Set ℝ) (t : ℝ) (ht : t ∈ I) :
    EuclideanOneSlice I t ≃ᵢ ℝ where
  toEquiv := euclideanOneSliceEquiv I t ht
  isometry_toFun := isometry_euclideanOneSliceCoord I t

instance instMeasurableSpaceEuclideanOneSlice (I : Set ℝ) (t : ℝ) :
    MeasurableSpace (EuclideanOneSlice I t) :=
  borel (EuclideanOneSlice I t)

instance instBorelSpaceEuclideanOneSlice (I : Set ℝ) (t : ℝ) :
    BorelSpace (EuclideanOneSlice I t) :=
  ⟨rfl⟩

/-- Measurable equivalence $\mathcal{X}_t \simeq_m \mathbb{R}$ when $t \in I$. -/
def euclideanOneSliceMeasurableEquiv (I : Set ℝ) (t : ℝ) (ht : t ∈ I) :
    EuclideanOneSlice I t ≃ᵐ ℝ :=
  (euclideanOneSliceIsometryEquiv I t ht).toHomeomorph.toMeasurableEquiv

instance instCompleteSpaceEuclideanOneSlice (I : Set ℝ) (t : ℝ) :
    CompleteSpace (EuclideanOneSlice I t) := by
  by_cases ht : t ∈ I
  · exact (euclideanOneSliceIsometryEquiv I t ht).completeSpace_iff.mpr inferInstance
  · refine ⟨fun {f} hf => ?_⟩
    have : Filter.NeBot f := hf.1
    obtain ⟨x⟩ := Filter.nonempty_of_neBot f
    exact False.elim (ht (x.2 ▸ x.1.time_mem))

instance instSeparableSpaceEuclideanOneSlice (I : Set ℝ) (t : ℝ) :
    TopologicalSpace.SeparableSpace (EuclideanOneSlice I t) := by
  have : SecondCountableTopology (EuclideanOneSlice I t) :=
    (isometry_euclideanOneSliceCoord I t).isUniformInducing.isInducing.secondCountableTopology
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

/-- The 1D Gaussian conjugate heat kernel measure
$\nu_{(a, t); s} = (\pi_s^{-1})_* \mathcal{N}(a, 2(t - s)) \in \mathcal{P}(\mathcal{X}_s)$
for $(a, t) \in \mathcal{X}$ and $s \in I$ with $s \le t$. -/
def euclideanOneNu (I : Set ℝ) (x : EuclideanOnePoint I) (s : ℝ) (hs : s ∈ I)
    (_hst : s ≤ euclideanOneTf I x) :
    ProbabilityMeasure (EuclideanOneSlice I s) :=
  let e := (euclideanOneSliceMeasurableEquiv I s hs).symm
  mapProba
    ⟨gaussianReal x.coord (Real.toNNReal (2 * (x.time - s))), inferInstance⟩
    e e.measurable

/-- Property (5) (`nu_self`) for `euclideanOneNu`:
$\nu_{x; \mathfrak{t}(x)} = \delta_x$ for all $x \in \mathcal{X}$. -/
theorem euclideanOne_nu_self (I : Set ℝ) (x : EuclideanOnePoint I) :
    euclideanOneNu I x (euclideanOneTf I x) x.time_mem le_rfl = diracProba ⟨x, rfl⟩ := by
  let e := (euclideanOneSliceMeasurableEquiv I (euclideanOneTf I x) x.time_mem).symm
  ext S hS
  change ((gaussianReal x.coord (Real.toNNReal (2 * (x.time - x.time)))).map e) S =
    (Measure.dirac (⟨x, rfl⟩ : EuclideanOneSlice I (euclideanOneTf I x))) S
  simp only [sub_self, mul_zero, Real.toNNReal_zero, gaussianReal_zero_var]
  rw [Measure.map_dirac' e.measurable]
  rfl

/-- Property (6) (`phi_lipschitz`) for `euclideanOneNu`, deduced from `gaussianReal_phi_lipschitz`
via the slice isometries $\mathcal{X}_s \simeq_i \mathbb{R}$ and
$\mathcal{X}_t \simeq_i \mathbb{R}$. -/
theorem euclideanOne_phi_lipschitz (I : Set ℝ)
    (s t : ℝ) (hs : s ∈ I) (ht : t ∈ I) (hst : s < t) (T : ℝ) (hT : 0 ≤ T)
    (u_s : EuclideanOneSlice I s → ℝ)
    (hu_meas : Measurable u_s)
    (hu_range : ∀ y : EuclideanOneSlice I s, u_s y ∈ Icc (0 : ℝ) 1)
    (hT_pos : 0 < T → ∃ f_s : EuclideanOneSlice I s → ℝ,
      LipschitzWith (Real.toNNReal (T ^ (-(1 : ℝ) / 2))) f_s ∧
      u_s = bamlerErf ∘ f_s) :
    (∃ c : ℝ, ∀ x : EuclideanOneSlice I t,
      (∫ y : EuclideanOneSlice I s, u_s y
        ∂(euclideanOneNu I x.1 s hs (hst.le.trans_eq x.2.symm) :
          Measure (EuclideanOneSlice I s))) = c) ∨
    (∃ f_t : EuclideanOneSlice I t → ℝ,
      LipschitzWith (Real.toNNReal ((t - s + T) ^ (-(1 : ℝ) / 2))) f_t ∧
      ∀ x : EuclideanOneSlice I t,
        (∫ y : EuclideanOneSlice I s, u_s y
          ∂(euclideanOneNu I x.1 s hs (hst.le.trans_eq x.2.symm) :
            Measure (EuclideanOneSlice I s))) = bamlerErf (f_t x)) := by
  let es := euclideanOneSliceMeasurableEquiv I s hs
  let es_iso := euclideanOneSliceIsometryEquiv I s hs
  let et_iso := euclideanOneSliceIsometryEquiv I t ht
  let u_s' : ℝ → ℝ := u_s ∘ es.symm
  have hu_meas' : Measurable u_s' := hu_meas.comp es.symm.measurable
  have hu_range' : ∀ a : ℝ, u_s' a ∈ Icc (0 : ℝ) 1 := fun a => hu_range (es.symm a)
  have hT_pos' : 0 < T → ∃ f_s' : ℝ → ℝ,
      LipschitzWith (Real.toNNReal (T ^ (-(1 : ℝ) / 2))) f_s' ∧
      u_s' = bamlerErf ∘ f_s' := by
    intro hT_lt
    obtain ⟨f_s, hfs_lip, rfl⟩ := hT_pos hT_lt
    refine ⟨f_s ∘ es_iso.symm, ?_, rfl⟩
    simpa only [mul_one] using hfs_lip.comp es_iso.symm.isometry.lipschitzWith
  have hint_eq : ∀ x : EuclideanOneSlice I t,
      (∫ y : EuclideanOneSlice I s, u_s y
        ∂(euclideanOneNu I x.1 s hs (hst.le.trans_eq x.2.symm) :
          Measure (EuclideanOneSlice I s))) =
      ∫ a : ℝ, u_s' a ∂gaussianReal x.1.coord (Real.toNNReal (2 * (t - s))) := by
    intro x
    have hxt : x.1.time = t := x.2
    change (∫ y : EuclideanOneSlice I s, u_s y
        ∂((gaussianReal x.1.coord (Real.toNNReal (2 * (x.1.time - s)))).map es.symm)) = _
    rw [hxt, integral_map_equiv es.symm]
    rfl
  rcases gaussianReal_phi_lipschitz (sub_pos.mpr hst) hT u_s' hu_meas' hu_range' hT_pos' with
    ⟨c, hc⟩ | ⟨f_t', hft_lip', hft_eq'⟩
  · left
    exact ⟨c, fun x => (hint_eq x).trans (hc x.1.coord)⟩
  · right
    refine ⟨f_t' ∘ et_iso, ?_, fun x => (hint_eq x).trans (hft_eq' x.1.coord)⟩
    simpa only [mul_one] using hft_lip'.comp et_iso.isometry.lipschitzWith

/-- Property (7) (`reproduction`) for `euclideanOneNu`, proved via the Gaussian convolution
semigroup identity `gaussianReal_conv_gaussianReal`. -/
theorem euclideanOne_reproduction (I : Set ℝ)
    (t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (_ht₃ : t₃ ∈ I)
    (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ ≤ t₃) (x : EuclideanOneSlice I t₃)
    (S : Set (EuclideanOneSlice I t₁)) (hS : MeasurableSet S) :
    ((euclideanOneNu I x.1 t₁ ht₁ ((ht₁₂.trans ht₂₃).trans_eq x.2.symm) :
      Measure (EuclideanOneSlice I t₁)) S) =
    ∫⁻ y : EuclideanOneSlice I t₂,
      ((euclideanOneNu I y.1 t₁ ht₁ (ht₁₂.trans_eq y.2.symm) :
        Measure (EuclideanOneSlice I t₁)) S)
      ∂(euclideanOneNu I x.1 t₂ ht₂ (ht₂₃.trans_eq x.2.symm) :
        Measure (EuclideanOneSlice I t₂)) := by
  let e₁ := (euclideanOneSliceMeasurableEquiv I t₁ ht₁).symm
  let e₂ := (euclideanOneSliceMeasurableEquiv I t₂ ht₂).symm
  let A : Set ℝ := e₁ ⁻¹' S
  have hA : MeasurableSet A := e₁.measurable hS
  let v₁₂ : ℝ≥0 := Real.toNNReal (2 * (t₂ - t₁))
  let v₂₃ : ℝ≥0 := Real.toNNReal (2 * (t₃ - t₂))
  let v₁₃ : ℝ≥0 := Real.toNNReal (2 * (t₃ - t₁))
  have hv_sum : v₂₃ + v₁₂ = v₁₃ := by
    dsimp [v₁₂, v₂₃, v₁₃]
    have h1 : 0 ≤ 2 * (t₃ - t₂) := by linarith
    have h2 : 0 ≤ 2 * (t₂ - t₁) := by linarith
    rw [← Real.toNNReal_add h1 h2]
    congr 1
    ring
  have hxt₃ : x.1.time = t₃ := x.2
  change ((gaussianReal x.1.coord (Real.toNNReal (2 * (x.1.time - t₁)))).map e₁) S =
    ∫⁻ y : EuclideanOneSlice I t₂,
      ((gaussianReal y.1.coord (Real.toNNReal (2 * (y.1.time - t₁)))).map e₁) S
      ∂((gaussianReal x.1.coord (Real.toNNReal (2 * (x.1.time - t₂)))).map e₂)
  rw [hxt₃, Measure.map_apply e₁.measurable hS, e₂.measurableEmbedding.lintegral_map]
  change gaussianReal x.1.coord v₁₃ A =
    ∫⁻ b : ℝ,
      ((gaussianReal (e₂ b).1.coord (Real.toNNReal (2 * ((e₂ b).1.time - t₁)))).map e₁) S
      ∂gaussianReal x.1.coord v₂₃
  have hcongr :
      (∫⁻ b : ℝ,
        ((gaussianReal (e₂ b).1.coord (Real.toNNReal (2 * ((e₂ b).1.time - t₁)))).map e₁) S
        ∂gaussianReal x.1.coord v₂₃) =
      ∫⁻ b : ℝ,
        (∫⁻ z : ℝ, A.indicator 1 (b + z) ∂gaussianReal 0 v₁₂)
        ∂gaussianReal x.1.coord v₂₃ := by
    refine lintegral_congr fun b => ?_
    rw [Measure.map_apply e₁.measurable hS]
    change gaussianReal b v₁₂ A = ∫⁻ z : ℝ, A.indicator 1 (b + z) ∂gaussianReal 0 v₁₂
    have hmap_b : (gaussianReal 0 v₁₂).map (fun z : ℝ => b + z) = gaussianReal b v₁₂ := by
      simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := v₁₂) b
    rw [← hmap_b, ← lintegral_indicator_one hA,
      lintegral_map (measurable_one.indicator hA) (by fun_prop)]
  rw [hcongr, ← Measure.lintegral_conv (measurable_one.indicator hA),
    gaussianReal_conv_gaussianReal, add_zero, hv_sum, lintegral_indicator_one hA]

/-- **The genuine positive-dimensional ($n = 1$) static Euclidean Gaussian `MetricFlow`**
$\mathcal{X} = \mathbb{R} \times I$ over any time subset $I \subseteq \mathbb{R}$
(Bamler, Invent. Math. 233 (2023), Example 3.48, p. 1159; arXiv:2008.09298v2, `Ex_Rn_Gaussian`,
lines 1739--1744). -/
abbrev euclideanOneMetricFlow (I : Set ℝ) : MetricFlow.{0} where
  I := I
  X := EuclideanOnePoint I
  tf := euclideanOneTf I
  tf_mem := fun x => x.time_mem
  metric := instMetricSpaceEuclideanOneSlice I
  measurable := instMeasurableSpaceEuclideanOneSlice I
  borel := instBorelSpaceEuclideanOneSlice I
  complete := instCompleteSpaceEuclideanOneSlice I
  separable := instSeparableSpaceEuclideanOneSlice I
  nu := euclideanOneNu I
  nu_self := euclideanOne_nu_self I
  phi_lipschitz := euclideanOne_phi_lipschitz I
  reproduction := euclideanOne_reproduction I

/-! ### Static model, intrinsic property, and exact $H_1 = 4$ concentration for
`euclideanOneMetricFlow` -/

/-- Concrete `StaticModel` for `euclideanOneMetricFlow I` over any interval $I \subseteq
\mathbb{R}$, with model space $M = \mathbb{R}$ and transition kernels
$\nu'_{a; \tau} = \mathcal{N}(a, 2\tau)$. -/
def euclideanOneStaticModel (I : Set ℝ) (hI : I.OrdConnected) :
    StaticModel (euclideanOneMetricFlow I) where
  M := ℝ
  metric := inferInstance
  measurable := inferInstance
  borel := inferInstance
  nu' := fun a τ => ⟨gaussianReal a (Real.toNNReal (2 * τ)), inferInstance⟩
  phi := fun x => x.coord
  ordConnected_I := hI
  slice_isometry := fun t ht =>
    ⟨isometry_euclideanOneSliceCoord I t,
      (euclideanOneSliceEquiv I t ht).surjective⟩
  map_nu := fun s t hs _ hst x => by
    let e := euclideanOneSliceMeasurableEquiv I s hs
    have hxt : x.1.time = t := x.2
    change (((gaussianReal x.1.coord (Real.toNNReal (2 * (x.1.time - s)))).map e.symm).map e) =
      gaussianReal x.1.coord (Real.toNNReal (2 * (t - s)))
    rw [hxt, Measure.map_map e.measurable e.symm.measurable]
    have hcomp : (e : EuclideanOneSlice I s → ℝ) ∘ e.symm = _root_.id :=
       funext e.apply_symm_apply
    rw [hcomp, Measure.map_id]

/-- `euclideanOneMetricFlow I` is a static metric flow (`IsStaticMetricFlow`) over any interval
$I \subseteq \mathbb{R}$. -/
theorem euclideanOne_isStaticMetricFlow (I : Set ℝ) (hI : I.OrdConnected) :
    IsStaticMetricFlow (euclideanOneMetricFlow I) :=
  ⟨euclideanOneStaticModel I hI⟩

/-- Isometric equivalence between $\mathbb{R}$ and $1$-dimensional Euclidean space
$\mathbb{R}^1 = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,1)$. -/
def realIsometryEquivEuclideanSpaceOne : ℝ ≃ᵢ EuclideanSpace ℝ (Fin 1) where
  toFun a := WithLp.toLp 2 (fun _ : Fin 1 => a)
  invFun v := WithLp.ofLp v 0
  left_inv _ := rfl
  right_inv v := by
    ext i
    fin_cases i
    rfl
  isometry_toFun := by
    refine Isometry.of_dist_eq fun a b => ?_
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]
    dsimp
    rw [Real.sqrt_sq_eq_abs]
    exact abs_of_nonneg dist_nonneg

/-- `euclideanOneMetricFlow I` satisfies `IsIsometricToEuclideanStaticFlow 1` over any interval
$I \subseteq \mathbb{R}$. -/
theorem euclideanOne_isIsometricToEuclideanStaticFlow (I : Set ℝ) (hI : I.OrdConnected) :
    IsIsometricToEuclideanStaticFlow 1 (euclideanOneMetricFlow I) := by
  refine ⟨euclideanOneStaticModel I hI, ?_⟩
  exact ⟨realIsometryEquivEuclideanSpaceOne⟩

/-- Every time-slice of `euclideanOneMetricFlow I` is a length space (`IsIntrinsicAt`). -/
theorem euclideanOne_isIntrinsicAt (I : Set ℝ) (t : ℝ) :
    (euclideanOneMetricFlow I).IsIntrinsicAt t := by
  intro a b ε hε
  have ht : t ∈ I := a.2 ▸ a.1.time_mem
  let e := euclideanOneSliceIsometryEquiv I t ht
  let seg : ℝ → ℝ := fun θ => e a + θ * (e b - e a)
  have hseg_lip : LipschitzWith (Real.toNNReal (dist a b)) seg := by
    refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ => ?_
    have hd : dist a b = |e b - e a| := by
      rw [← e.isometry.dist_eq a b, Real.dist_eq, abs_sub_comm]
    rw [Real.coe_toNNReal _ dist_nonneg, hd, Real.dist_eq, Real.dist_eq]
    dsimp only [seg]
    apply le_of_eq
    calc |e a + θ₁ * (e b - e a) - (e a + θ₂ * (e b - e a))|
        = |(θ₁ - θ₂) * (e b - e a)| := by ring_nf
      _ = |e b - e a| * |θ₁ - θ₂| := by rw [abs_mul, mul_comm]
  let γ : ℝ → (euclideanOneMetricFlow I).Slice t := e.symm ∘ seg
  have hγ_lip : LipschitzWith (Real.toNNReal (dist a b)) γ := by
    simpa only [one_mul] using e.symm.isometry.lipschitzWith.comp hseg_lip
  refine ⟨γ, hγ_lip.continuous.continuousOn, ?_, ?_, ?_⟩
  · change e.symm (e a + 0 * (e b - e a)) = a
    rw [zero_mul, add_zero]
    exact e.symm_apply_apply a
  · change e.symm (e a + 1 * (e b - e a)) = b
    rw [one_mul, add_sub_cancel]
    exact e.symm_apply_apply b
  · have hvar : eVariationOn γ (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (dist a b) := by
      have hcomp :=
        hγ_lip.lipschitzOnWith.comp_eVariationOn_le (g := _root_.id)
          (s := Icc (0 : ℝ) 1) (mapsTo_id _)
      rw [eVariationOn_id_Icc 0 1, sub_zero, ENNReal.ofReal_one, mul_one] at hcomp
      have hcoe : ((Real.toNNReal (dist a b) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (dist a b) :=
        rfl
      simpa only [Function.comp_id, hcoe] using hcomp
    calc eVariationOn γ (Icc (0 : ℝ) 1)
        ≤ ENNReal.ofReal (dist a b) := hvar
      _ < ENNReal.ofReal (dist a b + ε) :=
          ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)

/-- `euclideanOneMetricFlow I` is intrinsic at every time $t \in I$. -/
theorem euclideanOne_isIntrinsic (I : Set ℝ) :
    (euclideanOneMetricFlow I).IsIntrinsic :=
  fun t _ => euclideanOne_isIntrinsicAt I t

/-- `euclideanOneMetricFlow I` is almost always intrinsic over any $I \subseteq \mathbb{R}$. -/
theorem euclideanOne_isAlmostAlwaysIntrinsic (I : Set ℝ) :
    (euclideanOneMetricFlow I).IsAlmostAlwaysIntrinsic := by
  have hempty :
      {t ∈ (euclideanOneMetricFlow I).I |
        ¬ (euclideanOneMetricFlow I).IsIntrinsicAt t} = ∅ := by
    ext t
    simp [euclideanOne_isIntrinsicAt I t]
  unfold MetricFlow.IsAlmostAlwaysIntrinsic
  rw [hempty, measure_empty]

/-- Second moment of a centered 1D Gaussian `gaussianReal 0 w` in `ℝ≥0∞`:
$\int^- z, \mathrm{ENNReal.ofReal}(z^2) \, d\mathcal{N}(0, w)(z) = \mathrm{ENNReal.ofReal}(w)$. -/
theorem lintegral_sq_gaussianReal_zero (w : ℝ≥0) :
    (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂gaussianReal 0 w) = ENNReal.ofReal (w : ℝ) := by
  have hmem : MemLp (_root_.id : ℝ → ℝ) 2 (gaussianReal 0 w) :=
    memLp_id_gaussianReal 2
  have hvar := ofReal_variance hmem
  rw [variance_id_gaussianReal, evariance_eq_lintegral_ofReal] at hvar
  simp only [id_eq] at hvar
  rw [integral_id_gaussianReal] at hvar
  simpa only [sub_zero] using hvar.symm

/-- Second moment of a general 1D Gaussian `gaussianReal m w` in `ℝ≥0∞`, proved via the
parallelogram identity $(z + m)^2 + (-z + m)^2 = 2(z^2 + m^2)$ and symmetry of `gaussianReal 0 w`:
$$\int^- z, \mathrm{ENNReal.ofReal}(z^2) \, d\mathcal{N}(m, w)(z) =
  \mathrm{ENNReal.ofReal}(m^2 + w).$$ -/
theorem lintegral_sq_gaussianReal (m : ℝ) (w : ℝ≥0) :
    (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂gaussianReal m w) =
      ENNReal.ofReal (m ^ 2 + (w : ℝ)) := by
  have hshift :
      (gaussianReal 0 w).map (fun z : ℝ => z + m) = gaussianReal m w := by
    simpa only [zero_add] using gaussianReal_map_add_const (μ := 0) (v := w) m
  rw [← hshift, lintegral_map (by fun_prop) (by fun_prop)]
  let I_pos : ℝ≥0∞ := ∫⁻ z : ℝ, ENNReal.ofReal ((z + m) ^ 2) ∂gaussianReal 0 w
  change I_pos = ENNReal.ofReal (m ^ 2 + (w : ℝ))
  have hneg_eq :
      (∫⁻ z : ℝ, ENNReal.ofReal ((-z + m) ^ 2) ∂gaussianReal 0 w) = I_pos := by
    have hsymm : (gaussianReal 0 w).map (fun z : ℝ => -z) = gaussianReal 0 w := by
      simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := w)
    dsimp only [I_pos]
    conv_rhs => rw [← hsymm]
    rw [lintegral_map (by fun_prop) (by fun_prop)]
  have h2 :
      2 * I_pos = 2 * ENNReal.ofReal (m ^ 2 + (w : ℝ)) := by
    rw [two_mul]
    nth_rw 2 [← hneg_eq]
    rw [← lintegral_add_left (by fun_prop)]
    have hpara :
        (fun z : ℝ => ENNReal.ofReal ((z + m) ^ 2) + ENNReal.ofReal ((-z + m) ^ 2)) =
          fun z : ℝ => 2 * (ENNReal.ofReal (z ^ 2) + ENNReal.ofReal (m ^ 2)) := by
      ext z
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    rw [hpara, lintegral_const_mul 2 (by fun_prop),
      lintegral_add_left (by fun_prop), lintegral_sq_gaussianReal_zero w,
      lintegral_const, measure_univ, mul_one,
      ← ENNReal.ofReal_add (NNReal.coe_nonneg w) (sq_nonneg m), add_comm (w : ℝ) (m ^ 2)]
  exact (ENNReal.mul_right_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp h2

/-- Exact variance formula between any two 1D Gaussian distributions:
$$\mathrm{Var}(\mathcal{N}(a_1, v_1), \mathcal{N}(a_2, v_2)) =
  \mathrm{ENNReal.ofReal}((a_1 - a_2)^2 + v_1 + v_2).$$ -/
theorem variance_gaussianReal (a₁ a₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    DifferentialGeometry.variance
      (⟨gaussianReal a₁ v₁, inferInstance⟩ : ProbabilityMeasure ℝ)
      (⟨gaussianReal a₂ v₂, inferInstance⟩ : ProbabilityMeasure ℝ) =
    ENNReal.ofReal ((a₁ - a₂) ^ 2 + (v₁ : ℝ) + (v₂ : ℝ)) := by
  unfold DifferentialGeometry.variance distSqKernel
  simp only [ProbabilityMeasure.coe_mk, Real.dist_eq]
  have hinner : ∀ y₁ : ℝ,
      (∫⁻ y₂ : ℝ, ENNReal.ofReal (|y₁ - y₂| ^ 2) ∂gaussianReal a₂ v₂) =
        ∫⁻ u : ℝ, ENNReal.ofReal ((y₁ + u) ^ 2) ∂gaussianReal (-a₂) v₂ := by
    intro y₁
    rw [← gaussianReal_map_neg (μ := a₂) (v := v₂),
      lintegral_map (by fun_prop) (by fun_prop)]
    refine lintegral_congr fun y₂ => ?_
    rw [sq_abs]
    ring_nf
  simp_rw [hinner]
  rw [← Measure.lintegral_conv (f := fun z : ℝ => ENNReal.ofReal (z ^ 2)) (by fun_prop),
    gaussianReal_conv_gaussianReal,
    lintegral_sq_gaussianReal (a₁ + -a₂) (v₁ + v₂)]
  congr 1
  push_cast
  ring

/-- The 1D dimensional concentration constant $H_1 = \mathrm{hnConcentrationConst}\,1$ equals
$4$. -/
@[simp]
theorem hnConcentrationConst_one : hnConcentrationConst 1 = 4 := by
  unfold hnConcentrationConst
  norm_num

/-- **Exact $H_1 = 4$ concentration (`IsHConcentrated (hnConcentrationConst 1)`) for
`euclideanOneMetricFlow I`** (Bamler, Invent. Math. 233 (2023), Theorem 3.36 / Example 3.48,
pp. 1154, 1159; arXiv:2008.09298v2, lines 1559, 1742). -/
theorem euclideanOne_isHConcentrated (I : Set ℝ) :
    (euclideanOneMetricFlow I).IsHConcentrated (hnConcentrationConst 1) := by
  intro s t hs _ hst x₁ x₂
  let e := (euclideanOneSliceMeasurableEquiv I s hs).symm
  let v : ℝ≥0 := Real.toNNReal (2 * (t - s))
  have hx₁ : x₁.1.time = t := x₁.2
  have hx₂ : x₂.1.time = t := x₂.2
  unfold DifferentialGeometry.variance distSqKernel
  change (∫⁻ y₁ : EuclideanOneSlice I s,
      (∫⁻ y₂ : EuclideanOneSlice I s,
        ENNReal.ofReal (dist y₁ y₂ ^ 2)
        ∂((gaussianReal x₂.1.coord (Real.toNNReal (2 * (x₂.1.time - s)))).map e))
      ∂((gaussianReal x₁.1.coord (Real.toNNReal (2 * (x₁.1.time - s)))).map e)) ≤ _
  rw [hx₁, hx₂, e.measurableEmbedding.lintegral_map]
  have hinner :
      (∫⁻ a₁ : ℝ,
        (∫⁻ y₂ : EuclideanOneSlice I s,
          ENNReal.ofReal (dist (e a₁) y₂ ^ 2)
          ∂((gaussianReal x₂.1.coord v).map e))
        ∂gaussianReal x₁.1.coord v) =
      DifferentialGeometry.variance
        (⟨gaussianReal x₁.1.coord v, inferInstance⟩ : ProbabilityMeasure ℝ)
        (⟨gaussianReal x₂.1.coord v, inferInstance⟩ : ProbabilityMeasure ℝ) := by
    unfold DifferentialGeometry.variance distSqKernel
    refine lintegral_congr fun a₁ => ?_
    rw [e.measurableEmbedding.lintegral_map]
    rfl
  rw [hinner, variance_gaussianReal]
  have hv_coe : (v : ℝ) = 2 * (t - s) :=
    Real.coe_toNNReal _ (by linarith)
  rw [hv_coe, hnConcentrationConst_one]
  change ENNReal.ofReal ((x₁.1.coord - x₂.1.coord) ^ 2 + 2 * (t - s) + 2 * (t - s)) ≤
    ENNReal.ofReal (|x₁.1.coord - x₂.1.coord| ^ 2 + 4 * (t - s))
  rw [sq_abs]
  apply le_of_eq
  congr 1
  ring

/-! ### The genuine $1$-dimensional static Euclidean Gaussian `MetricFlowPair` over
$(-\infty, 0)$ -/

/-- Every 1D Gaussian measure `gaussianReal μ v` with $v \neq 0$ has full support
`support = univ` on $\mathbb{R}$. -/
theorem support_gaussianReal_eq_univ (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal μ v).support = univ := by
  ext x
  simp only [mem_univ, iff_true, Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU
  have hvol_pos : 0 < volume V :=
    pos_iff_ne_zero.mpr (hV_open.measure_ne_zero volume ⟨x, hxV⟩)
  have hpos : 0 < gaussianReal μ v V := by
    by_contra hle
    have hzero : gaussianReal μ v V = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    have hvol_zero : volume V = 0 := gaussianReal_absolutelyContinuous' μ hv hzero
    exact hvol_pos.ne' hvol_zero
  exact hpos.trans_le (measure_mono hVU)

/-- The conjugate heat flow $\mu_t = \nu_{(0, 1); t} = (\pi_t^{-1})_* \mathcal{N}(0, 2(1 - t))$
for $t \in (-\infty, 0)$ on `euclideanOneMetricFlow (Iio 0)`. -/
def euclideanOneNegMu (t : ℝ) (ht : t ∈ (euclideanOneMetricFlow (Iio (0 : ℝ))).I) :
    ProbabilityMeasure ((euclideanOneMetricFlow (Iio (0 : ℝ))).Slice t) :=
  let e := (euclideanOneSliceMeasurableEquiv (Iio (0 : ℝ)) t ht).symm
  mapProba
    ⟨gaussianReal 0 (Real.toNNReal (2 * (1 - t))), inferInstance⟩
    e e.measurable

/-- `euclideanOneNegMu` is a conjugate heat flow on `euclideanOneMetricFlow (Iio 0)`, proved by
specializing `gaussianReal_conv_gaussianReal` to $(0, 1 - t) * (0, t - s) = (0, 1 - s)$. -/
theorem isConjHeatFlow_euclideanOneNegMu :
    (euclideanOneMetricFlow (Iio (0 : ℝ))).IsConjHeatFlow
      (euclideanOneMetricFlow (Iio (0 : ℝ))).I euclideanOneNegMu where
  subset := Subset.rfl
  reproduction := fun s t hs ht hst S hS => by
    let es := (euclideanOneSliceMeasurableEquiv (Iio (0 : ℝ)) s hs).symm
    let et := (euclideanOneSliceMeasurableEquiv (Iio (0 : ℝ)) t ht).symm
    let A : Set ℝ := es ⁻¹' S
    have hA : MeasurableSet A := es.measurable hS
    let v_st : ℝ≥0 := Real.toNNReal (2 * (t - s))
    let v_t1 : ℝ≥0 := Real.toNNReal (2 * (1 - t))
    let v_s1 : ℝ≥0 := Real.toNNReal (2 * (1 - s))
    have hv_sum : v_t1 + v_st = v_s1 := by
      dsimp [v_st, v_t1, v_s1]
      have h1 : 0 ≤ 2 * (1 - t) := by linarith [mem_Iio.mp ht]
      have h2 : 0 ≤ 2 * (t - s) := by linarith
      rw [← Real.toNNReal_add h1 h2]
      congr 1
      ring
    change ((gaussianReal 0 v_s1).map es) S =
      ∫⁻ x : EuclideanOneSlice (Iio (0 : ℝ)) t,
        ((gaussianReal x.1.coord (Real.toNNReal (2 * (x.1.time - s)))).map es) S
        ∂((gaussianReal 0 v_t1).map et)
    rw [Measure.map_apply es.measurable hS, et.measurableEmbedding.lintegral_map]
    have hcongr :
        (∫⁻ b : ℝ,
          ((gaussianReal (et b).1.coord (Real.toNNReal (2 * ((et b).1.time - s)))).map es) S
          ∂gaussianReal 0 v_t1) =
        ∫⁻ b : ℝ,
          (∫⁻ z : ℝ, A.indicator 1 (b + z) ∂gaussianReal 0 v_st)
          ∂gaussianReal 0 v_t1 := by
      refine lintegral_congr fun b => ?_
      rw [Measure.map_apply es.measurable hS]
      change gaussianReal b v_st A = ∫⁻ z : ℝ, A.indicator 1 (b + z) ∂gaussianReal 0 v_st
      have hmap_b : (gaussianReal 0 v_st).map (fun z : ℝ => b + z) = gaussianReal b v_st := by
        simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := v_st) b
      rw [← hmap_b, ← lintegral_indicator_one hA,
        lintegral_map (measurable_one.indicator hA) (by fun_prop)]
    rw [hcongr, ← Measure.lintegral_conv (measurable_one.indicator hA),
      gaussianReal_conv_gaussianReal, add_zero, hv_sum, lintegral_indicator_one hA]

/-- `euclideanOneNegMu t ht` has full support on the time-$t$ slice $\mathcal{X}_t \simeq
\mathbb{R}$ for every $t \in (-\infty, 0)$. -/
theorem fullSupport_euclideanOneNegMu (t : ℝ)
    (ht : t ∈ (euclideanOneMetricFlow (Iio (0 : ℝ))).I) :
    (euclideanOneNegMu t ht :
      Measure ((euclideanOneMetricFlow (Iio (0 : ℝ))).Slice t)).support = univ := by
  let e := (euclideanOneSliceIsometryEquiv (Iio (0 : ℝ)) t ht).toHomeomorph.symm
  have hv : Real.toNNReal (2 * (1 - t)) ≠ 0 := by
    intro h0
    have hcoe : ((Real.toNNReal (2 * (1 - t)) : ℝ≥0) : ℝ) = 0 := by rw [h0, NNReal.coe_zero]
    have ht_lt : t < 0 := mem_Iio.mp ht
    rw [Real.coe_toNNReal _ (by linarith)] at hcoe
    linarith
  exact support_map_homeomorph_eq_univ
    (gaussianReal 0 (Real.toNNReal (2 * (1 - t))))
    (support_gaussianReal_eq_univ 0 hv) e

/-- **The genuine positive-dimensional ($n = 1$) static Euclidean Gaussian `MetricFlowPair`**
$(\mathcal{X}, (\mu_t)_{t \in (-\infty, 0)})$ over $I = (-\infty, 0)$, with spatial slices isometric
to $\mathbb{R}$, conjugate heat kernels $\nu_{(x, t); s} = \mathcal{N}(x, 2(t - s))$, and
conjugate heat flow $\mu_t = \mathcal{N}(0, 2(1 - t))$. -/
abbrev euclideanOneMetricFlowPair : MetricFlowPair.{0} where
  I := Iio (0 : ℝ)
  X := euclideanOneMetricFlow (Iio (0 : ℝ))
  subset_I := Subset.rfl
  measurableSet_diff := by
    change MeasurableSet (Iio (0 : ℝ) \ Iio (0 : ℝ))
    rw [Set.sdiff_self]
    exact MeasurableSet.empty
  ae_defined := by
    change volume (Iio (0 : ℝ) \ Iio (0 : ℝ)) = 0
    rw [Set.sdiff_self, measure_empty]
  mu := euclideanOneNegMu
  isConjHeatFlow := isConjHeatFlow_euclideanOneNegMu
  fullSupport := fullSupport_euclideanOneNegMu

/-! ### $W_1$-Wasserstein stability and natural topology on `euclideanOneMetricFlow` -/

/-- Pushing `gaussianReal 0 1` forward by $z \mapsto a + \sqrt{v} z$ yields `gaussianReal a v`
for every $a \in \mathbb{R}$ and $v : \mathbb{R}_{\ge 0}$ (including $v = 0$). -/
theorem gaussianReal_zero_one_map_add_mul_sqrt (a : ℝ) (v : ℝ≥0) :
    (gaussianReal 0 (1 : ℝ≥0)).map (fun z : ℝ => a + Real.sqrt (v : ℝ) * z) =
      gaussianReal a v := by
  have hcomp : (fun z : ℝ => a + Real.sqrt (v : ℝ) * z) =
      (fun u : ℝ => a + u) ∘ (fun z : ℝ => Real.sqrt (v : ℝ) * z) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · ring
  · ext
    simp [Real.sq_sqrt (NNReal.coe_nonneg v)]

/-- Bochner second moment of the standard Gaussian `gaussianReal 0 1`:
$\int z^2 \, d\mathcal{N}(0, 1)(z) = 1$. -/
theorem integral_sq_gaussianReal_zero_one :
    (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 (1 : ℝ≥0)) = 1 := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := (1 : ℝ≥0))
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
  simpa only [sub_zero, NNReal.coe_one] using hv

/-- `fun z : ℝ => z ^ 2` is Bochner integrable under `gaussianReal 0 1`. -/
theorem integrable_sq_gaussianReal_zero_one :
    Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 (1 : ℝ≥0)) :=
  (memLp_id_gaussianReal (μ := 0) (v := (1 : ℝ≥0)) 2).integrable_sq

/-- Change-of-variables formula expressing any Bochner integral under `gaussianReal a v` as an
integral under the standard Gaussian `gaussianReal 0 1`. -/
theorem integral_gaussianReal_eq_integral_zero_one
    (a : ℝ) (v : ℝ≥0) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ x : ℝ, g x ∂gaussianReal a v) =
      ∫ z : ℝ, g (a + Real.sqrt (v : ℝ) * z) ∂gaussianReal 0 (1 : ℝ≥0) := by
  rw [← gaussianReal_zero_one_map_add_mul_sqrt a v,
    integral_map (by fun_prop) hg.aestronglyMeasurable]

/-- Explicit $W_1$-Wasserstein stability bound for `euclideanOneNu`:
for any $x_1, x_2 \in \mathrm{EuclideanOnePoint}\,I$ and $s \in I$ with
$s \le x_1.\mathrm{time}$ and $s \le x_2.\mathrm{time}$,
$$d_{W_1}^{\mathcal{X}_s}(\nu_{x_1; s}, \nu_{x_2; s}) \le
  \mathrm{ENNReal.ofReal}\left(|x_1.\mathrm{coord} - x_2.\mathrm{coord}| +
    2 \left|\sqrt{2(x_1.\mathrm{time} - s)} - \sqrt{2(x_2.\mathrm{time} - s)}\right|\right).$$ -/
theorem wassersteinOne_euclideanOneNu_le (I : Set ℝ)
    (x₁ x₂ : EuclideanOnePoint I) (s : ℝ) (hs : s ∈ I)
    (hst₁ : s ≤ euclideanOneTf I x₁) (hst₂ : s ≤ euclideanOneTf I x₂) :
    wassersteinOne
      (euclideanOneNu I x₁ s hs hst₁)
      (euclideanOneNu I x₂ s hs hst₂) ≤
    ENNReal.ofReal
      (|x₁.coord - x₂.coord| +
        2 * |Real.sqrt ((Real.toNNReal (2 * (x₁.time - s)) : ℝ≥0) : ℝ) -
          Real.sqrt ((Real.toNNReal (2 * (x₂.time - s)) : ℝ≥0) : ℝ)|) := by
  let v₁ : ℝ≥0 := Real.toNNReal (2 * (x₁.time - s))
  let v₂ : ℝ≥0 := Real.toNNReal (2 * (x₂.time - s))
  let es_iso := (euclideanOneSliceIsometryEquiv I s hs).symm
  let es := (euclideanOneSliceMeasurableEquiv I s hs).symm
  let φ₁ : ℝ → ℝ := fun z => x₁.coord + Real.sqrt (v₁ : ℝ) * z
  let φ₂ : ℝ → ℝ := fun z => x₂.coord + Real.sqrt (v₂ : ℝ) * z
  have hφ₁_meas : Measurable φ₁ := by dsimp [φ₁]; fun_prop
  have hφ₂_meas : Measurable φ₂ := by dsimp [φ₂]; fun_prop
  refine iSup_le fun f => ?_
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨C, _, hf_bound⟩ := f.bound
  have hf_meas : Measurable f := f.lipschitz.continuous.measurable
  have h1 :
      (∫ y : EuclideanOneSlice I s, f y
        ∂(euclideanOneNu I x₁ s hs hst₁ : Measure (EuclideanOneSlice I s))) =
      ∫ z : ℝ, f (es (φ₁ z)) ∂gaussianReal 0 (1 : ℝ≥0) := by
    change (∫ y : EuclideanOneSlice I s, f y
        ∂((gaussianReal x₁.coord v₁).map es)) = _
    rw [integral_map_equiv es,
      integral_gaussianReal_eq_integral_zero_one x₁.coord v₁
        (g := fun x : ℝ => f (es x)) (hf_meas.comp es.measurable)]
  have h2 :
      (∫ y : EuclideanOneSlice I s, f y
        ∂(euclideanOneNu I x₂ s hs hst₂ : Measure (EuclideanOneSlice I s))) =
      ∫ z : ℝ, f (es (φ₂ z)) ∂gaussianReal 0 (1 : ℝ≥0) := by
    change (∫ y : EuclideanOneSlice I s, f y
        ∂((gaussianReal x₂.coord v₂).map es)) = _
    rw [integral_map_equiv es,
      integral_gaussianReal_eq_integral_zero_one x₂.coord v₂
        (g := fun x : ℝ => f (es x)) (hf_meas.comp es.measurable)]
  have hint₁ : Integrable (fun z : ℝ => f (es (φ₁ z))) (gaussianReal 0 (1 : ℝ≥0)) :=
    integrable_gaussianReal_of_bounded 0 (1 : ℝ≥0)
      (hf_meas.comp (es.measurable.comp hφ₁_meas)) (fun z => hf_bound (es (φ₁ z)))
  have hint₂ : Integrable (fun z : ℝ => f (es (φ₂ z))) (gaussianReal 0 (1 : ℝ≥0)) :=
    integrable_gaussianReal_of_bounded 0 (1 : ℝ≥0)
      (hf_meas.comp (es.measurable.comp hφ₂_meas)) (fun z => hf_bound (es (φ₂ z)))
  unfold lipschitzIntegralDiff
  rw [h1, h2, ← integral_sub hint₁ hint₂]
  let c₀ : ℝ := |x₁.coord - x₂.coord| + |Real.sqrt (v₁ : ℝ) - Real.sqrt (v₂ : ℝ)|
  let c₁ : ℝ := |Real.sqrt (v₁ : ℝ) - Real.sqrt (v₂ : ℝ)|
  have hdom_int :
      Integrable (fun z : ℝ => c₀ + c₁ * z ^ 2) (gaussianReal 0 (1 : ℝ≥0)) :=
    (integrable_const c₀).add (integrable_sq_gaussianReal_zero_one.const_mul c₁)
  have hpt : ∀ z : ℝ,
      f (es (φ₁ z)) - f (es (φ₂ z)) ≤ c₀ + c₁ * z ^ 2 := by
    intro z
    have hfl := f.lipschitz.dist_le_mul (es_iso (φ₁ z)) (es_iso (φ₂ z))
    rw [NNReal.coe_one, one_mul, es_iso.isometry.dist_eq, Real.dist_eq, Real.dist_eq] at hfl
    have h_abs_z : |z| ≤ z ^ 2 + 1 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg (z + 1)], by nlinarith [sq_nonneg (z - 1)]⟩
    have hsplit : φ₁ z - φ₂ z =
        (x₁.coord - x₂.coord) + (Real.sqrt (v₁ : ℝ) - Real.sqrt (v₂ : ℝ)) * z := by
      dsimp [φ₁, φ₂]; ring
    have hstep : f (es (φ₁ z)) - f (es (φ₂ z)) ≤
        |x₁.coord - x₂.coord| +
          |Real.sqrt (v₁ : ℝ) - Real.sqrt (v₂ : ℝ)| * (z ^ 2 + 1) :=
      calc f (es (φ₁ z)) - f (es (φ₂ z))
          ≤ |f (es (φ₁ z)) - f (es (φ₂ z))| := le_abs_self _
        _ ≤ |φ₁ z - φ₂ z| := hfl
        _ = |(x₁.coord - x₂.coord) + (Real.sqrt (v₁ : ℝ) - Real.sqrt (v₂ : ℝ)) * z| := by
            rw [hsplit]
        _ ≤ |x₁.coord - x₂.coord| + |(Real.sqrt (v₁ : ℝ) - Real.sqrt (v₂ : ℝ)) * z| :=
            abs_add_le _ _
        _ = |x₁.coord - x₂.coord| + |Real.sqrt (v₁ : ℝ) - Real.sqrt (v₂ : ℝ)| * |z| := by
            rw [abs_mul]
        _ ≤ |x₁.coord - x₂.coord| +
              |Real.sqrt (v₁ : ℝ) - Real.sqrt (v₂ : ℝ)| * (z ^ 2 + 1) := by
            gcongr
    dsimp [c₀, c₁]
    linarith
  have hint_le := integral_mono (hint₁.sub hint₂) hdom_int hpt
  have hdom_eval :
      (∫ z : ℝ, (c₀ + c₁ * z ^ 2) ∂gaussianReal 0 (1 : ℝ≥0)) =
        |x₁.coord - x₂.coord| + 2 * |Real.sqrt (v₁ : ℝ) - Real.sqrt (v₂ : ℝ)| := by
    rw [integral_add (integrable_const c₀) (integrable_sq_gaussianReal_zero_one.const_mul c₁),
      integral_const, integral_const_mul, integral_sq_gaussianReal_zero_one,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    dsimp [c₀, c₁]
    ring
  exact hint_le.trans_eq hdom_eval

/-- Any open time set $O \subseteq \mathbb{R}$ induces a natural-open slab in
`euclideanOneMetricFlow I`. -/
theorem isNaturalOpen_euclideanOneMetricFlow_time_preimage (I O : Set ℝ) (hO : IsOpen O) :
    (euclideanOneMetricFlow I).IsNaturalOpen
      {x : (euclideanOneMetricFlow I).X | x.time ∈ O} := by
  intro x hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hO x.time hx
  have hδ2 : 0 < δ / 2 := half_pos hδ
  refine ⟨Real.sqrt (δ / 2), Real.sqrt_pos.mpr hδ2, fun r' hr' _ x' hx' => ?_⟩
  have hsub : r' ^ 2 ≤ δ / 2 := by
    calc r' ^ 2 ≤ (Real.sqrt (δ / 2)) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hr'.1, abs_of_pos (Real.sqrt_pos.mpr hδ2)]; exact hr'.2)
      _ = δ / 2 := Real.sq_sqrt hδ2.le
  have hIcc : x'.time ∈ Icc (x.time - r' ^ 2) (x.time + r' ^ 2) := hx'.1
  have hdist : |x'.time - x.time| < δ :=
    abs_sub_lt_iff.mpr ⟨by linarith [hIcc.2], by linarith [hIcc.1]⟩
  exact hball hdist

/-- For any open time interval $I \subseteq \mathbb{R}$ (such as $(-\infty, 0)$ or $\mathbb{R}$) and
any natural-open subset $W \subseteq (\mathrm{euclideanOneMetricFlow}\,I).X$, the preimage
$\{(a, t) \in \mathbb{R} \times \mathbb{R} \mid \exists ht : t \in I,
  \langle a, t, ht\rangle \in W\}$
is open in $\mathbb{R} \times \mathbb{R}$. -/
theorem isOpen_preimage_of_isNaturalOpen_euclideanOneMetricFlow
    {I : Set ℝ} (hI_open : IsOpen I)
    (W : Set (euclideanOneMetricFlow I).X)
    (hW : (euclideanOneMetricFlow I).IsNaturalOpen W) :
    IsOpen {q : ℝ × ℝ | ∃ ht : q.2 ∈ I, (⟨q.1, q.2, ht⟩ : EuclideanOnePoint I) ∈ W} := by
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨a, t⟩ ⟨ht, hxW⟩
  let x : EuclideanOnePoint I := ⟨a, t, ht⟩
  obtain ⟨δ_I, hδ_I, hball_I⟩ := Metric.isOpen_iff.mp hI_open t ht
  obtain ⟨r₀, hr₀, hpstar⟩ := hW x hxW
  have hδ2 : 0 < δ_I / 2 := half_pos hδ_I
  let r' : ℝ := min r₀ (Real.sqrt (δ_I / 2))
  have hr'_pos : 0 < r' := lt_min hr₀ (Real.sqrt_pos.mpr hδ2)
  have hr'_le_r₀ : r' ≤ r₀ := min_le_left r₀ _
  have hr'2_le : r' ^ 2 ≤ δ_I / 2 := by
    calc r' ^ 2 ≤ (Real.sqrt (δ_I / 2)) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_pos hr'_pos, abs_of_pos (Real.sqrt_pos.mpr hδ2)]
            exact min_le_right r₀ _)
      _ = δ_I / 2 := Real.sq_sqrt hδ2.le
  let s : ℝ := t - r' ^ 2
  have hs_mem : s ∈ I := by
    apply hball_I
    rw [Metric.mem_ball, Real.dist_eq]
    have : |s - t| = r' ^ 2 := by dsimp [s]; rw [sub_sub_cancel_left, abs_neg, abs_sq]
    linarith
  have hball_sub : (euclideanOneMetricFlow I).pStarBall x r' ⊆ W :=
    hpstar r' ⟨hr'_pos, hr'_le_r₀⟩ hs_mem
  let F : ℝ × ℝ → ℝ := fun q =>
    |a - q.1| +
      2 * |Real.sqrt (max 0 (2 * (t - s))) - Real.sqrt (max 0 (2 * (q.2 - s)))|
  have hF_cont : Continuous F := by fun_prop
  let V : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | q.2 ∈ I ∧ |q.2 - t| < r' ^ 2 ∧ F q < r'}
  have hV_open : IsOpen V := by
    refine (hI_open.preimage continuous_snd).inter ?_
    refine (isOpen_lt (Continuous.abs (continuous_snd.sub continuous_const))
      continuous_const).inter ?_
    exact isOpen_lt hF_cont continuous_const
  have hat_V : (a, t) ∈ V := by
    refine ⟨ht, ?_, ?_⟩
    · simp [sq_pos_of_pos hr'_pos]
    · simp [F, hr'_pos]
  refine ⟨V, ?_, hV_open, hat_V⟩
  rintro ⟨a', t'⟩ ⟨ht', hdt', hF_lt⟩
  refine ⟨ht', hball_sub ?_⟩
  let x' : EuclideanOnePoint I := ⟨a', t', ht'⟩
  have h_abs := abs_sub_lt_iff.mp hdt'
  have ht'_Icc : t' ∈ Icc (t - r' ^ 2) (t + r' ^ 2) :=
    ⟨by linarith [h_abs.2], by linarith [h_abs.1]⟩
  have hst : s ≤ t := sub_le_self t (sq_nonneg r')
  have hst' : s ≤ t' := ht'_Icc.1
  refine ⟨ht'_Icc, hs_mem, hst, hst', ?_⟩
  have hw := wassersteinOne_euclideanOneNu_le I x x' s hs_mem hst hst'
  have hF_eq :
      |x.coord - x'.coord| +
        2 * |Real.sqrt ((Real.toNNReal (2 * (x.time - s)) : ℝ≥0) : ℝ) -
          Real.sqrt ((Real.toNNReal (2 * (x'.time - s)) : ℝ≥0) : ℝ)| =
      F (a', t') := by
    simp only [x, x', F, Real.coe_toNNReal', max_comm (0 : ℝ)]
  rw [hF_eq] at hw
  exact hw.trans_lt (ENNReal.ofReal_lt_ofReal_iff hr'_pos |>.mpr hF_lt)

/-! ### The 1D Euclidean Gaussian heat kernel and its forward/backward heat equations -/

/-- The 1D Euclidean heat kernel $G(\tau, z) = (4\pi\tau)^{-1/2} \exp(-z^2 / (4\tau))$ for
$\tau > 0$ and $z \in \mathbb{R}$. -/
def gaussianHeatKernel1D (τ z : ℝ) : ℝ :=
  (4 * Real.pi * τ) ^ (-(1 : ℝ) / 2) * Real.exp (-z ^ 2 / (4 * τ))

/-- Strict positivity of `gaussianHeatKernel1D τ z` for $\tau > 0$. -/
theorem gaussianHeatKernel1D_pos {τ : ℝ} (hτ : 0 < τ) (z : ℝ) :
    0 < gaussianHeatKernel1D τ z := by
  unfold gaussianHeatKernel1D
  positivity

/-- Symmetry $G(\tau, -z) = G(\tau, z)$ of `gaussianHeatKernel1D`. -/
@[simp]
theorem gaussianHeatKernel1D_neg (τ z : ℝ) :
    gaussianHeatKernel1D τ (-z) = gaussianHeatKernel1D τ z := by
  unfold gaussianHeatKernel1D
  rw [neg_sq]

/-- Agreement of `gaussianHeatKernel1D τ (y - x)` with `gaussianPDFReal x (Real.toNNReal (2 * τ)) y`
for $\tau > 0$. -/
theorem gaussianPDFReal_eq_gaussianHeatKernel1D {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    gaussianPDFReal x (Real.toNNReal (2 * τ)) y = gaussianHeatKernel1D τ (y - x) := by
  rw [gaussianPDFReal_def, gaussianHeatKernel1D]
  dsimp only
  have hv : ((Real.toNNReal (2 * τ) : ℝ≥0) : ℝ) = 2 * τ :=
    Real.coe_toNNReal _ (by positivity)
  rw [hv]
  have h4 : 2 * Real.pi * (2 * τ) = 4 * Real.pi * τ := by ring
  have h2 : 2 * (2 * τ) = 4 * τ := by ring
  rw [h4, h2, Real.sqrt_eq_rpow,
    ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 4 * Real.pi * τ)]
  congr 2
  ring

/-- For every $\tau > 0$, $z \mapsto G(\tau, z)$ is $C^\infty$ (`ContDiff ℝ ⊤`). -/
theorem contDiff_gaussianHeatKernel1D_space (τ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (gaussianHeatKernel1D τ) := by
  unfold gaussianHeatKernel1D
  fun_prop

/-- First spatial derivative $\partial_z G(\tau, z) = G(\tau, z) \cdot (-z / (2\tau))$ for
$\tau \neq 0$. -/
theorem hasDerivAt_gaussianHeatKernel1D_space {τ : ℝ} (hτ : τ ≠ 0) (z : ℝ) :
    HasDerivAt (gaussianHeatKernel1D τ) (gaussianHeatKernel1D τ z * (-z / (2 * τ))) z := by
  have hq : HasDerivAt (fun w : ℝ => -w ^ 2 / (4 * τ)) (-z / (2 * τ)) z := by
    have h1 := ((hasDerivAt_pow 2 z).neg).div_const (4 * τ)
    refine h1.congr_deriv ?_
    field_simp [hτ]
    ring
  have hexp := (hq.exp).const_mul ((4 * Real.pi * τ) ^ (-(1 : ℝ) / 2))
  exact hexp.congr_deriv (by unfold gaussianHeatKernel1D; ring)

/-- First spatial derivative formula `deriv (gaussianHeatKernel1D τ) z`. -/
theorem deriv_gaussianHeatKernel1D_space {τ : ℝ} (hτ : τ ≠ 0) :
    deriv (gaussianHeatKernel1D τ) =
      fun z : ℝ => gaussianHeatKernel1D τ z * (-z / (2 * τ)) := by
  ext z
  exact (hasDerivAt_gaussianHeatKernel1D_space hτ z).deriv

/-- Second spatial derivative
$\partial_z^2 G(\tau, z) = G(\tau, z) \cdot \left(\frac{z^2}{4\tau^2} - \frac{1}{2\tau}\right)$
for $\tau \neq 0$. -/
theorem hasDerivAt_deriv_gaussianHeatKernel1D_space {τ : ℝ} (hτ : τ ≠ 0) (z : ℝ) :
    HasDerivAt (deriv (gaussianHeatKernel1D τ))
      (gaussianHeatKernel1D τ z * (z ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ))) z := by
  rw [deriv_gaussianHeatKernel1D_space hτ]
  have h1 := hasDerivAt_gaussianHeatKernel1D_space hτ z
  have h2 : HasDerivAt (fun w : ℝ => -w / (2 * τ)) (-1 / (2 * τ)) z := by
    have h := ((hasDerivAt_id' z).neg).div_const (2 * τ)
    exact h.congr_deriv (by ring)
  refine (h1.mul h2).congr_deriv ?_
  field_simp [hτ]
  ring

theorem deriv_deriv_gaussianHeatKernel1D_space {τ : ℝ} (hτ : τ ≠ 0) (z : ℝ) :
    deriv (deriv (gaussianHeatKernel1D τ)) z =
      gaussianHeatKernel1D τ z * (z ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) :=
  (hasDerivAt_deriv_gaussianHeatKernel1D_space hτ z).deriv

theorem hasDerivAt_comp_sub_const {g : ℝ → ℝ} {d : ℝ} (p c : ℝ)
    (hg : HasDerivAt g d (p - c)) :
    HasDerivAt (fun x : ℝ => g (x - c)) d p := by
  simpa only [Function.comp_def, mul_one] using
    hg.comp p ((hasDerivAt_id' p).sub_const c)

/-- Time-lag derivative
$\partial_\tau G(\tau, z) = G(\tau, z) \cdot \left(\frac{z^2}{4\tau^2} - \frac{1}{2\tau}\right)$
for $\tau > 0$. -/
theorem hasDerivAt_gaussianHeatKernel1D_time {τ : ℝ} (hτ : 0 < τ) (z : ℝ) :
    HasDerivAt (fun τ' : ℝ => gaussianHeatKernel1D τ' z)
      (gaussianHeatKernel1D τ z * (z ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ))) τ := by
  have h4piτ : 0 < 4 * Real.pi * τ := by positivity
  have hlin : HasDerivAt (fun τ' : ℝ => 4 * Real.pi * τ') (4 * Real.pi) τ := by
    simpa using (hasDerivAt_id τ).const_mul (4 * Real.pi)
  have hrpow :
      HasDerivAt (fun τ' : ℝ => (4 * Real.pi * τ') ^ (-(1 : ℝ) / 2))
        ((4 * Real.pi * τ) ^ (-(1 : ℝ) / 2) * (-1 / (2 * τ))) τ := by
    have h1 := hlin.rpow_const (p := -(1 : ℝ) / 2) (Or.inl h4piτ.ne')
    refine h1.congr_deriv ?_
    have hpow :
        (4 * Real.pi * τ) ^ (-(1 : ℝ) / 2 - 1) * (4 * Real.pi * τ) =
          (4 * Real.pi * τ) ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_add_one h4piτ.ne']
      congr 1
      ring
    calc 4 * Real.pi * (-(1 : ℝ) / 2) * (4 * Real.pi * τ) ^ (-(1 : ℝ) / 2 - 1)
        = ((4 * Real.pi * τ) ^ (-(1 : ℝ) / 2 - 1) * (4 * Real.pi * τ)) * (-1 / (2 * τ)) := by
          field_simp [hτ.ne']
      _ = (4 * Real.pi * τ) ^ (-(1 : ℝ) / 2) * (-1 / (2 * τ)) := by rw [hpow]
  have hq :
      HasDerivAt (fun τ' : ℝ => -z ^ 2 / (4 * τ')) (z ^ 2 / (4 * τ ^ 2)) τ := by
    have hfun : (fun τ' : ℝ => -z ^ 2 / (4 * τ')) =
        fun τ' : ℝ => (-z ^ 2 / 4) * τ'⁻¹ := by
      ext τ'
      ring
    rw [hfun]
    have h1 := (hasDerivAt_inv hτ.ne').const_mul (-z ^ 2 / 4)
    refine h1.congr_deriv ?_
    field_simp [hτ.ne']
  have hexp := hq.exp
  have hmul := hrpow.mul hexp
  exact hmul.congr_deriv (by unfold gaussianHeatKernel1D; ring)

/-- **1D Gaussian heat equation**: for $\tau > 0$ and $z \in \mathbb{R}$,
$$\partial_\tau G(\tau, z) = \partial_z^2 G(\tau, z).$$ -/
theorem hasDerivAt_gaussianHeatKernel1D_eq_deriv_deriv {τ : ℝ} (hτ : 0 < τ) (z : ℝ) :
    HasDerivAt (fun τ' : ℝ => gaussianHeatKernel1D τ' z)
      (deriv (deriv (gaussianHeatKernel1D τ)) z) τ := by
  rw [deriv_deriv_gaussianHeatKernel1D_space hτ.ne' z]
  exact hasDerivAt_gaussianHeatKernel1D_time hτ z

/-!
## Part 2: Positive-Dimensional ($n = 1$) Non-Vacuity of Repaired `Tangent.lean` & Black Box 1
-/

/-- The negative half-line $(-\infty, 0)$ as a `RealTimeInterval` with `carrier = Iio 0`,
`regular = Iio 0`, and `initial = -1`. -/
abbrev RealTimeInterval.neg : RealTimeInterval where
  carrier := Iio (0 : ℝ)
  regular := Iio (0 : ℝ)
  initial := -1
  initial_mem := by change (-1 : ℝ) < 0; norm_num
  regular_subset := Subset.rfl
  regular_isOpen := isOpen_Iio
  regular_mem_nhds := fun h => isOpen_Iio.mem_nhds h

/-- The constant Euclidean metric on $\mathbb{R}$ (`I = 𝓘(ℝ, ℝ)`) is a smooth Ricci flow solution
on any `D : RealTimeInterval`. -/
theorem isSolutionOn_const_realEuclidean (D : RealTimeInterval) :
    IsSolutionOn (I := 𝓘(ℝ, ℝ))
      (SolutionOn.const (I := 𝓘(ℝ, ℝ)) (euclideanMetric (E := ℝ)) D) :=
  isSolutionOn_const_of_ricciTensor_eq_zero
    (euclideanMetric (E := ℝ))
    DifferentialGeometry.Geometry.euclideanMetric_ricciTensor D

/-- The $1$-dimensional static Euclidean Ricci flow spacetime model on $M = \mathbb{R}$
($\dim_{\mathbb{R}} \mathbb{R} = 1$) over $D = (-\infty, 0)$. -/
abbrev euclideanOneRealSpaceTimeModel : RiemannianSpaceTimeModel.{0} 1 where
  E := ℝ
  finrank_E := Module.finrank_self ℝ
  M := ℝ
  D := RealTimeInterval.neg
  S := SolutionOn.const (I := 𝓘(ℝ, ℝ)) (euclideanMetric (E := ℝ)) RealTimeInterval.neg
  isSolution := isSolutionOn_const_realEuclidean RealTimeInterval.neg

@[simp]
theorem euclideanOneRealSpaceTimeModel_rm04_zero (t : ℝ) (p : ℝ) :
    metricRm04At (I := 𝓘(ℝ, ℝ)) (euclideanOneRealSpaceTimeModel.S.base.metric t) p = 0 :=
  DifferentialGeometry.Geometry.euclideanMetric_metricRm04At_eq_zero p

@[simp]
theorem euclideanOneRealSpaceTimeModel_ricci_zero (t : ℝ) (p : ℝ)
    (v w : TangentSpace 𝓘(ℝ, ℝ) p) :
    ricciTensor (I := 𝓘(ℝ, ℝ)) (euclideanOneRealSpaceTimeModel.S.base.metric t) p v w = 0 :=
  DifferentialGeometry.Geometry.euclideanMetric_ricciTensor p v w

@[simp]
theorem euclideanOneRealSpaceTimeModel_scalar_zero (t : ℝ) (p : ℝ) :
    euclideanOneRealSpaceTimeModel.S.scalar t p = 0 :=
  DifferentialGeometry.Geometry.euclideanMetric_scalarCurvature p

@[simp]
theorem euclideanOneRealSpaceTimeModel_rmNorm_zero (t : ℝ) (p : ℝ) :
    riemannianRmNorm (I := 𝓘(ℝ, ℝ)) (euclideanOneRealSpaceTimeModel.S.base.metric t) p = 0 := by
  unfold riemannianRmNorm
  rw [euclideanOneRealSpaceTimeModel_rm04_zero]
  have hz : Tensor0SBundle.normSq0S (I := 𝓘(ℝ, ℝ))
      (euclideanOneRealSpaceTimeModel.S.base.metric t) p 4 0 = 0 :=
    (Tensor0SBundle.normSq0S_eq_zero_iff _ _ _ _).mpr rfl
  rw [hz, Real.sqrt_zero]

@[simp]
theorem euclideanOneRealSpaceTimeModel_ricNorm_zero (t : ℝ) (p : ℝ) :
    riemannianRicNorm (I := 𝓘(ℝ, ℝ)) (euclideanOneRealSpaceTimeModel.S.base.metric t) p = 0 := by
  unfold riemannianRicNorm
  have hric0 : metricRicciAt (I := 𝓘(ℝ, ℝ))
      (euclideanOneRealSpaceTimeModel.S.base.metric t) p = 0 := by
    ext v
    have hv : v = vec2 (I := 𝓘(ℝ, ℝ)) (v 0) (v 1) := by
      ext i; fin_cases i <;> rfl
    rw [hv, metricRicciAt_apply_eq_ricciTensor]
    exact euclideanOneRealSpaceTimeModel_ricci_zero t p (v 0) (v 1)
  rw [hric0]
  have hz : Tensor0SBundle.normSq0S (I := 𝓘(ℝ, ℝ))
      (euclideanOneRealSpaceTimeModel.S.base.metric t) p 2 0 = 0 :=
    (Tensor0SBundle.normSq0S_eq_zero_iff _ _ _ _).mpr rfl
  rw [hz, Real.sqrt_zero]

/-- On `euclideanOneRealSpaceTimeModel`, the Riemannian distance `riemannianEDistOf` is the
standard Euclidean extended distance `edist q₁ q₂ = ENNReal.ofReal (dist q₁ q₂)`. -/
theorem euclideanOneRealSpaceTimeModel_riemannianEDistOf_eq (t : ℝ) (q₁ q₂ : ℝ) :
    riemannianEDistOf (I := 𝓘(ℝ, ℝ))
      (euclideanOneRealSpaceTimeModel.S.base.metric t) q₁ q₂ =
    ENNReal.ofReal (dist q₁ q₂) := by
  have h := DifferentialGeometry.Geometry.riemannianEDistOf_standardEuclideanMetric q₁ q₂
  rw [edist_dist] at h
  exact h

/-- On `euclideanOneRealSpaceTimeModel`, the Riemannian volume measure `volumeMeasure t` is
Lebesgue measure `volume : Measure ℝ`. -/
theorem euclideanOneRealSpaceTimeModel_volumeMeasure_eq (t : ℝ) :
    euclideanOneRealSpaceTimeModel.volumeMeasure t = (volume : Measure ℝ) :=
  DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_euclideanMetric

/-- On `euclideanOneRealSpaceTimeModel`, the spatial Laplacian `laplacianAt` of any $C^2$ function
$F : \mathbb{R} \to \mathbb{R}$ is the second derivative `deriv (deriv F) p`. -/
theorem euclideanOneRealSpaceTimeModel_laplacianAt_eq
    (t : ℝ) {F : ℝ → ℝ} {p : ℝ} (hF : ContDiffAt ℝ 2 F p) :
    laplacianAt (I := 𝓘(ℝ, ℝ)) (flowG (I := 𝓘(ℝ, ℝ)) euclideanOneRealSpaceTimeModel.S) t F p =
      deriv (deriv F) p := by
  change DifferentialGeometry.Geometry.Operator.laplacian
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (euclideanMetric (E := ℝ)))
      (euclideanMetric (E := ℝ)) F p =
    deriv (deriv F) p
  rw [DifferentialGeometry.Geometry.laplacian_euclideanMetric hF,
    InnerProductSpace.laplacian_eq_iteratedDeriv_real,
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

open Classical in
/-- Chart map $\phi : \mathbb{R} \to \mathbb{R} \to (\mathrm{euclideanOneMetricFlow}\,(Iio\,0)).X$
for `euclideanOneRegularPointChart`. -/
def euclideanOneNegChartPhi (p t : ℝ) : (euclideanOneMetricFlow (Iio (0 : ℝ))).X :=
  if ht : t ∈ Iio (0 : ℝ) then ⟨p, t, ht⟩ else ⟨p, -1, by change (-1 : ℝ) < 0; norm_num⟩

@[simp]
theorem euclideanOneNegChartPhi_of_mem (p : ℝ) {t : ℝ} (ht : t ∈ Iio (0 : ℝ)) :
    euclideanOneNegChartPhi p t = ⟨p, t, ht⟩ := by
  unfold euclideanOneNegChartPhi
  exact dite_eq_left_of_eq_true (eq_true ht)

@[simp]
theorem euclideanOneNegChartPhi_coord (p t : ℝ) :
    (euclideanOneNegChartPhi p t).coord = p := by
  unfold euclideanOneNegChartPhi
  split_ifs <;> rfl

@[simp]
theorem euclideanOneNegChartPhi_time_of_mem (p : ℝ) {t : ℝ} (ht : t ∈ Iio (0 : ℝ)) :
    (euclideanOneNegChartPhi p t).time = t := by
  rw [euclideanOneNegChartPhi_of_mem p ht]

/-- Concrete `RegularPointChart` of dimension $n = 1$ at any point
$x_0 \in (\mathrm{euclideanOneMetricFlow}\,(Iio\,0)).X$. -/
abbrev euclideanOneRegularPointChart
    (x₀ : (euclideanOneMetricFlow (Iio (0 : ℝ))).X) :
    RegularPointChart (euclideanOneMetricFlow (Iio (0 : ℝ))) 1 x₀ where
  model := euclideanOneRealSpaceTimeModel
  subinterval_I := Subset.rfl
  isOpenIn_I := ⟨univ, isOpen_univ, (inter_univ _).symm⟩
  regular_dense := fun _ ht => subset_closure ht
  phi := euclideanOneNegChartPhi
  phiInv := fun x => (x.coord, x.time)
  U := univ
  U_eq := by
    ext x
    simp only [mem_univ, mem_ofPred_eq, true_iff]
    refine ⟨x.coord, x.time, x.time_mem, ?_⟩
    rw [euclideanOneNegChartPhi_of_mem x.coord x.time_mem]
  p₀ := x₀.coord
  t₀ := x₀.time
  ht₀ := x₀.time_mem
  phi_base := by rw [euclideanOneNegChartPhi_of_mem x₀.coord x₀.time_mem]
  isNaturalOpen_U := (euclideanOneMetricFlow (Iio (0 : ℝ))).isNaturalOpen_univ
  left_inv := fun p t ht => by rw [euclideanOneNegChartPhi_of_mem p ht]
  right_inv := fun x _ =>
    ⟨x.time_mem, by rw [euclideanOneNegChartPhi_of_mem x.coord x.time_mem]⟩
  naturalOpen_time_image := fun O hO => by
    have heq :
        {x : (euclideanOneMetricFlow (Iio (0 : ℝ))).X |
          x ∈ (univ : Set _) ∧ (x.coord, x.time).2 ∈ O} =
        {x : (euclideanOneMetricFlow (Iio (0 : ℝ))).X | x.time ∈ O} := by
      ext x
      simp
    rw [heq]
    exact isNaturalOpen_euclideanOneMetricFlow_time_preimage (Iio (0 : ℝ)) O hO
  isOpen_preimage := fun W hW => by
    let O : Set (ℝ × ℝ) :=
      {q : ℝ × ℝ | ∃ ht : q.2 ∈ Iio (0 : ℝ),
        (⟨q.1, q.2, ht⟩ : EuclideanOnePoint (Iio (0 : ℝ))) ∈ W}
    have hO : IsOpen O :=
      isOpen_preimage_of_isNaturalOpen_euclideanOneMetricFlow isOpen_Iio W hW
    refine ⟨O, hO, fun p t ht => ?_⟩
    rw [euclideanOneNegChartPhi_of_mem p ht]
    simp only [O, mem_ofPred_eq]
    exact ⟨fun h => ⟨ht, h⟩, fun ⟨_, h⟩ => h⟩
  time_preserving := fun p t ht =>
    euclideanOneNegChartPhi_time_of_mem p ht
  local_isometry := fun t ht p => by
    refine ⟨univ, isOpen_univ, mem_univ p, ?_, fun q₁ _ q₂ _ => ?_⟩
    · have himg :
          ((fun q : ℝ =>
            (⟨euclideanOneNegChartPhi q t,
              euclideanOneNegChartPhi_time_of_mem q ht⟩ :
              (euclideanOneMetricFlow (Iio (0 : ℝ))).Slice t)) '' univ) = univ := by
        ext y
        simp only [mem_image, mem_univ, true_and, iff_true]
        refine ⟨y.1.coord, ?_⟩
        apply Subtype.ext
        dsimp only
        rw [euclideanOneNegChartPhi_of_mem y.1.coord ht]
        exact EuclideanOnePoint.ext rfl y.2.symm
      rw [himg]
      exact isOpen_univ
    · rw [euclideanOneRealSpaceTimeModel_riemannianEDistOf_eq]
      congr 1
      change |((euclideanOneNegChartPhi q₁ t).coord -
        (euclideanOneNegChartPhi q₂ t).coord)| = |q₁ - q₂|
      rw [euclideanOneNegChartPhi_coord, euclideanOneNegChartPhi_coord]

/-- Every point of `euclideanOneMetricFlow (Iio 0)` is a $1$-dimensional regular point in
`(euclideanOneMetricFlow (Iio 0)).regularPartOfDim 1`. -/
@[simp]
theorem euclideanOne_regularPartOfDim_one :
    (euclideanOneMetricFlow (Iio (0 : ℝ))).regularPartOfDim 1 = univ :=
  eq_univ_of_forall fun x => ⟨euclideanOneRegularPointChart x⟩

open Classical in
/-- Survival predicate for `euclideanOneSpacetimeData`: $x$ survives to $s$ iff
$s \in (-\infty, 0)$. -/
def euclideanOneNegSurvivesTo (_x : (euclideanOneMetricFlow (Iio (0 : ℝ))).X) (s : ℝ) : Prop :=
  s ∈ Iio (0 : ℝ)

open Classical in
/-- Trajectory map `timeFlow` of $\partial_{\mathfrak{t}}$ on `euclideanOneMetricFlow (Iio 0)`. -/
def euclideanOneNegTimeFlow (x : (euclideanOneMetricFlow (Iio (0 : ℝ))).X) (s : ℝ) :
    (euclideanOneMetricFlow (Iio (0 : ℝ))).X :=
  euclideanOneNegChartPhi x.coord s

open Classical in
/-- Heat kernel
$K(x; y) = G(\mathfrak{t}(x) - \mathfrak{t}(y), x.\mathrm{coord} - y.\mathrm{coord})$
on `euclideanOneMetricFlow (Iio 0)`. -/
def euclideanOneNegHeatKernel (x y : (euclideanOneMetricFlow (Iio (0 : ℝ))).X) : ℝ :=
  if _h : y.time < x.time then
    gaussianHeatKernel1D (x.time - y.time) (x.coord - y.coord)
  else
    1

@[simp]
theorem euclideanOneNegHeatKernel_of_lt {x y : (euclideanOneMetricFlow (Iio (0 : ℝ))).X}
    (h : y.time < x.time) :
    euclideanOneNegHeatKernel x y =
      gaussianHeatKernel1D (x.time - y.time) (x.coord - y.coord) := by
  unfold euclideanOneNegHeatKernel
  exact dite_eq_left_of_eq_true (eq_true h)

/-- Concrete $1$-dimensional `RegularSpacetimeData` on `euclideanOneMetricFlow (Iio 0)`,
with Lebesgue slice volume and the genuine 1D Gaussian heat kernel
$K(x; y) = (4\pi(\mathfrak{t}(x) - \mathfrak{t}(y)))^{-1/2}
\exp(-(x.\mathrm{coord} - y.\mathrm{coord})^2 / (4(\mathfrak{t}(x) - \mathfrak{t}(y))))$ solving
both the conjugate heat equation $\square^*_y K(x; \cdot) = 0$ and the forward heat equation
$\square_x K(\cdot; y) = 0$. -/
abbrev euclideanOneSpacetimeData :
    RegularSpacetimeData (euclideanOneMetricFlow (Iio (0 : ℝ))) 1 where
  regSet := univ
  regSet_eq := euclideanOne_regularPartOfDim_one.symm
  chartAt := fun x₀ _ => euclideanOneRegularPointChart x₀
  chartAt_U_subset := fun _ _ => Subset.rfl
  sliceVolume := fun t ht =>
    (volume : Measure ℝ).map (euclideanOneSliceMeasurableEquiv (Iio (0 : ℝ)) t ht).symm
  sliceVolume_chart := fun x₀ _ t ht A hA => by
    let e := (euclideanOneSliceMeasurableEquiv (Iio (0 : ℝ)) t ht).symm
    have hvol :
        ((euclideanOneRegularPointChart x₀).model.volumeMeasure t) A =
          (volume : Measure ℝ) A := by
      rw [euclideanOneRealSpaceTimeModel_volumeMeasure_eq]
    rw [hvol]
    change ((volume : Measure ℝ).map e)
        ((euclideanOneRegularPointChart x₀).phiSlice t ht '' A) =
      (volume : Measure ℝ) A
    have himg :
        ((euclideanOneRegularPointChart x₀).phiSlice t ht '' A) = e '' A := by
      ext y
      simp only [mem_image]
      refine exists_congr fun a => and_congr_right fun _ => ?_
      have hphi :
          (euclideanOneRegularPointChart x₀).phiSlice t ht a = e a := by
        apply euclideanOneSliceCoord_injective (Iio (0 : ℝ)) t
        dsimp [RegularPointChart.phiSlice, e, euclideanOneSliceMeasurableEquiv,
          euclideanOneSliceIsometryEquiv, euclideanOneSliceEquiv,
          euclideanOneSliceOfCoord, euclideanOneSliceCoord]
        exact euclideanOneNegChartPhi_coord a t
      rw [hphi]
    rw [himg, Measure.map_apply e.measurable
      (e.measurableEmbedding.measurableSet_image.mpr hA),
      e.injective.preimage_image]
  rmNorm := fun _ => 0
  rmNorm_chart := fun _ _ p t _ => (euclideanOneRealSpaceTimeModel_rmNorm_zero t p).symm
  ricNorm := fun _ => 0
  ricNorm_chart := fun _ _ p t _ => (euclideanOneRealSpaceTimeModel_ricNorm_zero t p).symm
  scalarCurv := fun _ => 0
  scalarCurv_chart := fun _ _ p t _ => (euclideanOneRealSpaceTimeModel_scalar_zero t p).symm
  survivesTo := euclideanOneNegSurvivesTo
  timeFlow := euclideanOneNegTimeFlow
  survivesTo_self := fun x _ =>
    ⟨x.time_mem, by
      unfold euclideanOneNegTimeFlow
      exact euclideanOneNegChartPhi_of_mem x.coord x.time_mem⟩
  timeFlow_mem_and_tf := fun x _ s hs _ =>
    ⟨mem_univ _, by
      unfold euclideanOneNegTimeFlow
      exact euclideanOneNegChartPhi_time_of_mem x.coord hs⟩
  timeFlow_chart := fun _ _ p t s _ hs => by
    refine ⟨hs, ?_⟩
    unfold euclideanOneNegTimeFlow
    dsimp [euclideanOneRegularPointChart]
    rw [euclideanOneNegChartPhi_coord]
  heatKernel := euclideanOneNegHeatKernel
  heatKernel_pos := fun x y _ hst => by
    rw [euclideanOneNegHeatKernel_of_lt hst]
    exact gaussianHeatKernel1D_pos (sub_pos.mpr hst) (x.coord - y.coord)
  nu_compl_regSlice_zero := fun _ _ _ _ => by simp
  nu_restrict_eq_withDensity := fun x s hs hst => by
    have hreg :
        {y : (euclideanOneMetricFlow (Iio (0 : ℝ))).Slice s | y.1 ∈ (univ : Set _)} = univ :=
      eq_univ_of_forall fun y => mem_univ y.1
    rw [hreg, Measure.restrict_univ, Measure.restrict_univ]
    let e := (euclideanOneSliceMeasurableEquiv (Iio (0 : ℝ)) s hs).symm
    let τ : ℝ := x.time - s
    have hτ : 0 < τ := sub_pos.mpr hst
    let v : ℝ≥0 := Real.toNNReal (2 * τ)
    have hv : v ≠ 0 := by
      intro h0
      have hcoe : (v : ℝ) = 0 := by rw [h0, NNReal.coe_zero]
      rw [Real.coe_toNNReal _ (by positivity)] at hcoe
      linarith
    ext S hS
    change ((gaussianReal x.coord v).map e) S =
      (((volume : Measure ℝ).map e).withDensity
        (fun y : EuclideanOneSlice (Iio (0 : ℝ)) s =>
          ENNReal.ofReal (euclideanOneNegHeatKernel x y.1))) S
    rw [Measure.map_apply e.measurable hS,
      withDensity_apply _ hS,
      Measure.restrict_map e.measurable hS,
      e.measurableEmbedding.lintegral_map]
    rw [gaussianReal_of_var_ne_zero x.coord hv,
      withDensity_apply _ (e.measurable hS)]
    refine lintegral_congr fun a => ?_
    rw [gaussianPDF_def]
    dsimp only [v]
    rw [gaussianPDFReal_eq_gaussianHeatKernel1D hτ x.coord a]
    congr 1
    have het : (e a).1.time < x.time := by
      have : (e a).1.time = s := (e a).2
      rwa [this]
    rw [euclideanOneNegHeatKernel_of_lt het]
    have het_eq : (e a).1.time = s := (e a).2
    have hec : (e a).1.coord = a := rfl
    rw [het_eq, hec, ← gaussianHeatKernel1D_neg, neg_sub]
  heatKernel_conj_heat_eq := fun x y₀ _ s hs hst => by
    have hτ : 0 < x.time - s := sub_pos.mpr hst
    let F_s : ℝ → ℝ := fun q => gaussianHeatKernel1D (x.time - s) (x.coord - q)
    have hF_eq :
        (fun q : ℝ =>
          euclideanOneNegHeatKernel x
            ((euclideanOneRegularPointChart y₀).phi q s)) = F_s := by
      ext q
      dsimp [euclideanOneRegularPointChart, F_s]
      rw [euclideanOneNegChartPhi_of_mem q hs, euclideanOneNegHeatKernel_of_lt hst]
    have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F_s := by
      dsimp [F_s]
      exact (contDiff_gaussianHeatKernel1D_space (x.time - s)).comp
        (contDiff_const.sub contDiff_id)
    refine ⟨?_, fun q => ?_⟩
    · change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ => euclideanOneNegHeatKernel x
          ((euclideanOneRegularPointChart y₀).phi q s))
      rw [hF_eq]
      exact contMDiff_iff_contDiff.mpr hF_smooth
    · change HasDerivWithinAt
        (fun s' : ℝ =>
          euclideanOneNegHeatKernel x
            ((euclideanOneRegularPointChart y₀).phi q s'))
        (-laplacianAt (I := 𝓘(ℝ, ℝ)) (flowG (I := 𝓘(ℝ, ℝ)) euclideanOneRealSpaceTimeModel.S) s
            (fun q' : ℝ =>
              euclideanOneNegHeatKernel x
                ((euclideanOneRegularPointChart y₀).phi q' s)) q +
          euclideanOneRealSpaceTimeModel.S.scalar s q *
            euclideanOneNegHeatKernel x
              ((euclideanOneRegularPointChart y₀).phi q s))
        (Iio (0 : ℝ)) s
      rw [euclideanOneRealSpaceTimeModel_scalar_zero, zero_mul, add_zero, hF_eq,
        euclideanOneRealSpaceTimeModel_laplacianAt_eq s
          ((hF_smooth.contDiffAt).of_le (by norm_num))]
      have hderiv1 : deriv F_s =
          fun q' : ℝ => -deriv (gaussianHeatKernel1D (x.time - s)) (x.coord - q') := by
        ext q'
        have h1 : HasDerivAt F_s
            (gaussianHeatKernel1D (x.time - s) (x.coord - q') *
              (-(x.coord - q') / (2 * (x.time - s))) * -1) q' :=
          (hasDerivAt_gaussianHeatKernel1D_space hτ.ne' (x.coord - q')).comp q'
            ((hasDerivAt_id' q').const_sub x.coord)
        rw [h1.deriv, (hasDerivAt_gaussianHeatKernel1D_space hτ.ne' (x.coord - q')).deriv]
        ring
      have hderiv2 : deriv (deriv F_s) q =
          deriv (deriv (gaussianHeatKernel1D (x.time - s))) (x.coord - q) := by
        rw [hderiv1, deriv_deriv_gaussianHeatKernel1D_space hτ.ne' (x.coord - q)]
        have h1 := hasDerivAt_deriv_gaussianHeatKernel1D_space hτ.ne' (x.coord - q)
        have h2 : HasDerivAt
            (fun q' : ℝ => -deriv (gaussianHeatKernel1D (x.time - s)) (x.coord - q'))
            (-(gaussianHeatKernel1D (x.time - s) (x.coord - q) *
              ((x.coord - q) ^ 2 / (4 * (x.time - s) ^ 2) - 1 / (2 * (x.time - s))) * -1)) q :=
          (h1.comp q ((hasDerivAt_id' q).const_sub x.coord)).neg
        rw [h2.deriv]
        ring
      rw [hderiv2]
      have htime :
          HasDerivAt
            (fun s' : ℝ => gaussianHeatKernel1D (x.time - s') (x.coord - q))
            (-deriv (deriv (gaussianHeatKernel1D (x.time - s))) (x.coord - q)) s := by
        have h1 := (hasDerivAt_gaussianHeatKernel1D_eq_deriv_deriv hτ (x.coord - q)).comp s
          ((hasDerivAt_id' s).const_sub x.time)
        exact h1.congr_deriv (by ring)
      have hev :
          (fun s' : ℝ => gaussianHeatKernel1D (x.time - s') (x.coord - q)) =ᶠ[𝓝 s]
            (fun s' : ℝ =>
              euclideanOneNegHeatKernel x
                ((euclideanOneRegularPointChart y₀).phi q s')) := by
        filter_upwards [isOpen_Iio.mem_nhds hs, isOpen_Iio.mem_nhds hst] with s' hs' hst'
        change gaussianHeatKernel1D (x.time - s') (x.coord - q) =
          euclideanOneNegHeatKernel x (euclideanOneNegChartPhi q s')
        rw [euclideanOneNegChartPhi_of_mem q hs',
          euclideanOneNegHeatKernel_of_lt (mem_Iio.mp hst')]
      exact (htime.congr_of_eventuallyEq hev.symm).hasDerivWithinAt
  heatKernel_forward_heat_eq := fun y _ x₀ _ t ht hst => by
    have hτ : 0 < t - y.time := sub_pos.mpr hst
    let F_t : ℝ → ℝ := fun p => gaussianHeatKernel1D (t - y.time) (p - y.coord)
    have hF_eq :
        (fun p : ℝ =>
          euclideanOneNegHeatKernel
            ((euclideanOneRegularPointChart x₀).phi p t) y) = F_t := by
      ext p
      dsimp [euclideanOneRegularPointChart, F_t]
      rw [euclideanOneNegChartPhi_of_mem p ht, euclideanOneNegHeatKernel_of_lt hst]
    have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F_t := by
      dsimp [F_t]
      exact (contDiff_gaussianHeatKernel1D_space (t - y.time)).comp
        (contDiff_id.sub contDiff_const)
    refine ⟨?_, fun p => ?_⟩
    · change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ =>
          euclideanOneNegHeatKernel
            ((euclideanOneRegularPointChart x₀).phi p t) y)
      rw [hF_eq]
      exact contMDiff_iff_contDiff.mpr hF_smooth
    · change HasDerivWithinAt
        (fun t' : ℝ =>
          euclideanOneNegHeatKernel
            ((euclideanOneRegularPointChart x₀).phi p t') y)
        (laplacianAt (I := 𝓘(ℝ, ℝ)) (flowG (I := 𝓘(ℝ, ℝ)) euclideanOneRealSpaceTimeModel.S) t
          (fun p' : ℝ =>
            euclideanOneNegHeatKernel
              ((euclideanOneRegularPointChart x₀).phi p' t) y) p)
        (Iio (0 : ℝ)) t
      rw [hF_eq,
        euclideanOneRealSpaceTimeModel_laplacianAt_eq t
          ((hF_smooth.contDiffAt).of_le (by norm_num))]
      have hderiv1 : deriv F_t =
          fun p' : ℝ => deriv (gaussianHeatKernel1D (t - y.time)) (p' - y.coord) := by
        ext p'
        have h1 : HasDerivAt F_t
            (gaussianHeatKernel1D (t - y.time) (p' - y.coord) *
              (-(p' - y.coord) / (2 * (t - y.time)))) p' :=
          hasDerivAt_comp_sub_const p' y.coord
            (hasDerivAt_gaussianHeatKernel1D_space hτ.ne' (p' - y.coord))
        rw [h1.deriv, (hasDerivAt_gaussianHeatKernel1D_space hτ.ne' (p' - y.coord)).deriv]
      have hderiv2 : deriv (deriv F_t) p =
          deriv (deriv (gaussianHeatKernel1D (t - y.time))) (p - y.coord) := by
        rw [hderiv1, deriv_deriv_gaussianHeatKernel1D_space hτ.ne' (p - y.coord)]
        have h2 :=
          hasDerivAt_comp_sub_const p y.coord
            (hasDerivAt_deriv_gaussianHeatKernel1D_space hτ.ne' (p - y.coord))
        rw [h2.deriv]
      rw [hderiv2]
      have htime :
          HasDerivAt
            (fun t' : ℝ => gaussianHeatKernel1D (t' - y.time) (p - y.coord))
            (deriv (deriv (gaussianHeatKernel1D (t - y.time))) (p - y.coord)) t := by
        have h1 := (hasDerivAt_gaussianHeatKernel1D_eq_deriv_deriv hτ (p - y.coord)).comp t
          ((hasDerivAt_id' t).sub_const y.time)
        exact h1.congr_deriv (by ring)
      have hev :
          (fun t' : ℝ => gaussianHeatKernel1D (t' - y.time) (p - y.coord)) =ᶠ[𝓝 t]
            (fun t' : ℝ =>
              euclideanOneNegHeatKernel
                ((euclideanOneRegularPointChart x₀).phi p t') y) := by
        filter_upwards [isOpen_Iio.mem_nhds ht, isOpen_Ioi.mem_nhds hst] with t' ht' hst'
        change gaussianHeatKernel1D (t' - y.time) (p - y.coord) =
          euclideanOneNegHeatKernel (euclideanOneNegChartPhi p t') y
        rw [euclideanOneNegChartPhi_of_mem p ht',
          euclideanOneNegHeatKernel_of_lt (mem_Ioi.mp hst')]
      exact (htime.congr_of_eventuallyEq hev.symm).hasDerivWithinAt

/-- The smooth positive conjugate heat density
$v(a, t) = G(1 - t, a) = (4\pi(1 - t))^{-1/2} \exp(-a^2 / (4(1 - t)))$ on
`euclideanOneMetricFlowPair`. -/
def euclideanOneNegConjHeatDensity (y : euclideanOneMetricFlowPair.X.X) : ℝ :=
  gaussianHeatKernel1D (1 - y.time) y.coord

/-- Concrete $1$-dimensional `RegularSpacetimePairData` for our genuine positive-dimensional
($n = 1$) static Euclidean Gaussian metric flow pair `euclideanOneMetricFlowPair`. -/
abbrev euclideanOneSpacetimePairData :
    RegularSpacetimePairData euclideanOneMetricFlowPair 1 where
  toRegularSpacetimeData := euclideanOneSpacetimeData
  conjHeatDensity := euclideanOneNegConjHeatDensity
  hasConjHeatDensity := by
    refine ⟨fun x _ ht => ?_,
      fun t ht _ => ?_,
      fun t ht => ?_,
      fun x₀ _ t ht => ?_⟩
    · have ht_lt : x.time < 0 := mem_Iio.mp ht
      exact gaussianHeatKernel1D_pos (by linarith) x.coord
    · have hreg : euclideanOneSpacetimeData.regSlice t = univ :=
        eq_univ_of_forall fun y => mem_univ y.1
      rw [hreg, compl_univ, measure_empty]
    · have hreg : euclideanOneSpacetimeData.regSlice t = univ :=
        eq_univ_of_forall fun y => mem_univ y.1
      rw [hreg, Measure.restrict_univ, Measure.restrict_univ]
      let e := (euclideanOneSliceMeasurableEquiv (Iio (0 : ℝ)) t ht).symm
      let τ : ℝ := 1 - t
      have ht_lt : t < 0 := mem_Iio.mp ht
      have hτ : 0 < τ := by dsimp [τ]; linarith
      let v : ℝ≥0 := Real.toNNReal (2 * τ)
      have hv : v ≠ 0 := by
        intro h0
        have hcoe : (v : ℝ) = 0 := by rw [h0, NNReal.coe_zero]
        rw [Real.coe_toNNReal _ (by positivity)] at hcoe
        linarith
      ext S hS
      change ((gaussianReal 0 v).map e) S =
        (((volume : Measure ℝ).map e).withDensity
          (fun y : EuclideanOneSlice (Iio (0 : ℝ)) t =>
            ENNReal.ofReal (euclideanOneNegConjHeatDensity y.1))) S
      rw [Measure.map_apply e.measurable hS,
        withDensity_apply _ hS,
        Measure.restrict_map e.measurable hS,
        e.measurableEmbedding.lintegral_map]
      rw [gaussianReal_of_var_ne_zero 0 hv,
        withDensity_apply _ (e.measurable hS)]
      refine lintegral_congr fun a => ?_
      rw [gaussianPDF_def]
      dsimp only [v]
      rw [gaussianPDFReal_eq_gaussianHeatKernel1D hτ 0 a, sub_zero]
      congr 2
    · have ht_mem : t ∈ Iio (0 : ℝ) := ht.1
      have ht_lt : t < 0 := mem_Iio.mp ht_mem
      have hτ : 0 < 1 - t := by linarith
      let F_t : ℝ → ℝ := gaussianHeatKernel1D (1 - t)
      have hF_eq :
          (fun p : ℝ =>
            euclideanOneNegConjHeatDensity
              ((euclideanOneRegularPointChart x₀).phi p t)) = F_t := by
        ext p
        dsimp [euclideanOneRegularPointChart, euclideanOneNegConjHeatDensity, F_t]
        rw [euclideanOneNegChartPhi_of_mem p ht_mem]
      have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F_t :=
        contDiff_gaussianHeatKernel1D_space (1 - t)
      refine ⟨?_, fun p => ?_⟩
      · change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ =>
            euclideanOneNegConjHeatDensity
              ((euclideanOneRegularPointChart x₀).phi p t))
        rw [hF_eq]
        exact contMDiff_iff_contDiff.mpr hF_smooth
      · change HasDerivWithinAt
          (fun s : ℝ =>
            euclideanOneNegConjHeatDensity
              ((euclideanOneRegularPointChart x₀).phi p s))
          (-laplacianAt (I := 𝓘(ℝ, ℝ)) (flowG (I := 𝓘(ℝ, ℝ)) euclideanOneRealSpaceTimeModel.S) t
              (fun q : ℝ =>
                euclideanOneNegConjHeatDensity
                  ((euclideanOneRegularPointChart x₀).phi q t)) p +
            euclideanOneRealSpaceTimeModel.S.scalar t p *
              euclideanOneNegConjHeatDensity
                ((euclideanOneRegularPointChart x₀).phi p t))
          (Iio (0 : ℝ) ∩ Iio (0 : ℝ)) t
        rw [euclideanOneRealSpaceTimeModel_scalar_zero, zero_mul, add_zero, hF_eq,
          euclideanOneRealSpaceTimeModel_laplacianAt_eq t
            ((hF_smooth.contDiffAt).of_le (by norm_num))]
        have htime :
            HasDerivAt
              (fun s : ℝ => gaussianHeatKernel1D (1 - s) p)
              (-deriv (deriv (gaussianHeatKernel1D (1 - t))) p) t := by
          have h1 := (hasDerivAt_gaussianHeatKernel1D_eq_deriv_deriv hτ p).comp t
            ((hasDerivAt_id' t).const_sub 1)
          exact h1.congr_deriv (by ring)
        have hev :
            (fun s : ℝ => gaussianHeatKernel1D (1 - s) p) =ᶠ[𝓝 t]
              (fun s : ℝ =>
                euclideanOneNegConjHeatDensity
                  ((euclideanOneRegularPointChart x₀).phi p s)) := by
          filter_upwards [isOpen_Iio.mem_nhds ht_mem] with s hs
          dsimp [euclideanOneRegularPointChart, euclideanOneNegConjHeatDensity]
          rw [euclideanOneNegChartPhi_of_mem p hs]
        exact (htime.congr_of_eventuallyEq hev.symm).hasDerivWithinAt

/-- For any metric flow pair $P$ with $P.X.I = P.I$, the constant sequence $P_i = P$ satisfies
`FConvergesOnCompactIntervalsWithin` over any $J \subseteq P.I$ within
`SeqPairCorrespondence.reflOver P`. -/
theorem fConvergesOnCompactIntervalsWithin_const_of_subset
    (P : MetricFlowPair.{u}) (hP : P.X.I = P.I) {J : Set ℝ} (hJ : J ⊆ P.I) :
    FConvergesOnCompactIntervalsWithin
      (fun _ : ℕ => P) P (SeqPairCorrespondence.reflOver P) J where
  measure_diff_I'' := fun a b _ hsub => by
    have hinter : (SeqPairCorrespondence.reflOver P).I'' ∩ Icc a b = Icc a b :=
      inter_eq_right.mpr hsub
    rw [hinter, Set.sdiff_self, measure_empty]
  defined_lim := fun a b _ _ => by
    have hsub : J ∩ Icc a b ⊆ P.X.I := fun _ ht => hP.symm ▸ hJ ht.1
    exact ⟨hsub, hsub⟩
  eventually_defined := fun a b _ _ =>
    Eventually.of_forall fun _ => by
      have hsub : J ∩ Icc a b ⊆ P.X.I := fun _ ht => hP.symm ▸ hJ ht.1
      exact ⟨hsub, hsub⟩
  tendsto_distFWithin_compact := fun a b _ _ => by
    let C := SeqPairCorrespondence.reflOver P
    let C_sub := C.restrictTime (C.I'' ∩ Icc a b) inter_subset_left
    have hzero : ∀ i : ℕ,
        distFWithin (withTopFamily (fun _ : ℕ => P) P)
          C_sub (J ∩ Icc a b) (i : WithTop ℕ) ⊤ = 0 := by
      intro i
      apply le_antisymm _ zero_le
      refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
      let r : ℝ := (min c 1).toReal
      have hr_pos : 0 < r :=
        ENNReal.toReal_pos (lt_min hc zero_lt_one).ne'
          (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right c 1))
      have hsub_C : C_sub.I'' \ ∅ ⊆ C_sub.I'' := sdiff_subset
      have hsub_X : C_sub.I'' \ ∅ ⊆ P.X.I := fun t ht => by
        rw [hP]
        exact (hsub_C ht).1
      have hbound : IsDistFWithinBound
          (withTopFamily (fun _ : ℕ => P) P)
          C_sub (J ∩ Icc a b) (i : WithTop ℕ) ⊤ r := by
        refine ⟨hr_pos, ∅, MeasurableSet.empty, empty_subset _, ?_,
          fun t ht => ⟨hsub_X ht, hsub_C ht⟩,
          fun t ht => ⟨hsub_X ht, hsub_C ht⟩,
          by rw [measure_empty]; exact zero_le, ?_⟩
        · intro t ht
          exact ⟨⟨hJ ht.1, ht.2⟩, notMem_empty t⟩
        · refine ⟨fun t ht => diagCoupling (P.mu t (hsub_X ht)),
            fun t ht => isCoupling_diagCoupling (P.mu t (hsub_X ht)),
            fun s t hs ht hst => ?_⟩
          have hzero_ae :
              (fun p : P.X.Slice t × P.X.Slice t =>
                wassersteinOne
                  (C_sub.pushNu (i : WithTop ℕ) p.1.1 s
                    ⟨hsub_X hs, hsub_C hs⟩ (hst.trans_eq p.1.2.symm))
                  (C_sub.pushNu ⊤ p.2.1 s
                    ⟨hsub_X hs, hsub_C hs⟩ (hst.trans_eq p.2.2.symm))) =ᵐ[
                (diagCoupling (P.mu t (hsub_X ht)) : Measure (P.X.Slice t × P.X.Slice t))]
                (fun _ => 0) := by
            rw [eventuallyEq_iff_exists_mem]
            refine ⟨diagonal (P.X.Slice t), ?_, fun p hp => ?_⟩
            · rw [mem_ae_iff]
              exact diagCoupling_compl_diagonal_eq_zero (P.mu t (hsub_X ht))
            · change p.1 = p.2 at hp
              rcases p with ⟨x₁, x₂⟩
              dsimp only at hp
              subst hp
              exact wassersteinOne_self _
          change (∫⁻ p : P.X.Slice t × P.X.Slice t,
            wassersteinOne
              (C_sub.pushNu (i : WithTop ℕ) p.1.1 s
                ⟨hsub_X hs, hsub_C hs⟩ (hst.trans_eq p.1.2.symm))
              (C_sub.pushNu ⊤ p.2.1 s
                ⟨hsub_X hs, hsub_C hs⟩ (hst.trans_eq p.2.2.symm))
            ∂(diagCoupling (P.mu t (hsub_X ht)) : Measure _)) ≤ ENNReal.ofReal r
          rw [lintegral_congr_ae hzero_ae, lintegral_const, zero_mul]
          exact zero_le
      calc distFWithin (withTopFamily (fun _ : ℕ => P) P)
            C_sub (J ∩ Icc a b) (i : WithTop ℕ) ⊤
          ≤ ENNReal.ofReal r := iInf₂_le r hbound
        _ = min c 1 :=
            ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right c 1))
        _ ≤ c := min_le_left c 1
    exact (tendsto_congr hzero).mpr tendsto_const_nhds

/-- For any metric flow pair $P$ with $P.X.I = P.I$, the constant sequence $P_i = P$ satisfies
`FConvergesOnCompactIntervalsWithin` over $J = \emptyset$ within
`SeqPairCorrespondence.reflOver P`. -/
theorem fConvergesOnCompactIntervalsWithin_const_empty
    (P : MetricFlowPair.{u}) (hP : P.X.I = P.I) :
    FConvergesOnCompactIntervalsWithin
      (fun _ : ℕ => P) P (SeqPairCorrespondence.reflOver P) ∅ :=
  fConvergesOnCompactIntervalsWithin_const_of_subset P hP (empty_subset _)

/-- **Standing hypotheses of Section 9.4 (`BamCompactSec9_4Hypotheses 1`) for the constant
sequence of genuine $1$-dimensional static Euclidean Gaussian metric flow pairs
$P_i = \mathrm{euclideanOneMetricFlowPair}$**. -/
theorem bamCompactSec9_4Hypotheses_euclideanOne :
    BamCompactSec9_4Hypotheses 1
      (fun _ : ℕ => euclideanOneMetricFlowPair)
      euclideanOneMetricFlowPair
      (SeqPairCorrespondence.reflOver euclideanOneMetricFlowPair) ∅
      (fun _ : ℕ => euclideanOneSpacetimePairData)
      euclideanOneSpacetimePairData where
  fullyDefined_seq := fun _ => rfl
  fullyDefined_lim := rfl
  leftOpen_seq := fun _ =>
    ⟨ordConnected_Iio, fun t ht => ⟨t - 1, by change t - 1 < 0; linarith [mem_Iio.mp ht],
      by linarith⟩⟩
  leftOpen_lim :=
    ⟨ordConnected_Iio, fun t ht => ⟨t - 1, by change t - 1 < 0; linarith [mem_Iio.mp ht],
      by linarith⟩⟩
  almostAlwaysIntrinsic_seq := fun _ =>
    euclideanOne_isAlmostAlwaysIntrinsic (Iio (0 : ℝ))
  uniform_hConcentrated :=
    ⟨hnConcentrationConst 1, by rw [hnConcentrationConst_one]; norm_num,
      fun _ => euclideanOne_isHConcentrated (Iio (0 : ℝ)),
      euclideanOne_isHConcentrated (Iio (0 : ℝ))⟩
  fConverges :=
    fConvergesOnCompactIntervalsWithin_const_empty euclideanOneMetricFlowPair rfl
  at_tmax := fun t_max hmax => by
    exfalso
    have ht_lt : t_max < 0 := mem_Iio.mp hmax.1
    have hhalf_mem : t_max / 2 ∈ Iio (0 : ℝ) := by change t_max / 2 < 0; linarith
    have hle : t_max / 2 ≤ t_max := hmax.2 hhalf_mem
    linarith
  regSet_seq_eq := fun _ => euclideanOne_regularPartOfDim_one.symm
  regSet_lim_eq := euclideanOne_regularPartOfDim_one.symm

/-- Every point $x \in \mathrm{euclideanOneMetricFlowPair}.X.X$ has an unscathed parabolic ball of
radius $r = 1$ with $|\mathrm{Rm}| = 0 \le 1$ and exact 1D ball volume
$|B(x, 1)| = \mathrm{volume}(\mathrm{Metric.ball}\,x.\mathrm{coord}\,1) = 2 > 0$. -/
theorem euclideanOne_isUnscathedParabolicBall_one
    (x : euclideanOneMetricFlowPair.X.X) :
    euclideanOneSpacetimeData.IsUnscathedParabolicBall x 1 ∧
    (∀ y ∈ euclideanOneSpacetimeData.parabolicBall x 1,
      euclideanOneSpacetimeData.rmNorm y ≤ (1 : ℝ) ^ (-2 : ℤ)) ∧
    ENNReal.ofReal 2 ≤ euclideanOneSpacetimeData.ballVolume x 1 := by
  refine ⟨⟨zero_lt_one, by norm_num, by norm_num, mem_univ x,
    fun z _ => ⟨mem_univ z.1, fun t ht => ht.1⟩⟩,
    fun _ _ => by change (0 : ℝ) ≤ (1 : ℝ) ^ (-2 : ℤ); norm_num, ?_⟩
  unfold RegularSpacetimeData.ballVolume
  let t := x.time
  have ht : t ∈ Iio (0 : ℝ) := x.time_mem
  let e := (euclideanOneSliceMeasurableEquiv (Iio (0 : ℝ)) t ht).symm
  change ENNReal.ofReal 2 ≤
    ((volume : Measure ℝ).map e) (Metric.ball (⟨x, rfl⟩ : EuclideanOneSlice (Iio (0 : ℝ)) t) 1)
  rw [Measure.map_apply e.measurable Metric.isOpen_ball.measurableSet]
  have hpre :
      e ⁻¹' Metric.ball (⟨x, rfl⟩ : EuclideanOneSlice (Iio (0 : ℝ)) t) 1 =
        Metric.ball x.coord 1 := by
    ext a
    simp only [mem_preimage, Metric.mem_ball]
    rfl
  rw [hpre, Real.volume_ball]
  norm_num

/-- **Genuine positive-dimensional ($n = 1$) non-vacuity of $\mathcal{R}^* =
\mathrm{smoothConvergenceSet}$**:
for the constant sequence $P_i = \mathrm{euclideanOneMetricFlowPair}$,
`smoothConvergenceSet` equals `univ`. -/
theorem smoothConvergenceSet_euclideanOne_eq_univ :
    smoothConvergenceSet (n := 1)
      (SeqPairCorrespondence.reflOver euclideanOneMetricFlowPair) ∅
      (fun _ : ℕ => euclideanOneSpacetimePairData)
      euclideanOneSpacetimePairData = univ := by
  ext x_lim
  simp only [smoothConvergenceSet, mem_ofPred_eq, mem_univ, iff_true]
  obtain ⟨hunsc, hrm, hvol⟩ := euclideanOne_isUnscathedParabolicBall_one x_lim
  refine ⟨1, fun _ => x_lim, zero_lt_one,
    pointConvergesWithin_pairReflOver euclideanOneMetricFlowPair x_lim,
    Eventually.of_forall fun _ => ⟨mem_univ x_lim, hunsc, hrm⟩,
    ⟨2, by norm_num, Eventually.of_forall fun _ => hvol⟩,
    fun hmax => False.elim ?_⟩
  have ht_lt : x_lim.time < 0 := mem_Iio.mp hmax.1
  have hhalf_mem : x_lim.time / 2 ∈ Iio (0 : ℝ) := by change x_lim.time / 2 < 0; linarith
  have hle : x_lim.time / 2 ≤ x_lim.time := hmax.2 hhalf_mem
  linarith

/-- Concrete basepoint $(0, -1) \in \mathrm{euclideanOneMetricFlowPair}.X.X$. -/
def euclideanOneBasePoint : euclideanOneMetricFlowPair.X.X :=
  ⟨0, -1, by change (-1 : ℝ) < 0; norm_num⟩

/-- `smoothConvergenceSet` for the constant $1$-dimensional Euclidean Gaussian sequence
$P_i = \mathrm{euclideanOneMetricFlowPair}$ is nonempty ($\mathcal{R}^* = \mathrm{univ} \neq
\emptyset$). -/
theorem smoothConvergenceSet_euclideanOne_nonempty :
    (smoothConvergenceSet (n := 1)
      (SeqPairCorrespondence.reflOver euclideanOneMetricFlowPair) ∅
      (fun _ : ℕ => euclideanOneSpacetimePairData)
      euclideanOneSpacetimePairData).Nonempty := by
  rw [smoothConvergenceSet_euclideanOne_eq_univ]
  exact ⟨euclideanOneBasePoint, mem_univ _⟩

@[simp]
theorem mapDerivNorm_self
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℕ) (f : E → F) (x : E) :
    CheegerGromovCompactness.mapDerivNorm r f f x = 0 := by
  unfold CheegerGromovCompactness.mapDerivNorm
  have hzero : (fun z : E => f z - f z) = fun _ : E => (0 : F) := by
    ext z
    exact sub_self (f z)
  rw [hzero, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]

/-- For the constant sequence $P_i = \mathrm{euclideanOneMetricFlowPair}$ with
$U_i = \mathrm{univ}$, $\psi_i = \mathrm{id}$, $\psi_i^{-1} = \mathrm{id}$, and
$\varepsilon_i > 0$, `IsChartSmoothCloseAt` holds at every $i \in \mathbb{N}$
(all three $C^{[\varepsilon_i^{-1}]}$ difference norms in Theorem 9.31(a) vanish identically!). -/
theorem isChartSmoothCloseAt_euclideanOne_id
    (eps_i : ℝ) (heps : 0 < eps_i) :
    IsChartSmoothCloseAt
      euclideanOneSpacetimePairData
      euclideanOneSpacetimePairData
      univ _root_.id _root_.id eps_i := by
  intro x _
  simp only [id_eq]
  refine ⟨mem_univ x, x, rfl, mem_univ x, fun t ht => ?_⟩
  let C_lim := euclideanOneSpacetimePairData.chartAt x (mem_univ x)
  have hcoord_id :
      (fun p : ℝ => (C_lim.phiInv (C_lim.phi p t)).1) = _root_.id := by
    ext p
    exact euclideanOneNegChartPhi_coord p t
  have hVfwd : C_lim.forwardOverlap C_lim univ _root_.id t = univ := by
    ext p
    constructor
    · intro _
      exact mem_univ p
    · intro _
      exact ⟨by simp, C_lim.phi_mem_U p ht.1⟩
  have hVinv : C_lim.inverseOverlap C_lim univ _root_.id _root_.id t = univ := by
    ext q
    constructor
    · intro _
      exact mem_univ q
    · intro _
      exact ⟨by simp, C_lim.phi_mem_U q ht.1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, fun p _ => ⟨?_, fun r _ => ⟨?_, ?_, ?_⟩⟩⟩
  · rw [hVfwd]
    exact isOpen_univ
  · rw [hVinv]
    exact isOpen_univ
  · change ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ => (C_lim.phiInv (C_lim.phi p t)).1)
      (C_lim.forwardOverlap C_lim univ _root_.id t)
    rw [hVfwd, hcoord_id]
    exact contMDiff_id.contMDiffOn
  · change ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ => (C_lim.phiInv (C_lim.phi q t)).1)
      (C_lim.inverseOverlap C_lim univ _root_.id _root_.id t)
    rw [hVinv, hcoord_id]
    exact contMDiff_id.contMDiffOn
  · have hzero :
        (fun p : ℝ =>
          euclideanOneSpacetimePairData.conjHeatDensity (C_lim.phi p t) -
            euclideanOneSpacetimePairData.conjHeatDensity (C_lim.phi p t)) =
        fun _ => 0 := by
      ext p; ring
    change ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ =>
        euclideanOneSpacetimePairData.conjHeatDensity (C_lim.phi p t) -
          euclideanOneSpacetimePairData.conjHeatDensity (C_lim.phi p t))
      (C_lim.forwardOverlap C_lim univ _root_.id t)
    rw [hzero]
    exact contMDiff_const.contMDiffOn
  · refine Filter.mem_of_superset self_mem_nhdsWithin ?_
    intro s hs
    exact ⟨hs, by simp, by simp⟩
  · change CheegerGromovCompactness.mapDerivNorm r
      (fun z : ℝ =>
        euclideanOneSpacetimePairData.conjHeatDensity
          (C_lim.phi ((extChartAt C_lim.model.I p).symm z) t))
      (fun z : ℝ =>
        euclideanOneSpacetimePairData.conjHeatDensity
          (C_lim.phi ((extChartAt C_lim.model.I p).symm z) t))
      ((extChartAt C_lim.model.I p) p) ≤ eps_i
    rw [mapDerivNorm_self]
    exact heps.le
  · have hconst :
        (fun z : ℝ =>
          let e := extChartAt C_lim.model.I p
          let p' := e.symm z
          let q' := (C_lim.phiInv (C_lim.phi p' t)).1
          derivWithin (fun s : ℝ =>
            e (C_lim.phiInv (C_lim.phi q' s)).1)
            C_lim.model.D.carrier t) =
        fun _ : ℝ => (0 : ℝ) := by
      ext z
      dsimp only
      have hfun :
          (fun s : ℝ =>
            (extChartAt C_lim.model.I p)
              (C_lim.phiInv
                (C_lim.phi
                  ((C_lim.phiInv (C_lim.phi ((extChartAt C_lim.model.I p).symm z) t)).1) s)).1) =
          fun _ : ℝ =>
            (extChartAt C_lim.model.I p)
              ((C_lim.phiInv (C_lim.phi ((extChartAt C_lim.model.I p).symm z) t)).1) := by
        ext s
        dsimp [C_lim]
        rw [euclideanOneNegChartPhi_coord]
      rw [hfun]
      simp
    change CheegerGromovCompactness.mapDerivNorm r
      (fun z : ℝ =>
        let e := extChartAt C_lim.model.I p
        let p' := e.symm z
        let q' := (C_lim.phiInv (C_lim.phi p' t)).1
        derivWithin (fun s : ℝ =>
          e (C_lim.phiInv (C_lim.phi q' s)).1)
          C_lim.model.D.carrier t)
      (fun _ : ℝ => (0 : ℝ))
      ((extChartAt C_lim.model.I p) p) ≤ eps_i
    rw [hconst, mapDerivNorm_self]
    exact heps.le
  · have hpsi : (fun z' : ℝ =>
        (C_lim.phiInv (C_lim.phi ((extChartAt C_lim.model.I p).symm z') t)).1) =
        fun z' : ℝ => (extChartAt C_lim.model.I p).symm z' := by
      funext z'
      dsimp [C_lim, euclideanOneSpacetimePairData, euclideanOneSpacetimeData,
        euclideanOneRegularPointChart, euclideanOneNegChartPhi]
      split_ifs <;> rfl
    have hmetric_eq :
        (fun z : ℝ =>
          DifferentialGeometry.Geometry.pullbackMetricCoefficients
            (C_lim.model.S.base.metric t)
            (fun z' : ℝ =>
              (C_lim.phiInv (C_lim.phi ((extChartAt C_lim.model.I p).symm z') t)).1) z) =
        (fun z : ℝ =>
          DifferentialGeometry.Geometry.pullbackMetricCoefficients
            (C_lim.model.S.base.metric t)
            (fun z' : ℝ => (extChartAt C_lim.model.I p).symm z') z) := by
      rw [hpsi]
    change CheegerGromovCompactness.mapDerivNorm r
      (fun z : ℝ =>
        DifferentialGeometry.Geometry.pullbackMetricCoefficients
          (C_lim.model.S.base.metric t)
          (fun z' : ℝ =>
            (C_lim.phiInv (C_lim.phi ((extChartAt C_lim.model.I p).symm z') t)).1) z)
      (fun z : ℝ =>
        DifferentialGeometry.Geometry.pullbackMetricCoefficients
          (C_lim.model.S.base.metric t)
          (fun z' : ℝ => (extChartAt C_lim.model.I p).symm z') z)
      ((extChartAt C_lim.model.I p) p) ≤ eps_i
    rw [hmetric_eq, mapDerivNorm_self]
    exact heps.le

/-!
### 2C. Nonzero metric-tensor perturbation and separation for Black Box 1

The identity witness `isChartSmoothCloseAt_euclideanOne_id` has zero metric error.  The
following results test the repaired tensor-norm clause on a genuinely nonzero perturbation:
the spatial scaling diffeomorphism `x ↦ λ x` of the `n = 1` Euclidean Gaussian flow has
`ψ^* g = λ^2 g`, so the metric error is proportional to `|λ^2 - 1|`.  For `λ` close to `1` the
chart metric-tensor clause `IsChartMetricTensorCloseAt` holds with tolerance `2`, while for
`λ = 2` it fails with tolerance `1`; hence the full `IsChartSmoothCloseAt` also fails.
-/

/-- Spatial scaling `(a, t) ↦ (λ a, t)` of the one-dimensional Euclidean Gaussian flow. -/
def euclideanOneScalePoint (lam : ℝ) (x : EuclideanOnePoint (Iio (0 : ℝ))) :
    EuclideanOnePoint (Iio (0 : ℝ)) :=
  ⟨lam * x.coord, x.time, x.time_mem⟩

@[simp]
theorem euclideanOneScalePoint_coord (lam : ℝ) (x : EuclideanOnePoint (Iio (0 : ℝ))) :
    (euclideanOneScalePoint lam x).coord = lam * x.coord := rfl

/-- `mapDerivNorm 0 f g x = ‖f x - g x‖`. -/
theorem mapDerivNorm_zero_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f g : E → F) (x : E) :
    CheegerGromovCompactness.mapDerivNorm 0 f g x = ‖f x - g x‖ := by
  simp [CheegerGromovCompactness.mapDerivNorm]

/-- Pointwise bound `‖(g_z)(v,w)‖ ≤ ‖v‖ ‖w‖` for the Euclidean metric on `ℝ`. -/
theorem norm_euclideanMetric_inner_apply_le (z : ℝ)
    (v w : TangentSpace 𝓘(ℝ, ℝ) z) :
    ‖(euclideanMetric (E := ℝ)).inner z v w‖ ≤ ‖v‖ * ‖w‖ := by
  let T := tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ)) z
  change ‖(innerSL ℝ (E := ℝ)) (T v) (T w)‖ ≤ ‖v‖ * ‖w‖
  rw [innerSL_apply_apply, RCLike.inner_apply]
  rw [starRingEnd_apply, star_trivial, Real.norm_eq_abs, abs_mul]
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact le_of_eq (mul_comm _ _)

/-- The coordinate identity metric on `ℝ` has operator norm at most `1` on `(0,2)`-tensors. -/
theorem norm_pullbackMetricCoefficients_id_euclideanOne_le_one (z : ℝ) :
    ‖(pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
      ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro v
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro w
  let T := tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ)) z
  rw [pullbackMetricCoefficients_apply]
  change ‖(euclideanMetric (E := ℝ)).inner z
      ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id z) (T.symm v))
      ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id z) (T.symm w))‖ ≤ 1 * ‖v‖ * ‖w‖
  rw [mfderiv_id]
  change ‖(euclideanMetric (E := ℝ)).inner z (T.symm v) (T.symm w)‖ ≤
    1 * ‖v‖ * ‖w‖
  calc ‖(euclideanMetric (E := ℝ)).inner z (T.symm v) (T.symm w)‖
      ≤ ‖T.symm v‖ * ‖T.symm w‖ := norm_euclideanMetric_inner_apply_le z _ _
    _ = 1 * ‖v‖ * ‖w‖ := by
      have hv : T (T.symm v) = v := T.apply_symm_apply v
      have hw : T (T.symm w) = w := T.apply_symm_apply w
      change ‖T (T.symm v)‖ * ‖T (T.symm w)‖ = 1 * ‖v‖ * ‖w‖
      rw [hv, hw, Real.norm_eq_abs, Real.norm_eq_abs]
      ring

/-- Exact coordinate pullback of the Euclidean metric under `z ↦ λ z`. -/
theorem pullbackMetricCoefficients_euclideanOne_scale (lam z : ℝ) :
    (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) (fun z' : ℝ => lam * z') z :
      ℝ →L[ℝ] ℝ →L[ℝ] ℝ) =
      lam ^ 2 • ((euclideanMetric (E := ℝ)).inner z : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  let T := tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ)) z
  change (euclideanMetric (E := ℝ)).inner (lam * z)
      (((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun z' : ℝ => lam * z') z) (T.symm v)))
      (((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun z' : ℝ => lam * z') z) (T.symm w))) =
    (lam ^ 2 • ((euclideanMetric (E := ℝ)).inner z : ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
      (T.symm v) (T.symm w)
  rw [mfderiv_eq_fderiv, fderiv_const_mul (by fun_prop)]
  simp only [fderiv_fun_id, ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.comp_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  change inner ℝ (lam * v) (lam * w) =
    lam ^ 2 * ((euclideanMetric (E := ℝ)).inner z (T.symm v) (T.symm w))
  rw [euclideanMetric_inner]
  change inner ℝ (lam * v) (lam * w) = lam ^ 2 * inner ℝ v w
  rw [RCLike.inner_apply, RCLike.inner_apply]
  simp only [starRingEnd_apply, star_trivial]
  ring

/-- The coordinate identity metric equals the Euclidean metric tensor. -/
theorem hid_euclideanOne (z : ℝ) :
    (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
      ℝ →L[ℝ] ℝ →L[ℝ] ℝ) =
      ((euclideanMetric (E := ℝ)).inner z : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) := by
  have h := pullbackMetricCoefficients_euclideanOne_scale 1 z
  have hf : (fun z' : ℝ => 1 * z') = _root_.id := by funext z'; simp
  rw [hf] at h
  simpa using h

/-- Coordinate pullback under `z ↦ λ z`, expressed relative to the identity pullback. -/
theorem pullbackMetricCoefficients_euclideanOne_scale' (lam z : ℝ) :
    (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) (fun z' : ℝ => lam * z') z :
      ℝ →L[ℝ] ℝ →L[ℝ] ℝ) =
      lam ^ 2 • (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ) := by
  rw [pullbackMetricCoefficients_euclideanOne_scale, ← hid_euclideanOne]
  rfl

/-- Norm of the metric difference under the scaling `z ↦ λ z`, bounded by `|λ^2 - 1|`. -/
theorem norm_pullbackMetricCoefficients_euclideanOne_scale_sub (lam z : ℝ) :
    ‖(pullbackMetricCoefficients (euclideanMetric (E := ℝ)) (fun z' : ℝ => lam * z') z :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ) -
      (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ |lam ^ 2 - 1| := by
  rw [pullbackMetricCoefficients_euclideanOne_scale']
  have hsub : lam ^ 2 • (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
      ℝ →L[ℝ] ℝ →L[ℝ] ℝ) -
      (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ) =
      (lam ^ 2 - 1) • (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ) := by
    module
  rw [hsub]
  have hsmul : ‖(lam ^ 2 - 1) • (pullbackMetricCoefficients (euclideanMetric (E := ℝ))
      _root_.id z : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖
      ≤ |lam ^ 2 - 1| * ‖(pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ := by
    calc ‖(lam ^ 2 - 1) • (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
          ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖
        ≤ ‖lam ^ 2 - 1‖ * ‖(pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
            ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ :=
          ContinuousLinearMap.opNorm_smul_le (lam ^ 2 - 1)
            (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
              ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
      _ = |lam ^ 2 - 1| * ‖(pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
            ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ := by rw [Real.norm_eq_abs]
  calc ‖(lam ^ 2 - 1) • (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖
      ≤ |lam ^ 2 - 1| * ‖(pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
          ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ := hsmul
    _ ≤ |lam ^ 2 - 1| * 1 := by
        gcongr
        exact norm_pullbackMetricCoefficients_id_euclideanOne_le_one z
    _ = |lam ^ 2 - 1| := by ring

/-- Evaluation of the identity coordinate metric on the unit coordinate pair. -/
theorem pullback_id_apply_one_one (z : ℝ) :
    (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
      ℝ →L[ℝ] ℝ →L[ℝ] ℝ) 1 1 = 1 := by
  let T := tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ)) z
  rw [pullbackMetricCoefficients_apply]
  change (euclideanMetric (E := ℝ)).inner z
    ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id z) (T.symm 1))
    ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id z) (T.symm 1)) = 1
  rw [mfderiv_id]
  change (euclideanMetric (E := ℝ)).inner z (T.symm 1) (T.symm 1) = 1
  rw [euclideanMetric_inner]
  change inner ℝ (T (T.symm 1)) (T (T.symm 1)) = 1
  rw [T.apply_symm_apply, RCLike.inner_apply]
  simp

/-- Lower bound for the metric difference under `z ↦ λ z`: its operator norm is at least
`|λ^2 - 1|` (evaluation on the unit coordinate pair). -/
theorem le_norm_pullbackMetricCoefficients_euclideanOne_scale_sub (lam z : ℝ) :
    |lam ^ 2 - 1| ≤
      ‖(pullbackMetricCoefficients (euclideanMetric (E := ℝ)) (fun z' : ℝ => lam * z') z :
          ℝ →L[ℝ] ℝ →L[ℝ] ℝ) -
        (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
          ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ := by
  rw [pullbackMetricCoefficients_euclideanOne_scale']
  have hsub : lam ^ 2 • (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
      ℝ →L[ℝ] ℝ →L[ℝ] ℝ) -
      (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ) =
      (lam ^ 2 - 1) • (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ) := by
    module
  rw [hsub]
  have hval : ((lam ^ 2 - 1) • (pullbackMetricCoefficients (euclideanMetric (E := ℝ))
      _root_.id z : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) 1 1 = lam ^ 2 - 1 := by
    change (lam ^ 2 - 1) *
      ((pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ) 1 1) = lam ^ 2 - 1
    rw [pullback_id_apply_one_one]
    ring
  have hle : ‖((lam ^ 2 - 1) • (pullbackMetricCoefficients (euclideanMetric (E := ℝ))
      _root_.id z : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) 1 1‖ ≤
      ‖(lam ^ 2 - 1) • (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ := by
    calc ‖((lam ^ 2 - 1) • (pullbackMetricCoefficients (euclideanMetric (E := ℝ))
          _root_.id z : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) 1 1‖
        ≤ ‖((lam ^ 2 - 1) • (pullbackMetricCoefficients (euclideanMetric (E := ℝ))
            _root_.id z : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) 1‖ * ‖(1 : ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ 1
      _ ≤ (‖(lam ^ 2 - 1) • (pullbackMetricCoefficients (euclideanMetric (E := ℝ))
            _root_.id z : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * ‖(1 : ℝ)‖) * ‖(1 : ℝ)‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ 1
      _ = ‖(lam ^ 2 - 1) • (pullbackMetricCoefficients (euclideanMetric (E := ℝ))
            _root_.id z : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ := by simp
  rw [hval, Real.norm_eq_abs] at hle
  exact hle

theorem gaussianHeatKernel1D_le_one {τ : ℝ} (hτ : 1 ≤ τ) (z : ℝ) :
    gaussianHeatKernel1D τ z ≤ 1 := by
  unfold gaussianHeatKernel1D
  have hpi : 1 ≤ 4 * Real.pi := by nlinarith [Real.pi_gt_three]
  have hbase : 1 ≤ 4 * Real.pi * τ := one_le_mul_of_one_le_of_one_le hpi hτ
  have hpow : (4 * Real.pi * τ) ^ (-(1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num)
  have hexp : Real.exp (-z ^ 2 / (4 * τ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hz : 0 ≤ z ^ 2 := sq_nonneg z
    have ht : 0 ≤ 4 * τ := by linarith
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) ht
  calc (4 * Real.pi * τ) ^ (-(1 : ℝ) / 2) * Real.exp (-z ^ 2 / (4 * τ))
      ≤ 1 * 1 := by gcongr
    _ = 1 := by ring

theorem abs_gaussianHeatKernel1D_sub_le_one {τ : ℝ} (hτ : 1 ≤ τ) (z w : ℝ) :
    |gaussianHeatKernel1D τ z - gaussianHeatKernel1D τ w| ≤ 1 := by
  have hτpos : 0 < τ := by linarith
  have hz := gaussianHeatKernel1D_pos hτpos z
  have hw := gaussianHeatKernel1D_pos hτpos w
  have hz1 := gaussianHeatKernel1D_le_one hτ z
  have hw1 := gaussianHeatKernel1D_le_one hτ w
  rw [abs_sub_le_iff]
  constructor <;> linarith


/-- **Nonidentity-chart regression**: the chart-coordinate metric difference must use
`pullbackMetricCoefficients (g) (e.symm)`, not `g.inner (e.symm ·)`.  For the nonidentity chart
map `z ↦ 2 z`, the genuine chart pullback at `0` is `4 • g` while the identity pullback is `g`,
so the two are different.  The old second term `g.inner ((fun z => 2 z) 0)` would have been
identified with the identity pullback `g` by `hid_euclideanOne`, and would therefore have
produced a spurious nonzero metric error even for `ψ = id`. -/
theorem pullbackMetricCoefficients_scale_two_ne_id :
    (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) (fun z : ℝ => 2 * z) 0 :
      ℝ →L[ℝ] ℝ →L[ℝ] ℝ) ≠
    (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id 0 :
      ℝ →L[ℝ] ℝ →L[ℝ] ℝ) := by
  intro h
  rw [pullbackMetricCoefficients_euclideanOne_scale' 2 0] at h
  have h1 := congrArg (fun F : ℝ →L[ℝ] ℝ →L[ℝ] ℝ => F 1 1) h
  simp only [smul_apply, smul_eq_mul] at h1
  rw [pullback_id_apply_one_one] at h1
  norm_num at h1

/-- The metric-tensor clause of Black Box 1 holds for a small nonzero scaling perturbation
`ψ(a, t) = (λ a, t)` with `|λ^2 - 1| ≤ 2` and tolerance `ε = 2`.  In particular the repaired
clause accepts a nonzero metric error, unlike the former arbitrary-section-pairing bound. -/
theorem euclideanOneScalePoint_surjective (lam : ℝ) (hlam : lam ≠ 0) :
    Function.Surjective (euclideanOneScalePoint lam) := by
  intro x
  refine ⟨⟨lam⁻¹ * x.coord, x.time, x.time_mem⟩, ?_⟩
  ext <;> simp [euclideanOneScalePoint, hlam]

theorem isChartMetricTensorCloseAt_euclideanOne_scaling
    (lam : ℝ) (hclose : |lam ^ 2 - 1| ≤ 2) :
    IsChartMetricTensorCloseAt euclideanOneSpacetimePairData euclideanOneSpacetimePairData
      univ (euclideanOneScalePoint lam) 2 := by
  intro x _
  refine ⟨mem_univ x, euclideanOneScalePoint lam x, rfl, mem_univ _, ?_⟩
  dsimp only
  intro t ht
  let C_lim := euclideanOneSpacetimePairData.chartAt x (mem_univ x)
  let C_i := euclideanOneSpacetimePairData.chartAt (euclideanOneScalePoint lam x)
    (mem_univ (euclideanOneScalePoint lam x))
  have hU : C_i.U = univ := rfl
  have hV : C_lim.forwardOverlap C_i univ (euclideanOneScalePoint lam) t = univ := by
    ext p
    constructor
    · intro _
      exact mem_univ p
    · intro _
      exact ⟨mem_univ _, by rw [hU]; exact mem_univ _⟩
  refine ⟨?_, ?_⟩
  · rw [hV]
    exact isOpen_univ
  · intro p _ r hr
    have hr0 : r = 0 := by
      have hr_lt : r < 1 := by
        exact_mod_cast (show (r : ℝ) < 1 by linarith [hr])
      omega
    subst r
    have hcoord : (fun p' : ℝ =>
        (C_i.phiInv (euclideanOneScalePoint lam (C_lim.phi p' t))).1) =
        fun p' => lam * p' := by
      funext p'
      dsimp [C_lim, C_i, euclideanOneSpacetimePairData, euclideanOneSpacetimeData,
        euclideanOneRegularPointChart, euclideanOneNegChartPhi, euclideanOneScalePoint]
      split_ifs <;> rfl
    have he_apply : ∀ z : ℝ, (extChartAt C_lim.model.I p).symm z = z := fun z => by
      rw [extChartAt_model_space_eq_id]
      rfl
    have hmetric_C : C_lim.model.S.base.metric t = euclideanMetric (E := ℝ) := by
      dsimp [C_lim, euclideanOneSpacetimePairData, euclideanOneSpacetimeData,
        euclideanOneRegularPointChart, euclideanOneRealSpaceTimeModel]
    have hmetric_C_i : C_i.model.S.base.metric t = euclideanMetric (E := ℝ) := by
      dsimp [C_i, euclideanOneSpacetimePairData, euclideanOneSpacetimeData,
        euclideanOneRegularPointChart, euclideanOneRealSpaceTimeModel]
    have hfun : (fun z : ℝ =>
        (pullbackMetricCoefficients (C_i.model.S.base.metric t)
          (fun z' : ℝ => (C_i.phiInv (euclideanOneScalePoint lam
            (C_lim.phi ((extChartAt C_lim.model.I p).symm z') t))).1) z :
          ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) =
        (fun z : ℝ =>
          (pullbackMetricCoefficients (C_i.model.S.base.metric t)
            (fun z' : ℝ => lam * z') z : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) := by
      funext z
      simp only [hcoord, he_apply]
    have hlim : (fun z : ℝ =>
        (pullbackMetricCoefficients (C_lim.model.S.base.metric t)
          (fun z' : ℝ => (extChartAt C_lim.model.I p).symm z') z :
          ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) =
        (fun z : ℝ =>
          (pullbackMetricCoefficients (C_lim.model.S.base.metric t) _root_.id z :
            ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) := by
      funext z
      simp only [he_apply]
      rfl
    have hep : (extChartAt C_lim.model.I p) p = p := by
      rw [extChartAt_model_space_eq_id]
      rfl
    change CheegerGromovCompactness.mapDerivNorm 0
      (fun z : ℝ =>
        (pullbackMetricCoefficients (C_i.model.S.base.metric t)
          (fun z' : ℝ => (C_i.phiInv (euclideanOneScalePoint lam
            (C_lim.phi ((extChartAt C_lim.model.I p).symm z') t))).1) z :
          ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
      (fun z : ℝ =>
        (pullbackMetricCoefficients (C_lim.model.S.base.metric t)
          (fun z' : ℝ => (extChartAt C_lim.model.I p).symm z') z :
          ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
      ((extChartAt C_lim.model.I p) p) ≤ 2
    rw [hfun, hlim]
    change CheegerGromovCompactness.mapDerivNorm 0
      (fun z : ℝ =>
        (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) (fun z' : ℝ => lam * z') z :
          ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
      (fun z : ℝ =>
        (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
          ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
      ((extChartAt C_lim.model.I p) p) ≤ 2
    rw [mapDerivNorm_zero_eq, hep]
    exact (norm_pullbackMetricCoefficients_euclideanOne_scale_sub lam p).trans hclose

theorem isChartSmoothCloseAt_euclideanOne_scaling
    (lam : ℝ) (hlam : 0 < lam) (hclose : |lam ^ 2 - 1| ≤ 2) :
    IsChartSmoothCloseAt euclideanOneSpacetimePairData euclideanOneSpacetimePairData
      univ (euclideanOneScalePoint lam) (euclideanOneScalePoint lam⁻¹) 2 := by
  intro x _
  obtain ⟨hxR, a, hax, hψx, hmetric_clause⟩ :=
    isChartMetricTensorCloseAt_euclideanOne_scaling lam hclose x (mem_univ x)
  have ha' : a = euclideanOneScalePoint lam x := hax.symm
  subst a
  refine ⟨hxR, euclideanOneScalePoint lam x, rfl, hψx, ?_⟩
  dsimp only
  let C_lim := euclideanOneSpacetimePairData.chartAt x hxR
  let C_i := euclideanOneSpacetimePairData.chartAt (euclideanOneScalePoint lam x) hψx
  intro t ht
  have hcoord : (fun p' : ℝ =>
      (C_i.phiInv (euclideanOneScalePoint lam (C_lim.phi p' t))).1) =
      fun p' => lam * p' := by
    funext p'
    dsimp [C_lim, C_i, euclideanOneSpacetimePairData, euclideanOneSpacetimeData,
      euclideanOneRegularPointChart, euclideanOneNegChartPhi, euclideanOneScalePoint]
    split_ifs <;> rfl
  have hcoord_inv : (fun q : ℝ =>
      (C_lim.phiInv (euclideanOneScalePoint lam⁻¹ (C_i.phi q t))).1) =
      fun q => lam⁻¹ * q := by
    funext q
    dsimp [C_lim, C_i, euclideanOneSpacetimePairData, euclideanOneSpacetimeData,
      euclideanOneRegularPointChart, euclideanOneNegChartPhi, euclideanOneScalePoint]
    split_ifs <;> rfl
  have hUlim : C_lim.U = univ := rfl
  have hUi : C_i.U = univ := rfl
  have hVfwd : C_lim.forwardOverlap C_i univ (euclideanOneScalePoint lam) t = univ := by
    ext p
    constructor
    · intro _
      exact mem_univ p
    · intro _
      exact ⟨mem_univ _, by rw [hUi]; exact mem_univ _⟩
  have hVinv : C_i.inverseOverlap C_lim univ (euclideanOneScalePoint lam)
      (euclideanOneScalePoint lam⁻¹) t = univ := by
    ext q
    constructor
    · intro _
      exact mem_univ q
    · intro _
      refine ⟨?_, ?_⟩
      · obtain ⟨r, hr⟩ :=
          euclideanOneScalePoint_surjective lam hlam.ne' (C_i.phi q t)
        exact ⟨r, mem_univ _, hr⟩
      · rw [hUlim]
        exact mem_univ _
  refine ⟨?_, ?_, ?_, ?_, ?_, fun p hp => ⟨?_, fun r hr => ⟨?_, ?_, ?_⟩⟩⟩
  · rw [hVfwd]
    exact isOpen_univ
  · rw [hVinv]
    exact isOpen_univ
  · rw [hVfwd]
    change ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun p' : ℝ =>
        (C_i.phiInv (euclideanOneScalePoint lam (C_lim.phi p' t))).1) univ
    rw [hcoord]
    exact (contMDiff_iff_contDiff.mpr (contDiff_const.mul contDiff_id)).contMDiffOn
  · rw [hVinv]
    change ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ =>
        (C_lim.phiInv (euclideanOneScalePoint lam⁻¹ (C_i.phi q t))).1) univ
    rw [hcoord_inv]
    exact (contMDiff_iff_contDiff.mpr (contDiff_const.mul contDiff_id)).contMDiffOn
  · rw [hVfwd]
    change ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun p' : ℝ =>
        euclideanOneSpacetimePairData.conjHeatDensity
          (euclideanOneScalePoint lam (C_lim.phi p' t)) -
        euclideanOneSpacetimePairData.conjHeatDensity (C_lim.phi p' t)) univ
    have hd : (fun p' : ℝ =>
        euclideanOneSpacetimePairData.conjHeatDensity
          (euclideanOneScalePoint lam (C_lim.phi p' t)) -
        euclideanOneSpacetimePairData.conjHeatDensity (C_lim.phi p' t)) =
        fun p' => gaussianHeatKernel1D (1 - t) (lam * p') -
          gaussianHeatKernel1D (1 - t) p' := by
      funext p'
      dsimp [C_lim, C_i, euclideanOneSpacetimePairData, euclideanOneSpacetimeData,
        euclideanOneRegularPointChart, euclideanOneNegChartPhi, euclideanOneScalePoint,
        euclideanOneNegConjHeatDensity]
      split_ifs with h
      · rfl
      · exact absurd ht.1 h
    rw [hd]
    exact (contMDiff_iff_contDiff.mpr
      (((contDiff_gaussianHeatKernel1D_space (1 - t)).comp
        (contDiff_const.mul contDiff_id)).sub
        (contDiff_gaussianHeatKernel1D_space (1 - t)))).contMDiffOn
  · refine Filter.mem_of_superset self_mem_nhdsWithin ?_
    intro s hs
    refine ⟨hs, ?_, ?_⟩
    · obtain ⟨r, hr⟩ :=
        euclideanOneScalePoint_surjective lam hlam.ne' (C_i.phi
          ((C_i.phiInv (euclideanOneScalePoint lam (C_lim.phi p t))).1) s)
      exact ⟨r, mem_univ _, hr⟩
    · rw [hUlim]
      exact mem_univ _
  · have hr0 : r = 0 := by
      have hr_lt : r < 1 := by
        exact_mod_cast (show (r : ℝ) < 1 by linarith [hr])
      omega
    subst r
    rw [mapDerivNorm_zero_eq]
    have he_apply : ∀ z : ℝ, (extChartAt C_lim.model.I p).symm z = z := fun z => by
      rw [extChartAt_model_space_eq_id]
      rfl
    have hep : (extChartAt C_lim.model.I p) p = p := by
      rw [extChartAt_model_space_eq_id]
      rfl
    rw [he_apply (extChartAt C_lim.model.I p p), hep]
    have hdval : euclideanOneSpacetimePairData.conjHeatDensity
        (euclideanOneScalePoint lam (C_lim.phi p t)) -
        euclideanOneSpacetimePairData.conjHeatDensity (C_lim.phi p t) =
        gaussianHeatKernel1D (1 - t) (lam * p) -
          gaussianHeatKernel1D (1 - t) p := by
      dsimp [C_lim, C_i, euclideanOneSpacetimePairData, euclideanOneSpacetimeData,
        euclideanOneRegularPointChart, euclideanOneNegChartPhi, euclideanOneScalePoint,
        euclideanOneNegConjHeatDensity]
      split_ifs with h
      · rfl
      · exact absurd ht.1 h
    rw [hdval]
    have hτ : 1 ≤ 1 - t := by linarith [mem_Iio.mp ht.1]
    exact (abs_gaussianHeatKernel1D_sub_le_one hτ (lam * p) p).trans (by norm_num)
  · have hr0 : r = 0 := by
      have hr_lt : r < 1 := by
        exact_mod_cast (show (r : ℝ) < 1 by linarith [hr])
      omega
    subst r
    rw [mapDerivNorm_zero_eq]
    have he_apply : ∀ z : ℝ, (extChartAt C_lim.model.I p).symm z = z := fun z => by
      rw [extChartAt_model_space_eq_id]
      rfl
    have hep : (extChartAt C_lim.model.I p) p = p := by
      rw [extChartAt_model_space_eq_id]
      rfl
    rw [he_apply (extChartAt C_lim.model.I p p), hep]
    have hconst : (fun s : ℝ =>
        (extChartAt C_lim.model.I p)
          (C_lim.phiInv (euclideanOneScalePoint lam⁻¹
            (C_i.phi ((C_i.phiInv (euclideanOneScalePoint lam
              (C_lim.phi p t))).1) s))).1) =
        fun _ => (extChartAt C_lim.model.I p) p := by
      funext s
      dsimp [C_lim, C_i, euclideanOneSpacetimePairData, euclideanOneSpacetimeData,
        euclideanOneRegularPointChart, euclideanOneNegChartPhi, euclideanOneScalePoint]
      split_ifs <;> field_simp [hlam.ne']
    rw [hconst]
    simp
  · exact (hmetric_clause t ht).2 p hp r hr

/-- Corollary: for a genuinely nonzero scaling (`lam ≠ 1`, `lam > 0`) the repaired predicate
holds at tolerance `2` while the chart metric error is strictly positive. -/
theorem isChartSmoothCloseAt_euclideanOne_scaling_nonzero
    (lam : ℝ) (hlam : 0 < lam) (hne : lam ≠ 1) (hclose : |lam ^ 2 - 1| ≤ 2) :
    IsChartSmoothCloseAt euclideanOneSpacetimePairData euclideanOneSpacetimePairData
      univ (euclideanOneScalePoint lam) (euclideanOneScalePoint lam⁻¹) 2 ∧
    0 < CheegerGromovCompactness.mapDerivNorm 0
      (fun z : ℝ =>
        (pullbackMetricCoefficients (euclideanMetric (E := ℝ))
          (fun z' : ℝ => lam * z') z : ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
      (fun z : ℝ =>
        (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
          ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) 0 := by
  refine ⟨isChartSmoothCloseAt_euclideanOne_scaling lam hlam hclose, ?_⟩
  rw [mapDerivNorm_zero_eq]
  have hlow := le_norm_pullbackMetricCoefficients_euclideanOne_scale_sub lam 0
  have hne2 : lam ^ 2 - 1 ≠ 0 := by
    intro hzero
    have hsq : lam ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · exact hne h1
    · nlinarith
  have hpos : 0 < |lam ^ 2 - 1| := abs_pos.mpr hne2
  linarith

/-- Separation lemma (parameterized by the tolerance): for a scaling perturbation with
`|λ^2 - 1| > ε`, the metric-tensor clause fails with tolerance `ε`.  Thus the repaired clause
genuinely rejects perturbations that are too large, while
`isChartMetricTensorCloseAt_euclideanOne_scaling` accepts small nonzero ones. -/
theorem not_isChartMetricTensorCloseAt_euclideanOne_scaling_large_of_eps
    (lam : ℝ) (eps : ℝ) (heps : 0 < eps) (hlarge : eps < |lam ^ 2 - 1|) :
    ¬ IsChartMetricTensorCloseAt euclideanOneSpacetimePairData euclideanOneSpacetimePairData
      univ (euclideanOneScalePoint lam) eps := by
  intro h
  have hx : euclideanOneBasePoint ∈ (univ : Set euclideanOneMetricFlowPair.X.X) := mem_univ _
  obtain ⟨hxR, a, hax, hψx, hclause⟩ := h _ hx
  have ha' : a = euclideanOneScalePoint lam euclideanOneBasePoint := hax.symm
  subst a
  dsimp only at hclause
  let C_lim := euclideanOneSpacetimePairData.chartAt euclideanOneBasePoint hxR
  let C_i := euclideanOneSpacetimePairData.chartAt
    (euclideanOneScalePoint lam euclideanOneBasePoint) hψx
  have ht : (-1 : ℝ) ∈ C_lim.model.D.carrier ∩ C_i.model.D.carrier := by
    constructor <;> · change (-1 : ℝ) < 0; norm_num
  obtain ⟨-, hbounds⟩ := hclause (-1) ht
  have hp0 : (0 : ℝ) ∈ C_lim.forwardOverlap C_i univ (euclideanOneScalePoint lam) (-1) := by
    refine ⟨mem_univ _, ?_⟩
    have hU : C_i.U = univ := rfl
    rw [hU]
    exact mem_univ _
  have hbound := hbounds 0 hp0 0 (by
    have h0 : (0 : ℝ) ≤ eps⁻¹ := by positivity
    simpa using h0)
  have hcoord : (fun p' : ℝ =>
      (C_i.phiInv (euclideanOneScalePoint lam (C_lim.phi p' (-1)))).1) =
      fun p' => lam * p' := by
    funext p'
    dsimp [C_lim, C_i, euclideanOneSpacetimePairData, euclideanOneSpacetimeData,
      euclideanOneRegularPointChart, euclideanOneNegChartPhi, euclideanOneScalePoint]
    split_ifs <;> rfl
  have he_apply : ∀ z : ℝ, (extChartAt C_lim.model.I (0 : ℝ)).symm z = z := fun z => by
    rw [extChartAt_model_space_eq_id]
    rfl
  have hmetric_C : C_lim.model.S.base.metric (-1) = euclideanMetric (E := ℝ) := by
    dsimp [C_lim, euclideanOneSpacetimePairData, euclideanOneSpacetimeData,
      euclideanOneRegularPointChart, euclideanOneRealSpaceTimeModel]
  have hmetric_C_i : C_i.model.S.base.metric (-1) = euclideanMetric (E := ℝ) := by
    dsimp [C_i, euclideanOneSpacetimePairData, euclideanOneSpacetimeData,
      euclideanOneRegularPointChart, euclideanOneRealSpaceTimeModel]
  have hfun : (fun z : ℝ =>
      (pullbackMetricCoefficients (C_i.model.S.base.metric (-1))
        (fun z' : ℝ => (C_i.phiInv (euclideanOneScalePoint lam
          (C_lim.phi ((extChartAt C_lim.model.I (0 : ℝ)).symm z') (-1)))).1) z :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) =
      (fun z : ℝ =>
        (pullbackMetricCoefficients (C_i.model.S.base.metric (-1))
          (fun z' : ℝ => lam * z') z : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) := by
    funext z
    simp only [hcoord, he_apply]
  have hlim : (fun z : ℝ =>
      (pullbackMetricCoefficients (C_lim.model.S.base.metric (-1))
        (fun z' : ℝ => (extChartAt C_lim.model.I (0 : ℝ)).symm z') z :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) =
      (fun z : ℝ =>
        (pullbackMetricCoefficients (C_lim.model.S.base.metric (-1)) _root_.id z :
          ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) := by
    funext z
    simp only [he_apply]
    rfl
  have hep : (extChartAt C_lim.model.I (0 : ℝ)) (0 : ℝ) = 0 := by
    rw [extChartAt_model_space_eq_id]
    rfl
  change CheegerGromovCompactness.mapDerivNorm 0
    (fun z : ℝ =>
      (pullbackMetricCoefficients (C_i.model.S.base.metric (-1))
        (fun z' : ℝ => (C_i.phiInv (euclideanOneScalePoint lam
          (C_lim.phi ((extChartAt C_lim.model.I (0 : ℝ)).symm z') (-1)))).1) z :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
    (fun z : ℝ =>
      (pullbackMetricCoefficients (C_lim.model.S.base.metric (-1))
        (fun z' : ℝ => (extChartAt C_lim.model.I (0 : ℝ)).symm z') z :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
    ((extChartAt C_lim.model.I (0 : ℝ)) (0 : ℝ)) ≤ eps at hbound
  rw [hfun, hlim] at hbound
  change CheegerGromovCompactness.mapDerivNorm 0
    (fun z : ℝ =>
      (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) (fun z' : ℝ => lam * z') z :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
    (fun z : ℝ =>
      (pullbackMetricCoefficients (euclideanMetric (E := ℝ)) _root_.id z :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
    ((extChartAt C_lim.model.I (0 : ℝ)) (0 : ℝ)) ≤ eps at hbound
  rw [mapDerivNorm_zero_eq, hep] at hbound
  have hlow := le_norm_pullbackMetricCoefficients_euclideanOne_scale_sub lam 0
  linarith

/-- Fixed-tolerance separation at `ε = 1`. -/
theorem not_isChartMetricTensorCloseAt_euclideanOne_scaling_large
    (lam : ℝ) (hlarge : 1 < |lam ^ 2 - 1|) :
    ¬ IsChartMetricTensorCloseAt euclideanOneSpacetimePairData euclideanOneSpacetimePairData
      univ (euclideanOneScalePoint lam) 1 :=
  not_isChartMetricTensorCloseAt_euclideanOne_scaling_large_of_eps lam 1 zero_lt_one hlarge

/-- Fixed-tolerance separation at `ε = 2`, the same tolerance used by
`isChartSmoothCloseAt_euclideanOne_scaling`. -/
theorem not_isChartMetricTensorCloseAt_euclideanOne_scaling_large_two
    (lam : ℝ) (hlarge : 2 < |lam ^ 2 - 1|) :
    ¬ IsChartMetricTensorCloseAt euclideanOneSpacetimePairData euclideanOneSpacetimePairData
      univ (euclideanOneScalePoint lam) 2 :=
  not_isChartMetricTensorCloseAt_euclideanOne_scaling_large_of_eps lam 2 (by norm_num) hlarge

/-- The full chart smooth-closeness predicate also fails for a large scaling perturbation,
because its metric-tensor component fails. -/
theorem not_isChartSmoothCloseAt_euclideanOne_scaling_large
    (lam : ℝ) (hlarge : 1 < |lam ^ 2 - 1|) :
    ¬ IsChartSmoothCloseAt euclideanOneSpacetimePairData euclideanOneSpacetimePairData
      univ (euclideanOneScalePoint lam) (euclideanOneScalePoint lam⁻¹) 1 :=
  not_isChartSmoothCloseAt_of_not_metricTensorClose
    (not_isChartMetricTensorCloseAt_euclideanOne_scaling_large lam hlarge)

/-- Same-tolerance (`ε = 2`) failure of the full predicate for `|λ^2 - 1| > 2`. -/
theorem not_isChartSmoothCloseAt_euclideanOne_scaling_large_two
    (lam : ℝ) (hlarge : 2 < |lam ^ 2 - 1|) :
    ¬ IsChartSmoothCloseAt euclideanOneSpacetimePairData euclideanOneSpacetimePairData
      univ (euclideanOneScalePoint lam) (euclideanOneScalePoint lam⁻¹) 2 :=
  not_isChartSmoothCloseAt_of_not_metricTensorClose
    (not_isChartMetricTensorCloseAt_euclideanOne_scaling_large_two lam hlarge)

/-!
### 2D. Proper-open-subset regression for chart-overlap locality (review finding 2)

The exhaustion maps of Theorem 9.31 are only defined on the open set `U_i`; their total
extensions outside `U_i` are arbitrary.  The following concrete regression takes the proper
natural-open time slab `U_proper = {time ∈ (-2,-1)}` of the `n = 1` Euclidean Gaussian model and a
map `ψ_wild` that is the identity on `U_proper` but translates the spatial coordinate by `1000`
outside `U_proper`.  `U_proper` is proved open in the natural topology and nonempty.  The
chart-overlap predicate holds for `(U_proper, ψ_wild, ψ_wild⁻¹)` with the same tolerance as for the
identity, while `U_proper ≠ univ`.
-/

/-- The proper open subset `U_proper = {time ∈ (-2,-1)}` of the one-dimensional Euclidean
Gaussian model.  It is open in the natural topology (a time slab) and nonempty, so the regression
witness below is not vacuous.  A stronger spatial slab `{|coord| < 1} × Ioo (-2) (-1)` is also
handled by the chart-overlap predicate; we use the time slab here because its natural openness is
available directly from `isNaturalOpen_euclideanOneMetricFlow_time_preimage`. -/
def euclideanOneProperOpen : Set (EuclideanOnePoint (Iio (0 : ℝ))) :=
  {x | x.time ∈ Ioo (-2 : ℝ) (-1)}

/-- `U_proper` is open in the natural topology. -/
theorem isNaturalOpen_euclideanOneProperOpen :
    (euclideanOneMetricFlow (Iio (0 : ℝ))).IsNaturalOpen euclideanOneProperOpen :=
  isNaturalOpen_euclideanOneMetricFlow_time_preimage (Iio (0 : ℝ))
    (Ioo (-2 : ℝ) (-1)) isOpen_Ioo

/-- `U_proper` is open in the natural topology (the `@IsOpen` form of
`isNaturalOpen_euclideanOneProperOpen`; there is no global `TopologicalSpace` instance on
`EuclideanOnePoint`, so natural openness is stated through `MetricFlow.naturalTopology`). -/
theorem isOpen_naturalTopology_euclideanOneProperOpen :
    @IsOpen (EuclideanOnePoint (Iio (0 : ℝ)))
      (euclideanOneMetricFlow (Iio (0 : ℝ))).naturalTopology euclideanOneProperOpen :=
  isNaturalOpen_euclideanOneProperOpen

/-- `U_proper` is open in the natural topology, named form. -/
theorem isOpen_euclideanOneProperOpen :
    @IsOpen (EuclideanOnePoint (Iio (0 : ℝ)))
      (euclideanOneMetricFlow (Iio (0 : ℝ))).naturalTopology euclideanOneProperOpen :=
  isNaturalOpen_euclideanOneProperOpen

/-- `U_proper` is nonempty (the point `(0, -3/2)` belongs to it). -/
theorem euclideanOneProperOpen_nonempty : euclideanOneProperOpen.Nonempty := by
  refine ⟨(⟨0, -3 / 2, by change (-3 / 2 : ℝ) < 0; norm_num⟩ :
    EuclideanOnePoint (Iio (0 : ℝ))), ?_⟩
  simp [euclideanOneProperOpen]
  norm_num

open Classical in
/-- A wild total extension of the identity on `euclideanOneProperOpen`: it is the identity on
`U_proper` and translates the spatial coordinate by `1000` outside `U_proper`. -/
def euclideanOneProperWild (x : EuclideanOnePoint (Iio (0 : ℝ))) :
    EuclideanOnePoint (Iio (0 : ℝ)) :=
  if x ∈ euclideanOneProperOpen then x
  else ⟨x.coord + 1000, x.time, x.time_mem⟩

open Classical in
/-- A total extension of the inverse of `euclideanOneProperWild`: it is the identity on
`U_proper` and translates the spatial coordinate by `-1000` outside `U_proper`. -/
def euclideanOneProperWildInv (x : EuclideanOnePoint (Iio (0 : ℝ))) :
    EuclideanOnePoint (Iio (0 : ℝ)) :=
  if x ∈ euclideanOneProperOpen then x
  else ⟨x.coord - 1000, x.time, x.time_mem⟩

@[simp]
theorem euclideanOneProperWild_of_mem {x : EuclideanOnePoint (Iio (0 : ℝ))}
    (hx : x ∈ euclideanOneProperOpen) : euclideanOneProperWild x = x := by
  simp [euclideanOneProperWild, hx]

@[simp]
theorem euclideanOneProperWildInv_of_mem {x : EuclideanOnePoint (Iio (0 : ℝ))}
    (hx : x ∈ euclideanOneProperOpen) : euclideanOneProperWildInv x = x := by
  simp [euclideanOneProperWildInv, hx]

/-- `U_proper` is a proper subset of the whole spacetime. -/
theorem euclideanOneProperOpen_ne_univ : euclideanOneProperOpen ≠ univ := by
  intro h
  have hmem : (⟨0, -3, by change (-3 : ℝ) < 0; norm_num⟩ :
      EuclideanOnePoint (Iio (0 : ℝ))) ∈ euclideanOneProperOpen := by
    rw [h]
    exact mem_univ _
  simp [euclideanOneProperOpen] at hmem
  norm_num at hmem

/-- The identity chart-overlap predicate on the proper natural-open set `U_proper`.  The forward
and inverse overlaps are all of the chart at times in `(-2,-1)` and empty at all other times; all
three difference norms vanish because the chart coordinate map is the identity. -/
theorem isChartSmoothCloseAt_euclideanOne_proper_id
    (eps : ℝ) (heps : 0 < eps) :
    IsChartSmoothCloseAt
      euclideanOneSpacetimePairData euclideanOneSpacetimePairData
      euclideanOneProperOpen _root_.id _root_.id eps := by
  intro x _
  refine ⟨mem_univ x, x, rfl, mem_univ x, ?_⟩
  dsimp only
  intro t ht
  let C := euclideanOneSpacetimePairData.chartAt x (mem_univ x)
  have hphi : ∀ p : ℝ, C.phi p t = (⟨p, t, ht.1⟩ : EuclideanOnePoint (Iio (0 : ℝ))) := by
    intro p
    dsimp [C, euclideanOneSpacetimePairData, euclideanOneSpacetimeData,
      euclideanOneRegularPointChart]
    exact euclideanOneNegChartPhi_of_mem p ht.1
  have hU : C.U = univ := rfl
  have hV : C.forwardOverlap C euclideanOneProperOpen _root_.id t =
      if t ∈ Ioo (-2 : ℝ) (-1) then univ else ∅ := by
    ext p
    simp only [RegularPointChart.forwardOverlap, mem_ofPred_eq, id_eq, hU, mem_univ]
    rw [hphi p]
    by_cases htI : t ∈ Ioo (-2 : ℝ) (-1)
    · simp only [htI, ite_true]
      change t ∈ Ioo (-2 : ℝ) (-1) ∧ True ↔ p ∈ (univ : Set ℝ)
      exact ⟨fun _ => mem_univ p, fun _ => ⟨htI, trivial⟩⟩
    · simp only [htI, ite_false]
      change t ∈ Ioo (-2 : ℝ) (-1) ∧ True ↔ p ∈ (∅ : Set ℝ)
      exact ⟨fun h => htI h.1, fun h => False.elim h⟩
  have hVinv : C.inverseOverlap C euclideanOneProperOpen _root_.id _root_.id t =
      if t ∈ Ioo (-2 : ℝ) (-1) then univ else ∅ := by
    ext q
    simp only [RegularPointChart.inverseOverlap, mem_ofPred_eq, id_eq, hU, mem_univ]
    rw [hphi q]
    by_cases htI : t ∈ Ioo (-2 : ℝ) (-1)
    · simp only [htI, ite_true]
      rw [show (fun a : EuclideanOnePoint (Iio (0 : ℝ)) => a) '' euclideanOneProperOpen =
          euclideanOneProperOpen from Set.image_id _]
      change t ∈ Ioo (-2 : ℝ) (-1) ∧ True ↔ q ∈ (univ : Set ℝ)
      exact ⟨fun _ => mem_univ q, fun _ => ⟨htI, trivial⟩⟩
    · simp only [htI, ite_false]
      rw [show (fun a : EuclideanOnePoint (Iio (0 : ℝ)) => a) '' euclideanOneProperOpen =
          euclideanOneProperOpen from Set.image_id _]
      change t ∈ Ioo (-2 : ℝ) (-1) ∧ True ↔ q ∈ (∅ : Set ℝ)
      exact ⟨fun h => htI h.1, fun h => False.elim h⟩
  have hcoord : (fun p : ℝ => (C.phiInv (C.phi p t)).1) = _root_.id := by
    funext p
    exact euclideanOneNegChartPhi_coord p t
  have hzeroDensity : (fun p : ℝ =>
      euclideanOneSpacetimePairData.conjHeatDensity (C.phi p t) -
        euclideanOneSpacetimePairData.conjHeatDensity (C.phi p t)) = fun _ => 0 := by
    ext p
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, fun p hp => ⟨?_, fun r hr => ⟨?_, ?_, ?_⟩⟩⟩
  · rw [hV]
    by_cases htI : t ∈ Ioo (-2 : ℝ) (-1)
    · simp only [htI, ite_true]
      exact isOpen_univ
    · simp only [htI, ite_false]
      exact isOpen_empty
  · rw [hVinv]
    by_cases htI : t ∈ Ioo (-2 : ℝ) (-1)
    · simp only [htI, ite_true]
      exact isOpen_univ
    · simp only [htI, ite_false]
      exact isOpen_empty
  · change ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ => (C.phiInv (C.phi p t)).1) _
    rw [hcoord]
    exact contMDiff_id.contMDiffOn
  · change ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ => (C.phiInv (C.phi q t)).1) _
    rw [hcoord]
    exact contMDiff_id.contMDiffOn
  · change ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ =>
        euclideanOneSpacetimePairData.conjHeatDensity (C.phi p t) -
          euclideanOneSpacetimePairData.conjHeatDensity (C.phi p t)) _
    rw [hzeroDensity]
    exact contMDiff_const.contMDiffOn
  · have htI : t ∈ Ioo (-2 : ℝ) (-1) := by
      by_contra h
      rw [hV] at hp
      simp [h] at hp
    have hcoordp : (C.phiInv (C.phi p t)).1 = p := by
      simpa using congrFun hcoord p
    change C.timeOverlap C euclideanOneProperOpen _root_.id _root_.id
      ((C.phiInv (C.phi p t)).1) ∈ 𝓝[C.model.D.carrier] t
    rw [hcoordp]
    have hIoo_sub : Ioo (-2 : ℝ) (-1) ⊆ C.model.D.carrier := by
      intro s hs
      exact mem_Iio.mpr (by linarith [hs.2])
    have hIoo_nhds : Ioo (-2 : ℝ) (-1) ∈ 𝓝[C.model.D.carrier] t := by
      rw [mem_nhdsWithin]
      exact ⟨Ioo (-2 : ℝ) (-1), isOpen_Ioo, htI, Set.inter_subset_left⟩
    refine Filter.mem_of_superset hIoo_nhds ?_
    intro s hs
    refine ⟨hIoo_sub hs, ?_, ?_⟩
    · rw [Set.image_id]
      change euclideanOneNegChartPhi p s ∈ euclideanOneProperOpen
      rw [euclideanOneNegChartPhi_of_mem p (mem_Iio.mpr (by linarith [hs.2]))]
      change s ∈ Ioo (-2 : ℝ) (-1)
      exact hs
    · rw [hU]
      exact mem_univ _
  · change CheegerGromovCompactness.mapDerivNorm r
      (fun z : ℝ =>
        euclideanOneSpacetimePairData.conjHeatDensity
          (C.phi ((extChartAt C.model.I p).symm z) t))
      (fun z : ℝ =>
        euclideanOneSpacetimePairData.conjHeatDensity
          (C.phi ((extChartAt C.model.I p).symm z) t))
      ((extChartAt C.model.I p) p) ≤ eps
    rw [mapDerivNorm_self]
    exact heps.le
  · have hconst :
        (fun z : ℝ =>
          let e := extChartAt C.model.I p
          let p' := e.symm z
          let q' := (C.phiInv (C.phi p' t)).1
          derivWithin (fun s : ℝ =>
            e (C.phiInv (C.phi q' s)).1)
            C.model.D.carrier t) =
        fun _ : ℝ => (0 : ℝ) := by
      ext z
      dsimp only
      have hfun :
          (fun s : ℝ =>
            (extChartAt C.model.I p)
              (C.phiInv
                (C.phi
                  ((C.phiInv (C.phi ((extChartAt C.model.I p).symm z) t)).1) s)).1) =
          fun _ : ℝ =>
            (extChartAt C.model.I p)
              ((C.phiInv (C.phi ((extChartAt C.model.I p).symm z) t)).1) := by
        ext s
        dsimp [C]
        rw [euclideanOneNegChartPhi_coord]
      rw [hfun]
      simp
    change CheegerGromovCompactness.mapDerivNorm r
      (fun z : ℝ =>
        let e := extChartAt C.model.I p
        let p' := e.symm z
        let q' := (C.phiInv (C.phi p' t)).1
        derivWithin (fun s : ℝ =>
          e (C.phiInv (C.phi q' s)).1)
          C.model.D.carrier t)
      (fun _ : ℝ => (0 : ℝ))
      ((extChartAt C.model.I p) p) ≤ eps
    rw [hconst, mapDerivNorm_self]
    exact heps.le
  · have hpsi : (fun z' : ℝ =>
        (C.phiInv (C.phi ((extChartAt C.model.I p).symm z') t)).1) =
        fun z' : ℝ => (extChartAt C.model.I p).symm z' := by
      funext z'
      dsimp [C, euclideanOneSpacetimePairData, euclideanOneSpacetimeData,
        euclideanOneRegularPointChart, euclideanOneNegChartPhi]
      split_ifs <;> rfl
    have hmetric_eq :
        (fun z : ℝ =>
          DifferentialGeometry.Geometry.pullbackMetricCoefficients
            (C.model.S.base.metric t)
            (fun z' : ℝ =>
              (C.phiInv (C.phi ((extChartAt C.model.I p).symm z') t)).1) z) =
        (fun z : ℝ =>
          DifferentialGeometry.Geometry.pullbackMetricCoefficients
            (C.model.S.base.metric t)
            (fun z' : ℝ => (extChartAt C.model.I p).symm z') z) := by
      rw [hpsi]
    change CheegerGromovCompactness.mapDerivNorm r
      (fun z : ℝ =>
        DifferentialGeometry.Geometry.pullbackMetricCoefficients
          (C.model.S.base.metric t)
          (fun z' : ℝ =>
            (C.phiInv (C.phi ((extChartAt C.model.I p).symm z') t)).1) z)
      (fun z : ℝ =>
        DifferentialGeometry.Geometry.pullbackMetricCoefficients
          (C.model.S.base.metric t)
          (fun z' : ℝ => (extChartAt C.model.I p).symm z') z)
      ((extChartAt C.model.I p) p) ≤ eps
    rw [hmetric_eq, mapDerivNorm_self]
    exact heps.le

/-- **Proper-open-subset regression witness** (review finding 2): the chart-overlap predicate
holds for the proper open set `U_proper` and the wild map `ψ_wild` that is the identity on
`U_proper` and translates by `1000` outside it.  This is exactly the invariance statement: only
the values on `U_proper` and on its image under `ψ_wild` enter the predicate. -/
theorem isChartSmoothCloseAt_euclideanOne_proper_wild
    (eps : ℝ) (heps : 0 < eps) :
    IsChartSmoothCloseAt
      euclideanOneSpacetimePairData euclideanOneSpacetimePairData
      euclideanOneProperOpen euclideanOneProperWild euclideanOneProperWildInv eps := by
  refine isChartSmoothCloseAt_congr_of_eqOn
    (isChartSmoothCloseAt_euclideanOne_proper_id eps heps) ?_ ?_
  · intro x hx
    exact euclideanOneProperWild_of_mem hx
  · intro y hy
    rw [Set.image_id] at hy
    exact euclideanOneProperWildInv_of_mem hy

/-!
## Part 3: Non-Vacuity Witnesses & Refutation-Resolution Verification for Repaired Black Box 2
-/

/-! ### 3A. Genuine positive-dimensional ($n = 1$) Euclidean Gaussian flow on `Iio 0` concentrated
at $(0, 0)$ (`euclideanOneZeroMetricFlowPair`) -/

/-- The 1D Gaussian conjugate heat flow
$\mu_t = \nu_{(0, 0); t} = (\pi_t^{-1})_* \mathcal{N}(0, -2t)$
for $t \in (-\infty, 0)$ on `euclideanOneMetricFlow (Iio 0)` whose variance vanishes as
$t \nearrow 0$ (`BamStructure` §2.3, `RF-30-arxiv-2.tex` line 641). -/
def euclideanOneZeroMu (t : ℝ) (ht : t ∈ (euclideanOneMetricFlow (Iio (0 : ℝ))).I) :
    ProbabilityMeasure ((euclideanOneMetricFlow (Iio (0 : ℝ))).Slice t) :=
  let e := (euclideanOneSliceMeasurableEquiv (Iio (0 : ℝ)) t ht).symm
  mapProba
    ⟨gaussianReal 0 (Real.toNNReal (2 * (-t))), inferInstance⟩
    e e.measurable

/-- `euclideanOneZeroMu` is a conjugate heat flow on `euclideanOneMetricFlow (Iio 0)`. -/
theorem isConjHeatFlow_euclideanOneZeroMu :
    (euclideanOneMetricFlow (Iio (0 : ℝ))).IsConjHeatFlow
      (euclideanOneMetricFlow (Iio (0 : ℝ))).I euclideanOneZeroMu where
  subset := Subset.rfl
  reproduction := fun s t hs ht hst S hS => by
    let es := (euclideanOneSliceMeasurableEquiv (Iio (0 : ℝ)) s hs).symm
    let et := (euclideanOneSliceMeasurableEquiv (Iio (0 : ℝ)) t ht).symm
    let A : Set ℝ := es ⁻¹' S
    have hA : MeasurableSet A := es.measurable hS
    let v_st : ℝ≥0 := Real.toNNReal (2 * (t - s))
    let v_t0 : ℝ≥0 := Real.toNNReal (2 * (-t))
    let v_s0 : ℝ≥0 := Real.toNNReal (2 * (-s))
    have hv_sum : v_t0 + v_st = v_s0 := by
      dsimp [v_st, v_t0, v_s0]
      have h1 : 0 ≤ 2 * (-t) := by linarith [mem_Iio.mp ht]
      have h2 : 0 ≤ 2 * (t - s) := by linarith
      rw [← Real.toNNReal_add h1 h2]
      congr 1
      ring
    change ((gaussianReal 0 v_s0).map es) S =
      ∫⁻ x : EuclideanOneSlice (Iio (0 : ℝ)) t,
        ((gaussianReal x.1.coord (Real.toNNReal (2 * (x.1.time - s)))).map es) S
        ∂((gaussianReal 0 v_t0).map et)
    rw [Measure.map_apply es.measurable hS, et.measurableEmbedding.lintegral_map]
    have hcongr :
        (∫⁻ b : ℝ,
          ((gaussianReal (et b).1.coord (Real.toNNReal (2 * ((et b).1.time - s)))).map es) S
          ∂gaussianReal 0 v_t0) =
        ∫⁻ b : ℝ,
          (∫⁻ z : ℝ, A.indicator 1 (b + z) ∂gaussianReal 0 v_st)
          ∂gaussianReal 0 v_t0 := by
      refine lintegral_congr fun b => ?_
      rw [Measure.map_apply es.measurable hS]
      change gaussianReal b v_st A = ∫⁻ z : ℝ, A.indicator 1 (b + z) ∂gaussianReal 0 v_st
      have hmap_b : (gaussianReal 0 v_st).map (fun z : ℝ => b + z) = gaussianReal b v_st := by
        simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := v_st) b
      rw [← hmap_b, ← lintegral_indicator_one hA,
        lintegral_map (measurable_one.indicator hA) (by fun_prop)]
    rw [hcongr, ← Measure.lintegral_conv (measurable_one.indicator hA),
      gaussianReal_conv_gaussianReal, add_zero, hv_sum, lintegral_indicator_one hA]

/-- `euclideanOneZeroMu t ht` has full support on $\mathcal{X}_t \simeq \mathbb{R}$ for every
$t \in (-\infty, 0)$. -/
theorem fullSupport_euclideanOneZeroMu (t : ℝ)
    (ht : t ∈ (euclideanOneMetricFlow (Iio (0 : ℝ))).I) :
    (euclideanOneZeroMu t ht :
      Measure ((euclideanOneMetricFlow (Iio (0 : ℝ))).Slice t)).support = univ := by
  let e := (euclideanOneSliceIsometryEquiv (Iio (0 : ℝ)) t ht).toHomeomorph.symm
  have hv : Real.toNNReal (2 * (-t)) ≠ 0 := by
    intro h0
    have hcoe : ((Real.toNNReal (2 * (-t)) : ℝ≥0) : ℝ) = 0 := by rw [h0, NNReal.coe_zero]
    have ht_lt : t < 0 := mem_Iio.mp ht
    rw [Real.coe_toNNReal _ (by linarith)] at hcoe
    linarith
  exact support_map_homeomorph_eq_univ
    (gaussianReal 0 (Real.toNNReal (2 * (-t))))
    (support_gaussianReal_eq_univ 0 hv) e

/-- The $1$-dimensional static Euclidean Gaussian `MetricFlowPair` over $I = (-\infty, 0)$ with
conjugate heat flow $\mu_t = \mathcal{N}(0, -2t)$ concentrating at $(0, 0)$ as $t \nearrow 0$. -/
abbrev euclideanOneZeroMetricFlowPair : MetricFlowPair.{0} where
  I := Iio (0 : ℝ)
  X := euclideanOneMetricFlow (Iio (0 : ℝ))
  subset_I := Subset.rfl
  measurableSet_diff := by
    change MeasurableSet (Iio (0 : ℝ) \ Iio (0 : ℝ))
    rw [Set.sdiff_self]
    exact MeasurableSet.empty
  ae_defined := by
    change volume (Iio (0 : ℝ) \ Iio (0 : ℝ)) = 0
    rw [Set.sdiff_self, measure_empty]
  mu := euclideanOneZeroMu
  isConjHeatFlow := isConjHeatFlow_euclideanOneZeroMu
  fullSupport := fullSupport_euclideanOneZeroMu

/-- The smooth positive conjugate heat density
$v(a, t) = G(-t, a) = (4\pi(-t))^{-1/2} \exp(-a^2 / (4(-t)))$ for
`euclideanOneZeroMetricFlowPair`. -/
def euclideanOneZeroConjHeatDensity (y : euclideanOneZeroMetricFlowPair.X.X) : ℝ :=
  gaussianHeatKernel1D (-y.time) y.coord

/-- Concrete $1$-dimensional `RegularSpacetimePairData` for `euclideanOneZeroMetricFlowPair`. -/
abbrev euclideanOneZeroSpacetimePairData :
    RegularSpacetimePairData euclideanOneZeroMetricFlowPair 1 where
  toRegularSpacetimeData := euclideanOneSpacetimeData
  conjHeatDensity := euclideanOneZeroConjHeatDensity
  hasConjHeatDensity := by
    refine ⟨fun x _ ht => ?_,
      fun t ht _ => ?_,
      fun t ht => ?_,
      fun x₀ _ t ht => ?_⟩
    · have ht_lt : x.time < 0 := mem_Iio.mp ht
      exact gaussianHeatKernel1D_pos (by linarith) x.coord
    · have hreg : euclideanOneSpacetimeData.regSlice t = univ :=
        eq_univ_of_forall fun y => mem_univ y.1
      rw [hreg, compl_univ, measure_empty]
    · have hreg : euclideanOneSpacetimeData.regSlice t = univ :=
        eq_univ_of_forall fun y => mem_univ y.1
      rw [hreg, Measure.restrict_univ, Measure.restrict_univ]
      let e := (euclideanOneSliceMeasurableEquiv (Iio (0 : ℝ)) t ht).symm
      let τ : ℝ := -t
      have ht_lt : t < 0 := mem_Iio.mp ht
      have hτ : 0 < τ := by dsimp [τ]; linarith
      let v : ℝ≥0 := Real.toNNReal (2 * τ)
      have hv : v ≠ 0 := by
        intro h0
        have hcoe : (v : ℝ) = 0 := by rw [h0, NNReal.coe_zero]
        rw [Real.coe_toNNReal _ (by positivity)] at hcoe
        linarith
      ext S hS
      change ((gaussianReal 0 v).map e) S =
        (((volume : Measure ℝ).map e).withDensity
          (fun y : EuclideanOneSlice (Iio (0 : ℝ)) t =>
            ENNReal.ofReal (euclideanOneZeroConjHeatDensity y.1))) S
      rw [Measure.map_apply e.measurable hS,
        withDensity_apply _ hS,
        Measure.restrict_map e.measurable hS,
        e.measurableEmbedding.lintegral_map]
      rw [gaussianReal_of_var_ne_zero 0 hv,
        withDensity_apply _ (e.measurable hS)]
      refine lintegral_congr fun a => ?_
      rw [gaussianPDF_def]
      dsimp only [v]
      rw [gaussianPDFReal_eq_gaussianHeatKernel1D hτ 0 a, sub_zero]
      congr 2
    · have ht_mem : t ∈ Iio (0 : ℝ) := ht.1
      have ht_lt : t < 0 := mem_Iio.mp ht_mem
      have hτ : 0 < -t := by linarith
      let F_t : ℝ → ℝ := gaussianHeatKernel1D (-t)
      have hF_eq :
          (fun p : ℝ =>
            euclideanOneZeroConjHeatDensity
              ((euclideanOneRegularPointChart x₀).phi p t)) = F_t := by
        ext p
        dsimp [euclideanOneRegularPointChart, euclideanOneZeroConjHeatDensity, F_t]
        rw [euclideanOneNegChartPhi_of_mem p ht_mem]
      have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F_t :=
        contDiff_gaussianHeatKernel1D_space (-t)
      refine ⟨?_, fun p => ?_⟩
      · change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ =>
            euclideanOneZeroConjHeatDensity
              ((euclideanOneRegularPointChart x₀).phi p t))
        rw [hF_eq]
        exact contMDiff_iff_contDiff.mpr hF_smooth
      · change HasDerivWithinAt
          (fun s : ℝ =>
            euclideanOneZeroConjHeatDensity
              ((euclideanOneRegularPointChart x₀).phi p s))
          (-laplacianAt (I := 𝓘(ℝ, ℝ)) (flowG (I := 𝓘(ℝ, ℝ)) euclideanOneRealSpaceTimeModel.S) t
              (fun q : ℝ =>
                euclideanOneZeroConjHeatDensity
                  ((euclideanOneRegularPointChart x₀).phi q t)) p +
            euclideanOneRealSpaceTimeModel.S.scalar t p *
              euclideanOneZeroConjHeatDensity
                ((euclideanOneRegularPointChart x₀).phi p t))
          (Iio (0 : ℝ) ∩ Iio (0 : ℝ)) t
        rw [euclideanOneRealSpaceTimeModel_scalar_zero, zero_mul, add_zero, hF_eq,
          euclideanOneRealSpaceTimeModel_laplacianAt_eq t
            ((hF_smooth.contDiffAt).of_le (by norm_num))]
        have htime :
            HasDerivAt
              (fun s : ℝ => gaussianHeatKernel1D (-s) p)
              (-deriv (deriv (gaussianHeatKernel1D (-t))) p) t := by
          have h1 := (hasDerivAt_gaussianHeatKernel1D_eq_deriv_deriv hτ p).comp t
            (hasDerivAt_id' t).neg
          exact h1.congr_deriv (by ring)
        have hev :
            (fun s : ℝ => gaussianHeatKernel1D (-s) p) =ᶠ[𝓝 t]
              (fun s : ℝ =>
                euclideanOneZeroConjHeatDensity
                  ((euclideanOneRegularPointChart x₀).phi p s)) := by
          filter_upwards [isOpen_Iio.mem_nhds ht_mem] with s hs
          dsimp [euclideanOneRegularPointChart, euclideanOneZeroConjHeatDensity]
          rw [euclideanOneNegChartPhi_of_mem p hs]
        exact (htime.congr_of_eventuallyEq hev.symm).hasDerivWithinAt

/-- Exact variance of `euclideanOneZeroMu t ht` for $t < 0$:
$$\mathrm{Var}(\mu_t, \mu_t) = \mathrm{ENNReal.ofReal}(-4t).$$ -/
theorem variance_euclideanOneZeroMu_eq (t : ℝ)
    (ht : t ∈ (euclideanOneMetricFlow (Iio (0 : ℝ))).I) :
    DifferentialGeometry.variance
      (euclideanOneZeroMu t ht) (euclideanOneZeroMu t ht) =
    ENNReal.ofReal (-4 * t) := by
  let e := (euclideanOneSliceMeasurableEquiv (Iio (0 : ℝ)) t ht).symm
  let v : ℝ≥0 := Real.toNNReal (2 * (-t))
  unfold DifferentialGeometry.variance distSqKernel
  change (∫⁻ y₁ : EuclideanOneSlice (Iio (0 : ℝ)) t,
      (∫⁻ y₂ : EuclideanOneSlice (Iio (0 : ℝ)) t,
        ENNReal.ofReal (dist y₁ y₂ ^ 2)
        ∂((gaussianReal 0 v).map e))
      ∂((gaussianReal 0 v).map e)) = ENNReal.ofReal (-4 * t)
  rw [e.measurableEmbedding.lintegral_map]
  have hinner :
      (∫⁻ a₁ : ℝ,
        (∫⁻ y₂ : EuclideanOneSlice (Iio (0 : ℝ)) t,
          ENNReal.ofReal (dist (e a₁) y₂ ^ 2)
          ∂((gaussianReal 0 v).map e))
        ∂gaussianReal 0 v) =
      DifferentialGeometry.variance
        (⟨gaussianReal 0 v, inferInstance⟩ : ProbabilityMeasure ℝ)
        (⟨gaussianReal 0 v, inferInstance⟩ : ProbabilityMeasure ℝ) := by
    unfold DifferentialGeometry.variance distSqKernel
    refine lintegral_congr fun a₁ => ?_
    rw [e.measurableEmbedding.lintegral_map]
    rfl
  rw [hinner, variance_gaussianReal]
  have ht_lt : t < 0 := mem_Iio.mp ht
  have hv_coe : (v : ℝ) = 2 * (-t) := Real.coe_toNNReal _ (by linarith)
  rw [hv_coe]
  congr 1
  ring

open Classical in
/-- Asymptotically vanishing variance $\lim_{t \nearrow 0} \mathrm{Var}(\mu_t, \mu_t) = 0$ for the
1D Euclidean Gaussian conjugate heat flow `euclideanOneZeroMetricFlowPair`. -/
theorem tendsto_variance_euclideanOneZeroMu :
    Tendsto
      (fun t : ℝ =>
        if ht : t ∈ euclideanOneZeroMetricFlowPair.X.I then
          DifferentialGeometry.variance
            (euclideanOneZeroMetricFlowPair.mu t ht)
            (euclideanOneZeroMetricFlowPair.mu t ht)
        else 0)
      (𝓝[<] 0) (𝓝 0) := by
  have hev :
      (fun t : ℝ =>
        if ht : t ∈ euclideanOneZeroMetricFlowPair.X.I then
          DifferentialGeometry.variance
            (euclideanOneZeroMetricFlowPair.mu t ht)
            (euclideanOneZeroMetricFlowPair.mu t ht)
        else 0) =ᶠ[𝓝[<] 0]
      (fun t : ℝ => ENNReal.ofReal (-4 * t)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    exact variance_euclideanOneZeroMu_eq t ht
  rw [tendsto_congr' hev, ← ENNReal.ofReal_zero]
  refine ENNReal.tendsto_ofReal ?_
  have hcont : Continuous (fun t : ℝ => -4 * t) := by fun_prop
  have h1 : Tendsto (fun t : ℝ => -4 * t) (𝓝 0) (𝓝 (-4 * 0)) := hcont.tendsto 0
  have h0 : (-4 : ℝ) * 0 = 0 := by ring
  rw [h0] at h1
  exact h1.mono_left nhdsWithin_le_nhds

/-- For every $\tau > 0$, the Nash entropy
`euclideanOneZeroSpacetimePairData.pairNashEntropy 0 τ` of the 1D Euclidean Gaussian flow
concentrated at $(0, 0)$ is identically $0$. -/
theorem euclideanOneZero_pairNashEntropy_eq_zero {τ : ℝ} (hτ : 0 < τ) :
    euclideanOneZeroSpacetimePairData.pairNashEntropy 0 τ = 0 := by
  unfold RegularSpacetimePairData.pairNashEntropy
  dsimp only
  have hs_mem : (0 : ℝ) - τ ∈ euclideanOneZeroMetricFlowPair.X.I := by
    change (0 : ℝ) - τ < 0
    linarith
  have hcond : (0 : ℝ) - τ ∈ euclideanOneZeroMetricFlowPair.X.I ∧ 0 < τ := ⟨hs_mem, hτ⟩
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  let s : ℝ := (0 : ℝ) - τ
  have hreg : euclideanOneSpacetimeData.regSlice s = univ :=
    eq_univ_of_forall fun y => mem_univ y.1
  rw [hreg, Measure.restrict_univ]
  simp only [Nat.cast_one]
  let e := (euclideanOneSliceMeasurableEquiv (Iio (0 : ℝ)) s hs_mem).symm
  let v : ℝ≥0 := Real.toNNReal (2 * τ)
  have hs_neg : -s = τ := by dsimp [s]; ring
  have hint_map :
      (∫ y : EuclideanOneSlice (Iio (0 : ℝ)) s,
        (-Real.log ((4 * Real.pi * τ) ^ ((1 : ℝ) / 2) *
          euclideanOneZeroConjHeatDensity y.1))
        ∂(euclideanOneZeroMu s hs_mem : Measure (EuclideanOneSlice (Iio (0 : ℝ)) s))) =
      ∫ a : ℝ, a ^ 2 / (4 * τ) ∂gaussianReal 0 v := by
    change (∫ y : EuclideanOneSlice (Iio (0 : ℝ)) s,
        (-Real.log ((4 * Real.pi * τ) ^ ((1 : ℝ) / 2) *
          euclideanOneZeroConjHeatDensity y.1))
        ∂((gaussianReal 0 (Real.toNNReal (2 * (-s)))).map e)) = _
    rw [hs_neg, integral_map_equiv e]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    have htime : (e a).1.time = s := (e a).2
    have hcoord : (e a).1.coord = a := rfl
    dsimp [euclideanOneZeroConjHeatDensity, gaussianHeatKernel1D]
    rw [htime, hs_neg, hcoord]
    have h4piτ : 0 < 4 * Real.pi * τ := by positivity
    have hprod :
        (4 * Real.pi * τ) ^ ((1 : ℝ) / 2) *
          ((4 * Real.pi * τ) ^ (-(1 : ℝ) / 2) * Real.exp (-a ^ 2 / (4 * τ))) =
        Real.exp (-a ^ 2 / (4 * τ)) := by
      rw [← mul_assoc, ← Real.rpow_add h4piτ]
      have h0 : (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 := by ring
      rw [h0, Real.rpow_zero, one_mul]
    rw [hprod, Real.log_exp]
    ring
  change (∫ y : EuclideanOneSlice (Iio (0 : ℝ)) s,
      (-Real.log ((4 * Real.pi * τ) ^ ((1 : ℝ) / 2) *
        euclideanOneZeroConjHeatDensity y.1))
      ∂(euclideanOneZeroMu s hs_mem : Measure (EuclideanOneSlice (Iio (0 : ℝ)) s))) -
    1 / 2 = 0
  rw [hint_map]
  have hfun : (fun a : ℝ => a ^ 2 / (4 * τ)) = fun a : ℝ => (4 * τ)⁻¹ * a ^ 2 := by
    ext a; ring
  rw [hfun, integral_const_mul,
    integral_gaussianReal_eq_integral_zero_one 0 v (g := fun a : ℝ => a ^ 2) (by fun_prop)]
  have hscale :
      (fun z : ℝ => (0 + Real.sqrt (v : ℝ) * z) ^ 2) =
        fun z : ℝ => (v : ℝ) * z ^ 2 := by
    ext z
    rw [zero_add, mul_pow, Real.sq_sqrt (NNReal.coe_nonneg v)]
  rw [hscale, integral_const_mul, integral_sq_gaussianReal_zero_one, mul_one]
  have hv_coe : (v : ℝ) = 2 * τ := Real.coe_toNNReal _ (by positivity)
  rw [hv_coe]
  field_simp [hτ.ne']
  ring

/-- `euclideanOneZeroMetricFlowPair` ($n = 1$) satisfies `NoncollapsedMetricFlowPair` at $t_0 = 0$
for every scale $\tau_0 > 0$ and every $Y_0 \ge 0$. -/
theorem noncollapsedMetricFlowPair_euclideanOneZero {τ₀ Y₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hY₀ : 0 ≤ Y₀) :
    NoncollapsedMetricFlowPair
      euclideanOneZeroMetricFlowPair 1 euclideanOneZeroSpacetimePairData 0 τ₀ Y₀ where
  tau_pos := hτ₀
  Y_nonneg := hY₀
  time_mem := by change (0 : ℝ) - τ₀ < 0; linarith
  entropy_ge := by
    rw [euclideanOneZero_pairNashEntropy_eq_zero hτ₀]
    linarith

/-- `(0 : ℝ)` is the least upper bound (`IsLUB`) of `Iio (0 : ℝ) = (-\infty, 0)`. -/
theorem isLUB_Iio_zero : IsLUB (Iio (0 : ℝ)) 0 := by
  refine ⟨fun t ht => (mem_Iio.mp ht).le, fun b hb => ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem : b / 2 ∈ Iio (0 : ℝ) := by change b / 2 < 0; linarith
  have hle : b / 2 ≤ b := hb hmem
  linarith

/-! ### 3B. Resolution of Finding B3(b): open parabolic rescalings of `Ioo 0 T` -/

/-- For any metric flow pair $P_z$ with $P_z.X.I = \mathrm{Ioo}\,0\,T$ ($T > 0$) and $\lambda > 0$,
the parabolically rescaled flow `P_z.parabolicRescale lam hlam T` has active time interval
$\mathrm{Ioo}\,(-\lambda^2 T)\,0 = (-\lambda^2 T, 0)$. -/
theorem parabolicRescale_I_eq_Ioo
    (P_z : MetricFlowPair.{u}) {T lam : ℝ} (hlam : 0 < lam)
    (hI : P_z.X.I = Ioo 0 T) :
    (P_z.parabolicRescale lam hlam T).X.I = Ioo (-(lam ^ 2 * T)) 0 := by
  ext t'
  change t' ∈ (P_z.X.parabolicRescale lam hlam T).I ↔ t' ∈ Ioo (-(lam ^ 2 * T)) 0
  rw [P_z.X.mem_parabolicRescale_I_iff hlam T t', hI, mem_Ioo, mem_Ioo]
  have hlam2_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := mul_lt_mul_of_pos_right h1 hlam2_pos
    have h2' := mul_lt_mul_of_pos_right h2 hlam2_pos
    have heq : (t' / lam ^ 2 + T) * lam ^ 2 = t' + lam ^ 2 * T := by
      field_simp
    rw [zero_mul, heq] at h1'
    rw [heq] at h2'
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have hdiv : -T < t' / lam ^ 2 := by
        rw [lt_div_iff₀ hlam2_pos]
        linarith
      linarith
    · have hlt : t' / lam ^ 2 < 0 := div_neg_of_neg_of_pos h2 hlam2_pos
      linarith

/-- For any metric flow pair $P_z$ with $P_z.X.I = \mathrm{Ico}\,0\,T$ ($T > 0$) and
$\lambda > 0$, the parabolically rescaled flow `P_z.parabolicRescale lam hlam T` has active time
interval $\mathrm{Ico}\,(-\lambda^2 T)\,0 = [-\lambda^2 T, 0)$, the half-open displayed
interval of BamStructure Theorem 2.37 (`RF-30-arxiv-2.tex`, equation (2.37), line 1017). -/
theorem parabolicRescale_I_eq_Ico
    (P_z : MetricFlowPair.{u}) {T lam : ℝ} (hlam : 0 < lam)
    (hI : P_z.X.I = Ico 0 T) :
    (P_z.parabolicRescale lam hlam T).X.I = Ico (-(lam ^ 2 * T)) 0 := by
  ext t'
  change t' ∈ (P_z.X.parabolicRescale lam hlam T).I ↔ t' ∈ Ico (-(lam ^ 2 * T)) 0
  rw [P_z.X.mem_parabolicRescale_I_iff hlam T t', hI, mem_Ico, mem_Ico]
  have hlam2_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : 0 ≤ (t' / lam ^ 2 + T) * lam ^ 2 :=
      mul_nonneg h1 (sq_nonneg lam)
    have h2' : (t' / lam ^ 2 + T) * lam ^ 2 < T * lam ^ 2 :=
      mul_lt_mul_of_pos_right h2 hlam2_pos
    have heq : (t' / lam ^ 2 + T) * lam ^ 2 = t' + lam ^ 2 * T := by
      field_simp
    rw [heq] at h1' h2'
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    constructor
    · have hdiv : -T ≤ t' / lam ^ 2 := by
        rw [le_div_iff₀ hlam2_pos]
        nlinarith
      linarith
    · have hlt : t' / lam ^ 2 < 0 := div_neg_of_neg_of_pos h2 hlam2_pos
      linarith

/-- Resolution of Finding B3(b): for any metric flow pair $P_z$ with
$P_z.X.I = \mathrm{Ioo}\,0\,T$ ($T > 0$) and $\lambda > 0$, the parabolically rescaled flow
`P_z.parabolicRescale lam hlam T` satisfies `IsLeftOpenInterval`, is contained in `Iio 0`, and has
least upper bound $0$ (`IsLUB ... 0`). -/
theorem isLeftOpenInterval_parabolicRescale_Ioo
    (P_z : MetricFlowPair.{u}) {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    (hI : P_z.X.I = Ioo 0 T) :
    IsLeftOpenInterval (P_z.parabolicRescale lam hlam T).X.I ∧
    (P_z.parabolicRescale lam hlam T).X.I ⊆ Iio 0 ∧
    IsLUB (P_z.parabolicRescale lam hlam T).X.I 0 := by
  rw [parabolicRescale_I_eq_Ioo P_z hlam hI]
  have hneg : -(lam ^ 2 * T) < 0 := neg_lt_zero.mpr (mul_pos (sq_pos_of_pos hlam) hT)
  refine ⟨⟨ordConnected_Ioo, fun t ht =>
    ⟨(-(lam ^ 2 * T) + t) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      by linarith [ht.1]⟩⟩,
    Ioo_subset_Iio_self,
    isLUB_Ioo hneg⟩

/-! ### 3C. Complete non-vacuity witnesses for repaired `IsGeneralNoncollapsedSmoothFLimit` and
`IsNoncollapsedSmoothFLimit` -/

/-- For the 0D static Euclidean metric flow `pointMetricFlow I`, $H$-concentration holds for every
real parameter $H \in \mathbb{R}$ because the Dirac variance on each 1-point slice is $0$. -/
theorem pointMetricFlow_isHConcentrated_any (I : Set ℝ) (H : ℝ) :
    (pointMetricFlow I).IsHConcentrated H := by
  intro s _ hs _ _ _ _
  change DifferentialGeometry.variance (diracProba (pointSliceElem I s hs))
    (diracProba (pointSliceElem I s hs)) ≤ _
  rw [variance_dirac_self]
  exact zero_le

/-- Totalized point constructor in `(pointMetricFlow (Iio 0)).X`. -/
def pointIioZeroPoint (t : ℝ) : (pointMetricFlow (Iio 0)).X :=
  if ht : t ∈ Iio (0 : ℝ) then ⟨t, ht⟩ else ⟨-1, by simp⟩

@[simp]
theorem pointIioZeroPoint_eq_of_mem {t : ℝ} (ht : t ∈ Iio (0 : ℝ)) :
    pointIioZeroPoint t = ⟨t, ht⟩ := by
  unfold pointIioZeroPoint
  exact dite_eq_left_of_eq_true (eq_true ht)

@[simp]
theorem pointIioZeroPoint_tf_of_mem {t : ℝ} (ht : t ∈ Iio (0 : ℝ)) :
    (pointMetricFlow (Iio 0)).tf (pointIioZeroPoint t) = t := by
  rw [pointIioZeroPoint_eq_of_mem ht]
  rfl

@[simp]
theorem pointIioZeroPoint_of_mem (x : (pointMetricFlow (Iio 0)).X) :
    pointIioZeroPoint ((pointMetricFlow (Iio 0)).tf x) = x :=
  pointIioZeroPoint_eq_of_mem x.2

/-- Unique slice element of `(pointMetricFlow (Iio 0)).Slice t` when $t \in \mathrm{Iio}\,0$. -/
abbrev pointIioZeroSlice {t : ℝ} (ht : t ∈ Iio (0 : ℝ)) :
    (pointMetricFlow (Iio 0)).Slice t :=
  ⟨⟨t, ht⟩, rfl⟩

/-- Any open set $O \subseteq \mathbb{R}$ induces a natural-open slab in ANY metric flow $X$. -/
theorem isNaturalOpen_time_preimage (X : MetricFlow.{u}) (O : Set ℝ) (hO : IsOpen O) :
    X.IsNaturalOpen {x : X.X | X.tf x ∈ O} := by
  intro x hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hO (X.tf x) hx
  have hδ2 : 0 < δ / 2 := half_pos hδ
  refine ⟨Real.sqrt (δ / 2), Real.sqrt_pos.mpr hδ2, fun r' hr' _ x' hx' => ?_⟩
  have hsub : r' ^ 2 ≤ δ / 2 := by
    calc r' ^ 2 ≤ (Real.sqrt (δ / 2)) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hr'.1, abs_of_pos (Real.sqrt_pos.mpr hδ2)]; exact hr'.2)
      _ = δ / 2 := Real.sq_sqrt hδ2.le
  have hIcc : X.tf x' ∈ Icc (X.tf x - r' ^ 2) (X.tf x + r' ^ 2) := hx'.1
  have hdist : |X.tf x' - X.tf x| < δ :=
    abs_sub_lt_iff.mpr ⟨by linarith [hIcc.2], by linarith [hIcc.1]⟩
  exact hball hdist

/-- Every natural-open subset $U$ of `pointMetricFlow (Iio 0)` corresponds to an open subset
$\{t \in \mathrm{Iio}\,0 \mid \langle t, ht\rangle \in U\} \subseteq (-\infty, 0)$. -/
theorem isOpen_of_isNaturalOpen_pointMetricFlow_IioZero
    (U : Set (pointMetricFlow (Iio 0)).X)
    (hU : (pointMetricFlow (Iio 0)).IsNaturalOpen U) :
    IsOpen {t : ℝ | t ∈ Iio (0 : ℝ) ∧ pointIioZeroPoint t ∈ U} := by
  rw [Metric.isOpen_iff]
  intro t ⟨ht_neg, htU⟩
  rw [pointIioZeroPoint_eq_of_mem ht_neg] at htU
  obtain ⟨r, hr, hball⟩ := hU ⟨t, ht_neg⟩ htU
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have ht_lt : t < 0 := ht_neg
  let δ : ℝ := min (r ^ 2) (-t / 2)
  have hδ : 0 < δ := lt_min hr2 (by linarith)
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have habs : |s - t| < δ := hs
  rw [abs_sub_lt_iff] at habs
  have hδ_le_r2 : δ ≤ r ^ 2 := min_le_left _ _
  have hδ_le_t : δ ≤ -t / 2 := min_le_right _ _
  have hs_neg : s ∈ Iio (0 : ℝ) := by
    change s < 0
    linarith [habs.1]
  refine ⟨hs_neg, ?_⟩
  rw [pointIioZeroPoint_eq_of_mem hs_neg]
  have htr2_neg : t - r ^ 2 ∈ Iio (0 : ℝ) := by
    change t - r ^ 2 < 0
    linarith
  apply hball r ⟨hr, le_rfl⟩ htr2_neg
  have hIcc : s ∈ Icc (t - r ^ 2) (t + r ^ 2) :=
    ⟨by linarith [habs.2], by linarith [habs.1]⟩
  refine ⟨hIcc, htr2_neg, sub_le_self t hr2.le, hIcc.1, ?_⟩
  change wassersteinOne
    (diracProba (pointSliceElem (Iio 0) (t - r ^ 2) htr2_neg))
    (diracProba (pointSliceElem (Iio 0) (t - r ^ 2) htr2_neg)) < ENNReal.ofReal r
  rw [wassersteinOne_self]
  exact ENNReal.ofReal_pos.mpr hr

/-- On `(pointMetricFlow I).Slice t` ($t \in I$), any two probability measures agree. -/
theorem pointSlice_proba_measure_eq_of_mem {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    (μ₁ μ₂ : ProbabilityMeasure ((pointMetricFlow I).Slice t))
    (A : Set ((pointMetricFlow I).Slice t)) :
    (μ₁ : Measure ((pointMetricFlow I).Slice t)) A =
      (μ₂ : Measure ((pointMetricFlow I).Slice t)) A := by
  have : Subsingleton ((pointMetricFlow I).Slice t) :=
    instSubsingletonPointSlice I t
  let x₀ : (pointMetricFlow I).Slice t := ⟨⟨t, ht⟩, rfl⟩
  by_cases h : x₀ ∈ A
  · have hA : A = univ := eq_univ_of_forall fun y => by
      rw [Subsingleton.elim y x₀]; exact h
    rw [hA, measure_univ, measure_univ]
  · have hA : A = ∅ := eq_empty_of_forall_notMem fun y hy => h (by
      rwa [Subsingleton.elim y x₀] at hy)
    rw [hA, measure_empty, measure_empty]

theorem pointSlice_proba_eq_withDensity_inv_totalVol_of_mem {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    (μ₁ μ₂ : ProbabilityMeasure ((pointMetricFlow I).Slice t)) :
    (μ₁ : Measure ((pointMetricFlow I).Slice t)) =
    (((μ₂ : Measure ((pointMetricFlow I).Slice t)).withDensity
      (fun _ => ENNReal.ofReal euclideanZeroTotalVol)).withDensity
      (fun _ => ENNReal.ofReal euclideanZeroTotalVol⁻¹)) :=
  Measure.ext fun A hA => by
    rw [withDensity_apply _ hA, setLIntegral_const,
      withDensity_apply _ hA, setLIntegral_const, ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr euclideanZeroTotalVol_pos.le),
      inv_mul_cancel₀ euclideanZeroTotalVol_pos.ne', ENNReal.ofReal_one, one_mul]
    exact pointSlice_proba_measure_eq_of_mem ht μ₁ μ₂ A

/-- Canonical probability measure on `(pointMetricFlow I).Slice t` when $t \in I$. -/
abbrev pointSliceProba (I : Set ℝ) (t : ℝ) (ht : t ∈ I) :
    ProbabilityMeasure ((pointMetricFlow I).Slice t) :=
  (pointMetricFlow I).nu ⟨t, ht⟩ t ht le_rfl

/-- Concrete `RegularPointChart` for `pointMetricFlow (Iio 0)` at any point $x_0$. -/
abbrev pointIioZeroRegularPointChart (x₀ : (pointMetricFlow (Iio 0)).X) :
    RegularPointChart (pointMetricFlow (Iio 0)) 0 x₀ where
  model := euclideanSpaceTimeModel 0 RealTimeInterval.neg
  subinterval_I := Subset.rfl
  isOpenIn_I := ⟨Iio 0, isOpen_Iio, (inter_self (Iio 0)).symm⟩
  regular_dense := fun _ ht => subset_closure ht
  phi := fun _ t => pointIioZeroPoint t
  phiInv := fun x => (0, (pointMetricFlow (Iio 0)).tf x)
  U := univ
  U_eq := by
    ext x
    simp only [mem_univ, mem_ofPred_eq, true_iff]
    exact ⟨0, (pointMetricFlow (Iio 0)).tf x, x.2, pointIioZeroPoint_of_mem x⟩
  p₀ := 0
  t₀ := (pointMetricFlow (Iio 0)).tf x₀
  ht₀ := x₀.2
  phi_base := pointIioZeroPoint_of_mem x₀
  isNaturalOpen_U := (pointMetricFlow (Iio 0)).isNaturalOpen_univ
  left_inv := fun p t ht =>
    Prod.ext (Subsingleton.elim 0 p) (pointIioZeroPoint_tf_of_mem ht)
  right_inv := fun x _ => ⟨x.2, pointIioZeroPoint_of_mem x⟩
  naturalOpen_time_image := fun O hO => by
    have heq :
        {x : (pointMetricFlow (Iio 0)).X |
          x ∈ (univ : Set _) ∧ ((0 : EuclideanZero), (pointMetricFlow (Iio 0)).tf x).2 ∈ O} =
        {x : (pointMetricFlow (Iio 0)).X | (pointMetricFlow (Iio 0)).tf x ∈ O} := by
      ext x
      simp only [mem_ofPred_eq, mem_univ, true_and]
    rw [heq]
    exact isNaturalOpen_time_preimage (pointMetricFlow (Iio 0)) O hO
  isOpen_preimage := fun W hW => by
    let O : Set ℝ := {t : ℝ | t ∈ Iio (0 : ℝ) ∧ pointIioZeroPoint t ∈ W}
    have hO : IsOpen O := isOpen_of_isNaturalOpen_pointMetricFlow_IioZero W hW
    refine ⟨univ ×ˢ O, isOpen_univ.prod hO, fun _ t ht => ?_⟩
    simp only [O, mem_prod, mem_univ, true_and, mem_ofPred_eq]
    exact ⟨fun h => ⟨ht, h⟩, fun h => h.2⟩
  time_preserving := fun _ _ ht => pointIioZeroPoint_tf_of_mem ht
  local_isometry := fun t ht _ => by
    refine ⟨univ, isOpen_univ, mem_univ _, ?_, fun q₁ _ q₂ _ => ?_⟩
    · have himg :
          ((fun _ : EuclideanZero =>
            (⟨pointIioZeroPoint t, pointIioZeroPoint_tf_of_mem ht⟩ :
              (pointMetricFlow (Iio 0)).Slice t)) '' univ) = univ := by
        ext y
        simp only [mem_image, mem_univ, true_and, iff_true]
        have : Subsingleton ((pointMetricFlow (Iio 0)).Slice t) :=
          instSubsingletonPointSlice (Iio 0) t
        exact ⟨0, Subsingleton.elim _ y⟩
      rw [himg]
      exact isOpen_univ
    · rw [dist_self, ENNReal.ofReal_zero]
      exact (riemannianEDistOf_euclideanZero_eq_zero _ q₁ q₂).symm

theorem pointMetricFlow_IioZero_regularPartOfDim_zero :
    (pointMetricFlow (Iio 0)).regularPartOfDim 0 = univ :=
  eq_univ_of_forall fun x => ⟨pointIioZeroRegularPointChart x⟩

/-- Concrete `RegularSpacetimeData` for `pointMetricFlow (Iio 0)`. -/
abbrev pointIioZeroSpacetimeData :
    RegularSpacetimeData (pointMetricFlow (Iio 0)) 0 where
  regSet := univ
  regSet_eq := pointMetricFlow_IioZero_regularPartOfDim_zero.symm
  chartAt := fun x₀ _ => pointIioZeroRegularPointChart x₀
  chartAt_U_subset := fun _ _ => Subset.rfl
  sliceVolume := fun t ht =>
    (pointSliceProba (Iio 0) t ht : Measure ((pointMetricFlow (Iio 0)).Slice t)).withDensity
      (fun _ => ENNReal.ofReal euclideanZeroTotalVol)
  sliceVolume_chart := fun x₀ _ t ht A _ => by
    have : Subsingleton ((pointMetricFlow (Iio 0)).Slice t) :=
      instSubsingletonPointSlice (Iio 0) t
    by_cases h0 : (0 : EuclideanZero) ∈ A
    · have hA : A = univ := eq_univ_of_forall fun p => by
        rw [Subsingleton.elim p 0]; exact h0
      have himg :
          (((pointIioZeroRegularPointChart x₀).phiSlice t ht) '' A) = univ := by
        ext y
        simp only [mem_image, mem_univ, iff_true]
        exact ⟨0, h0, Subsingleton.elim _ y⟩
      rw [himg, hA, withDensity_apply _ MeasurableSet.univ, setLIntegral_const,
        measure_univ, mul_one]
      exact ofReal_euclideanZeroTotalVol
    · have hA : A = ∅ := by
        ext p
        simp only [mem_empty_iff_false, iff_false]
        intro hp
        rw [Subsingleton.elim p 0] at hp
        exact h0 hp
      subst hA
      simp
  rmNorm := fun _ => 0
  rmNorm_chart := fun _ _ p t _ => (euclideanSpaceTimeModel_rmNorm_zero 0 _ t p).symm
  ricNorm := fun _ => 0
  ricNorm_chart := fun _ _ p t _ => (euclideanSpaceTimeModel_ricNorm_zero 0 _ t p).symm
  scalarCurv := fun _ => 0
  scalarCurv_chart := fun _ _ p t _ => (euclideanSpaceTimeModel_scalar_zero 0 _ t p).symm
  survivesTo := fun _ s => s ∈ Iio (0 : ℝ)
  timeFlow := fun _ s => pointIioZeroPoint s
  survivesTo_self := fun x _ => ⟨x.2, pointIioZeroPoint_of_mem x⟩
  timeFlow_mem_and_tf := fun _ _ _ hs _ => ⟨mem_univ _, pointIioZeroPoint_tf_of_mem hs⟩
  timeFlow_chart := fun _ _ _ _ _ _ hs => ⟨hs, rfl⟩
  heatKernel := fun _ _ => euclideanZeroTotalVol⁻¹
  heatKernel_pos := fun _ _ _ _ => inv_pos.mpr euclideanZeroTotalVol_pos
  nu_compl_regSlice_zero := fun _ _ _ _ => by simp
  nu_restrict_eq_withDensity := fun x s hs hst => by
    have hreg : {y : (pointMetricFlow (Iio 0)).Slice s | y.1 ∈ (univ : Set _)} = univ :=
      eq_univ_of_forall fun y => mem_univ y.1
    rw [hreg, Measure.restrict_univ, Measure.restrict_univ]
    exact pointSlice_proba_eq_withDensity_inv_totalVol_of_mem hs
      ((pointMetricFlow (Iio 0)).nu x s hs hst.le)
      (pointSliceProba (Iio 0) s hs)
  heatKernel_conj_heat_eq := fun _ _ _ s _ _ => by
    refine ⟨contMDiff_const, fun _ => ?_⟩
    rw [laplacianAt_euclideanZero_eq_zero, euclideanSpaceTimeModel_scalar_zero,
      neg_zero, zero_mul, add_zero]
    exact hasDerivWithinAt_const s (Iio 0) euclideanZeroTotalVol⁻¹
  heatKernel_forward_heat_eq := fun _ _ _ _ t _ _ => by
    refine ⟨contMDiff_const, fun _ => ?_⟩
    rw [laplacianAt_euclideanZero_eq_zero]
    exact hasDerivWithinAt_const t (Iio 0) euclideanZeroTotalVol⁻¹

/-- Concrete `RegularSpacetimePairData` for `pointMetricFlowPair (Iio 0)`. -/
abbrev pointIioZeroSpacetimePairData :
    RegularSpacetimePairData (pointMetricFlowPair (Iio 0)) 0 where
  toRegularSpacetimeData := pointIioZeroSpacetimeData
  conjHeatDensity := fun _ => euclideanZeroTotalVol⁻¹
  hasConjHeatDensity := by
    refine ⟨fun _ _ _ => inv_pos.mpr euclideanZeroTotalVol_pos,
      fun t ht _ => ?_,
      fun t ht => ?_,
      fun _ _ t _ => ⟨contMDiff_const, fun _ => ?_⟩⟩
    · let μ₁ : ProbabilityMeasure ((pointMetricFlow (Iio 0)).Slice t) :=
        (pointMetricFlowPair (Iio 0)).mu t ht
      have hreg : pointIioZeroSpacetimeData.regSlice t = univ :=
        eq_univ_of_forall fun y => mem_univ y.1
      change ((μ₁ : Measure ((pointMetricFlow (Iio 0)).Slice t))
        (pointIioZeroSpacetimeData.regSlice t)ᶜ) = 0
      rw [hreg, compl_univ, measure_empty]
    · let μ₁ : ProbabilityMeasure ((pointMetricFlow (Iio 0)).Slice t) :=
        (pointMetricFlowPair (Iio 0)).mu t ht
      have hreg : pointIioZeroSpacetimeData.regSlice t = univ :=
        eq_univ_of_forall fun y => mem_univ y.1
      change ((μ₁ : Measure ((pointMetricFlow (Iio 0)).Slice t)).restrict
          (pointIioZeroSpacetimeData.regSlice t)) =
        ((pointIioZeroSpacetimeData.sliceVolume t ht).restrict
          (pointIioZeroSpacetimeData.regSlice t)).withDensity
          (fun _ => ENNReal.ofReal euclideanZeroTotalVol⁻¹)
      rw [hreg, Measure.restrict_univ, Measure.restrict_univ]
      exact pointSlice_proba_eq_withDensity_inv_totalVol_of_mem ht μ₁
        (pointSliceProba (Iio 0) t ht)
    · rw [laplacianAt_euclideanZero_eq_zero, euclideanSpaceTimeModel_scalar_zero,
        neg_zero, zero_mul, add_zero]
      exact hasDerivWithinAt_const t (Iio 0 ∩ Iio 0) euclideanZeroTotalVol⁻¹

/-- `pointMetricFlowPair (Iio 0)` satisfies the repaired `IsClosedRicciFlowPairRepresentation 0`. -/
theorem isClosedRicciFlowPairRepresentation_pointIioZero :
    IsClosedRicciFlowPairRepresentation 0
      (pointMetricFlowPair (Iio 0)) pointIioZeroSpacetimePairData := by
  let x₀ : (pointMetricFlowPair (Iio 0)).X.X := ⟨-1, by simp⟩
  have hreg_eq : (univ : Set (pointMetricFlowPair (Iio 0)).X.X) =
      {x : (pointMetricFlowPair (Iio 0)).X.X | (pointMetricFlowPair (Iio 0)).X.tf x ≠ 0} :=
    (eq_univ_of_forall fun x => (mem_Iio.mp x.2).ne).symm
  have hD_eq : Iio (0 : ℝ) = (pointMetricFlowPair (Iio 0)).X.I \ {0} := by
    ext t
    change t < 0 ↔ t < 0 ∧ t ≠ 0
    exact ⟨fun ht => ⟨ht, ht.ne⟩, fun h => h.1⟩
  refine ⟨hreg_eq, pointMetricFlow_isHConcentrated_any (Iio 0) (hnConcentrationConst 0),
    x₀, mem_univ x₀, inferInstance, inferInstance, hD_eq, rfl, fun t ht => ?_⟩
  have hsub : Subsingleton ((pointMetricFlowPair (Iio 0)).X.Slice t) :=
    instSubsingletonPointSlice (Iio 0) t
  refine ⟨⟨fun p₁ p₂ _ => Subsingleton.elim p₁ p₂, fun y => ⟨0, hsub.elim _ y⟩⟩, fun p₁ p₂ => ?_⟩
  have hdist :
      @dist ((pointMetricFlowPair (Iio 0)).X.Slice t)
        ((pointMetricFlowPair (Iio 0)).X.metric t).toDist
        ((pointIioZeroSpacetimePairData.chartAt x₀ (mem_univ x₀)).phiSlice t ht p₁)
        ((pointIioZeroSpacetimePairData.chartAt x₀ (mem_univ x₀)).phiSlice t ht p₂) = 0 := by
    rw [hsub.elim
      ((pointIioZeroSpacetimePairData.chartAt x₀ (mem_univ x₀)).phiSlice t ht p₁)
      ((pointIioZeroSpacetimePairData.chartAt x₀ (mem_univ x₀)).phiSlice t ht p₂)]
    exact @dist_self ((pointMetricFlowPair (Iio 0)).X.Slice t)
      ((pointMetricFlowPair (Iio 0)).X.metric t).toPseudoMetricSpace _
  rw [hdist, ENNReal.ofReal_zero]
  exact (riemannianEDistOf_euclideanZero_eq_zero _ p₁ p₂).symm

/-- For every $\tau > 0$, `pointIioZeroSpacetimePairData.pairNashEntropy 0 τ` equals
$\log c_0 = \mathrm{Real.log}\,\mathrm{euclideanZeroTotalVol}$. -/
theorem pointIioZero_pairNashEntropy_eq {τ : ℝ} (hτ : 0 < τ) :
    pointIioZeroSpacetimePairData.pairNashEntropy 0 τ =
      Real.log euclideanZeroTotalVol := by
  unfold RegularSpacetimePairData.pairNashEntropy
  dsimp only
  have hs_mem : (0 : ℝ) - τ ∈ (pointMetricFlowPair (Iio 0)).X.I := by
    change (0 : ℝ) - τ < 0
    linarith
  have hcond : (0 : ℝ) - τ ∈ (pointMetricFlowPair (Iio 0)).X.I ∧ 0 < τ := ⟨hs_mem, hτ⟩
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  have hreg :
      pointIioZeroSpacetimePairData.toRegularSpacetimeData.regSlice (0 - τ) = univ :=
    eq_univ_of_forall fun y => mem_univ y.1
  rw [hreg, Measure.restrict_univ]
  simp only [Nat.cast_zero, zero_div, Real.rpow_zero, one_mul, sub_zero]
  rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
    one_smul, Real.log_inv, neg_neg]

open Classical in
/-- Complete non-vacuity witness for the repaired `IsGeneralNoncollapsedSmoothFLimit` on `Iio 0`. -/
theorem isGeneralNoncollapsedSmoothFLimit_pointIioZero :
    IsGeneralNoncollapsedSmoothFLimit 0
      (fun _ : ℕ => pointMetricFlowPair (Iio 0))
      (pointMetricFlowPair (Iio 0))
      (SeqPairCorrespondence.reflOver (pointMetricFlowPair (Iio 0))) ∅
      (fun _ : ℕ => pointIioZeroSpacetimePairData)
      pointIioZeroSpacetimePairData where
  closed_flow_seq := fun _ => isClosedRicciFlowPairRepresentation_pointIioZero
  fullyDefined_seq := fun _ => rfl
  leftOpen_seq := fun _ =>
    ⟨ordConnected_Iio, fun t ht => ⟨t - 1, by change t - 1 < 0; linarith [mem_Iio.mp ht],
      by linarith⟩⟩
  subset_Iio_zero_seq := fun _ => Subset.rfl
  lub_I_seq := fun _ => isLUB_Iio_zero
  fullyDefined_lim := rfl
  leftOpen_lim :=
    ⟨ordConnected_Iio, fun t ht => ⟨t - 1, by change t - 1 < 0; linarith [mem_Iio.mp ht],
      by linarith⟩⟩
  subset_Iio_zero_lim := Subset.rfl
  lub_I_lim := isLUB_Iio_zero
  zero_not_mem_I_lim := fun h : (0 : ℝ) < 0 => lt_irrefl 0 h
  tendsto_var_zero := fun _ => by
    have hev :
        (fun t : ℝ =>
          if ht : t ∈ (pointMetricFlowPair (Iio 0)).X.I then
            DifferentialGeometry.variance
              ((pointMetricFlowPair (Iio 0)).mu t ht)
              ((pointMetricFlowPair (Iio 0)).mu t ht)
          else 0) =ᶠ[𝓝[<] 0] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ∈ (pointMetricFlowPair (Iio 0)).X.I := ht
      rw [dite_eq_left_of_eq_true (eq_true ht')]
      exact variance_dirac_self (pointSliceElem (Iio 0) t ht')
    exact tendsto_const_nhds.congr' hev.symm
  fConverges := fConvergesOnCompactIntervalsWithin_const_empty (pointMetricFlowPair (Iio 0)) rfl
  hConcentrated_lim := pointMetricFlow_isHConcentrated_any (Iio 0) (hnConcentrationConst 0)
  regSet_lim_eq := pointMetricFlow_IioZero_regularPartOfDim_zero.symm
  noncollapsed := by
    refine ⟨1, |Real.log euclideanZeroTotalVol| + 1, zero_lt_one, by positivity,
      by change (-(1 : ℝ)) < 0; norm_num,
      fun _ => ⟨zero_lt_one, by positivity, by change (0 : ℝ) - 1 < 0; norm_num, ?_⟩⟩
    rw [pointIioZero_pairNashEntropy_eq zero_lt_one]
    linarith [neg_abs_le (Real.log euclideanZeroTotalVol)]

/-! ### 3D. Pointed-at-$0$ non-vacuity witness on `Iic 0` for repaired
`IsNoncollapsedSmoothFLimit` -/

/-- The pointed 0D Euclidean metric flow pair over $(-\infty, 0] = \mathrm{Iic}\,0$. -/
abbrev pointIicZeroFlowPair : MetricFlowPair.{0} :=
  pointMetricFlowPair (Iic 0)

/-- Totalized point constructor in `pointIicZeroFlowPair.X.X`. -/
def pointIicZeroPoint (t : ℝ) : pointIicZeroFlowPair.X.X :=
  if ht : t ∈ Iic (0 : ℝ) then ⟨t, ht⟩ else ⟨-1, by simp⟩

@[simp]
theorem pointIicZeroPoint_eq_of_mem {t : ℝ} (ht : t ∈ Iic (0 : ℝ)) :
    pointIicZeroPoint t = ⟨t, ht⟩ := by
  unfold pointIicZeroPoint
  exact dite_eq_left_of_eq_true (eq_true ht)

@[simp]
theorem pointIicZeroPoint_tf_of_mem {t : ℝ} (ht : t ∈ Iic (0 : ℝ)) :
    pointIicZeroFlowPair.X.tf (pointIicZeroPoint t) = t := by
  rw [pointIicZeroPoint_eq_of_mem ht]
  rfl

@[simp]
theorem pointIicZeroPoint_of_mem (x : pointIicZeroFlowPair.X.X) :
    pointIicZeroPoint (pointIicZeroFlowPair.X.tf x) = x :=
  pointIicZeroPoint_eq_of_mem x.2

/-- Every natural-open subset $W$ of `pointIicZeroFlowPair.X` restricts on negative times to an
open subset $\{t \in \mathrm{Iio}\,0 \mid \mathrm{pointIicZeroPoint}\,t \in W\} \subseteq
(-\infty, 0)$. -/
theorem isOpen_neg_of_isNaturalOpen_pointMetricFlow_IicZero
    (W : Set pointIicZeroFlowPair.X.X)
    (hW : pointIicZeroFlowPair.X.IsNaturalOpen W) :
    IsOpen {t : ℝ | t ∈ Iio (0 : ℝ) ∧ pointIicZeroPoint t ∈ W} := by
  rw [Metric.isOpen_iff]
  intro t ⟨ht_neg, htW⟩
  have ht_le : t ∈ Iic (0 : ℝ) := Iio_subset_Iic_self ht_neg
  rw [pointIicZeroPoint_eq_of_mem ht_le] at htW
  obtain ⟨r, hr, hball⟩ := hW ⟨t, ht_le⟩ htW
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have ht_lt : t < 0 := ht_neg
  let δ : ℝ := min (r ^ 2) (-t / 2)
  have hδ : 0 < δ := lt_min hr2 (by linarith)
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have habs : |s - t| < δ := hs
  rw [abs_sub_lt_iff] at habs
  have hδ_le_r2 : δ ≤ r ^ 2 := min_le_left _ _
  have hδ_le_t : δ ≤ -t / 2 := min_le_right _ _
  have hs_neg : s ∈ Iio (0 : ℝ) := by
    change s < 0
    linarith [habs.1]
  have hs_le : s ∈ Iic (0 : ℝ) := Iio_subset_Iic_self hs_neg
  refine ⟨hs_neg, ?_⟩
  rw [pointIicZeroPoint_eq_of_mem hs_le]
  have htr2_le : t - r ^ 2 ∈ Iic (0 : ℝ) := by
    change t - r ^ 2 ≤ 0
    linarith
  apply hball r ⟨hr, le_rfl⟩ htr2_le
  have hIcc : s ∈ Icc (t - r ^ 2) (t + r ^ 2) :=
    ⟨by linarith [habs.2], by linarith [habs.1]⟩
  refine ⟨hIcc, htr2_le, sub_le_self t hr2.le, hIcc.1, ?_⟩
  change wassersteinOne
    (diracProba (pointSliceElem (Iic 0) (t - r ^ 2) htr2_le))
    (diracProba (pointSliceElem (Iic 0) (t - r ^ 2) htr2_le)) < ENNReal.ofReal r
  rw [wassersteinOne_self]
  exact ENNReal.ofReal_pos.mpr hr

/-- Canonical probability measure on `pointIicZeroFlowPair.X.Slice t` for
$t \in \mathrm{Iic}\,0$. -/
abbrev pointIicZeroSliceProba (t : ℝ) (ht : t ∈ Iic (0 : ℝ)) :
    ProbabilityMeasure (pointIicZeroFlowPair.X.Slice t) :=
  pointIicZeroFlowPair.X.nu ⟨t, ht⟩ t ht le_rfl

/-- Any two conjugate heat kernel measures of the point flow `pointIicZeroFlowPair` at a common
earlier time are equal, so their `W_1` distance is zero. -/
theorem wassersteinOne_pointIicZero_nu_lt {s r : ℝ} (hs : s ∈ Iic (0 : ℝ)) (hr : 0 < r)
    (x y : pointIicZeroFlowPair.X.X) (hx : s ≤ pointIicZeroFlowPair.X.tf x)
    (hy : s ≤ pointIicZeroFlowPair.X.tf y) :
    wassersteinOne (pointIicZeroFlowPair.X.nu x s hs hx)
      (pointIicZeroFlowPair.X.nu y s hs hy) < ENNReal.ofReal r := by
  have hsame : pointIicZeroFlowPair.X.nu x s hs hx =
      pointIicZeroFlowPair.X.nu y s hs hy := by
    ext A hA
    exact pointSlice_proba_measure_eq_of_mem hs _ _ A
  rw [hsame, wassersteinOne_self]
  exact ENNReal.ofReal_pos.mpr hr

/-- Concrete `RegularPointChart` on `pointIicZeroFlowPair.X` at any point $x_0$ with
$\mathfrak{t}(x_0) \neq 0$ (i.e. $\mathfrak{t}(x_0) < 0$), with open chart domain
$U = \{x \mid \mathfrak{t}(x) \neq 0\}$. -/
abbrev pointIicZeroRegularPointChart (x₀ : pointIicZeroFlowPair.X.X)
    (hx₀ : pointIicZeroFlowPair.X.tf x₀ ≠ 0) :
    RegularPointChart pointIicZeroFlowPair.X 0 x₀ where
  model := euclideanSpaceTimeModel 0 RealTimeInterval.neg
  subinterval_I := Iio_subset_Iic_self
  isOpenIn_I := ⟨Iio 0, isOpen_Iio, (inter_eq_right.mpr Iio_subset_Iic_self).symm⟩
  regular_dense := fun _ ht => subset_closure ht
  phi := fun _ t => pointIicZeroPoint t
  phiInv := fun x => (0, pointIicZeroFlowPair.X.tf x)
  U := {x : pointIicZeroFlowPair.X.X | pointIicZeroFlowPair.X.tf x ≠ 0}
  U_eq := by
    ext x
    simp only [mem_ofPred_eq]
    constructor
    · intro hne
      have hlt : pointIicZeroFlowPair.X.tf x ∈ Iio (0 : ℝ) :=
        lt_of_le_of_ne x.2 hne
      exact ⟨0, pointIicZeroFlowPair.X.tf x, hlt, pointIicZeroPoint_of_mem x⟩
    · rintro ⟨_, t, ht, rfl⟩
      rw [pointIicZeroPoint_tf_of_mem (Iio_subset_Iic_self ht)]
      exact (mem_Iio.mp ht).ne
  p₀ := 0
  t₀ := pointIicZeroFlowPair.X.tf x₀
  ht₀ := lt_of_le_of_ne x₀.2 hx₀
  phi_base := pointIicZeroPoint_of_mem x₀
  isNaturalOpen_U :=
    isNaturalOpen_time_preimage pointIicZeroFlowPair.X {t : ℝ | t ≠ 0} isOpen_ne
  left_inv := fun p t ht =>
    Prod.ext (Subsingleton.elim 0 p) (pointIicZeroPoint_tf_of_mem (Iio_subset_Iic_self ht))
  right_inv := fun x hx => ⟨lt_of_le_of_ne x.2 hx, pointIicZeroPoint_of_mem x⟩
  naturalOpen_time_image := fun O hO =>
    isNaturalOpen_time_preimage pointIicZeroFlowPair.X ({t : ℝ | t ≠ 0} ∩ O)
      (isOpen_ne.inter hO)
  isOpen_preimage := fun W hW => by
    let O : Set ℝ := {t : ℝ | t ∈ Iio (0 : ℝ) ∧ pointIicZeroPoint t ∈ W}
    have hO : IsOpen O := isOpen_neg_of_isNaturalOpen_pointMetricFlow_IicZero W hW
    refine ⟨univ ×ˢ O, isOpen_univ.prod hO, fun _ t ht => ?_⟩
    simp only [O, mem_prod, mem_univ, true_and, mem_ofPred_eq]
    exact ⟨fun h => ⟨ht, h⟩, fun h => h.2⟩
  time_preserving := fun _ _ ht => pointIicZeroPoint_tf_of_mem (Iio_subset_Iic_self ht)
  local_isometry := fun t ht _ => by
    refine ⟨univ, isOpen_univ, mem_univ _, ?_, fun q₁ _ q₂ _ => ?_⟩
    · have himg :
          ((fun _ : EuclideanZero =>
            (⟨pointIicZeroPoint t,
              pointIicZeroPoint_tf_of_mem (Iio_subset_Iic_self ht)⟩ :
              pointIicZeroFlowPair.X.Slice t)) '' univ) = univ := by
        ext y
        simp only [mem_image, mem_univ, true_and, iff_true]
        have : Subsingleton (pointIicZeroFlowPair.X.Slice t) :=
          instSubsingletonPointSlice (Iic 0) t
        exact ⟨0, Subsingleton.elim _ y⟩
      rw [himg]
      exact isOpen_univ
    · rw [dist_self, ENNReal.ofReal_zero]
      exact (riemannianEDistOf_euclideanZero_eq_zero _ q₁ q₂).symm

/-- The static $0$-dimensional Euclidean Ricci flow model on the half-open-closed interval
$\mathrm{Iic}\,0 = (-\infty, 0]$, with carrier `Iic 0` and regular times `Iio 0`. -/
abbrev pointIicZeroEndpointModel : RiemannianSpaceTimeModel.{0} 0 :=
  euclideanSpaceTimeModel 0 (RealTimeInterval.infiniteClosed 0 0 le_rfl)

/-- Concrete endpoint chart at the final slice: a `RegularPointChart` on `pointIicZeroFlowPair.X`
whose time carrier is the whole interval $\mathrm{Iic}\,0$, including $t = 0$.  Its existence
is the relative-open repair of `RegularPointChart` (Bamler, arXiv:2008.09298v2, Definition 9.11,
line 4952: $I'$ is a neighborhood of $\mathfrak{t}(x)$ in $I$, not necessarily open in
$\mathbb{R}$). -/
abbrev pointIicZeroEndpointRegularPointChart
    (x₀ : pointIicZeroFlowPair.X.X) :
    RegularPointChart pointIicZeroFlowPair.X 0 x₀ where
  model := pointIicZeroEndpointModel
  subinterval_I := fun _ ht => ht
  isOpenIn_I := ⟨univ, isOpen_univ, by
    rw [inter_univ]
    rfl⟩
  regular_dense := by
    intro t ht
    change t ∈ closure (Iio (0 : ℝ))
    rw [closure_Iio]
    exact ht
  phi := fun _ t => pointIicZeroPoint t
  phiInv := fun x => (0, pointIicZeroFlowPair.X.tf x)
  U := univ
  U_eq := by
    ext x
    simp only [mem_univ, mem_ofPred_eq, true_iff]
    exact ⟨0, pointIicZeroFlowPair.X.tf x, x.2, pointIicZeroPoint_eq_of_mem x.2⟩
  p₀ := 0
  t₀ := pointIicZeroFlowPair.X.tf x₀
  ht₀ := x₀.2
  phi_base := pointIicZeroPoint_eq_of_mem x₀.2
  isNaturalOpen_U := pointIicZeroFlowPair.X.isNaturalOpen_univ
  left_inv := fun p t ht =>
    Prod.ext (Subsingleton.elim 0 p) (pointIicZeroPoint_tf_of_mem ht)
  right_inv := fun x _ => ⟨x.2, pointIicZeroPoint_eq_of_mem x.2⟩
  naturalOpen_time_image := fun O hO => by
    have heq : {x : pointIicZeroFlowPair.X.X |
        x ∈ (univ : Set _) ∧ pointIicZeroFlowPair.X.tf x ∈ O} =
        {x : pointIicZeroFlowPair.X.X | pointIicZeroFlowPair.X.tf x ∈ O} := by
      ext x
      simp
    rw [heq]
    exact isNaturalOpen_time_preimage pointIicZeroFlowPair.X O hO
  isOpen_preimage := fun W hW => by
    let Tsub : Set (Iic (0 : ℝ)) := {t | pointIicZeroPoint t.1 ∈ W}
    have hTsub : IsOpen Tsub := by
      rw [isOpen_iff_mem_nhds]
      intro t htW
      change pointIicZeroPoint t.1 ∈ W at htW
      by_cases ht_neg : t.1 < 0
      · have hOpen := isOpen_neg_of_isNaturalOpen_pointMetricFlow_IicZero W hW
        have htmem : t.1 ∈ {s : ℝ | s ∈ Iio 0 ∧ pointIicZeroPoint s ∈ W} :=
          ⟨ht_neg, htW⟩
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hOpen t.1 htmem
        have hpre : (Subtype.val ⁻¹' Metric.ball t.1 δ) ∈ 𝓝 t :=
          continuous_subtype_val.continuousAt.preimage_mem_nhds
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
        refine Filter.mem_of_superset hpre ?_
        intro u hu
        exact (hball hu).2
      · have ht0 : t.1 = 0 := le_antisymm t.2 (le_of_not_gt ht_neg)
        have htW0 : pointIicZeroPoint (0 : ℝ) ∈ W := by
          simpa [ht0] using htW
        obtain ⟨r, hr, hball⟩ := hW (pointIicZeroPoint 0) htW0
        have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
        have hpre : (Subtype.val ⁻¹' Metric.ball (0 : ℝ) (r ^ 2)) ∈ 𝓝 t :=
          continuous_subtype_val.continuousAt.preimage_mem_nhds
            (Metric.isOpen_ball.mem_nhds (by
              simpa [ht0] using Metric.mem_ball_self (x := (0 : ℝ)) hr2))
        refine Filter.mem_of_superset hpre ?_
        intro u hu
        have hu_abs : |u.1| < r ^ 2 := by
          simpa [Real.dist_eq] using hu
        have hsI : (0 : ℝ) - r ^ 2 ∈ Iic (0 : ℝ) := by
          change 0 - r ^ 2 ≤ 0
          nlinarith [sq_nonneg r]
        have htf0 : pointIicZeroFlowPair.X.tf (pointIicZeroPoint 0) = 0 :=
          pointIicZeroPoint_tf_of_mem (by simp)
        have hsI' : pointIicZeroFlowPair.X.tf (pointIicZeroPoint 0) - r ^ 2 ∈
            pointIicZeroFlowPair.X.I := by
          rw [htf0]
          change 0 - r ^ 2 ≤ 0
          nlinarith [sq_nonneg r]
        have hmem := hball r ⟨hr, le_rfl⟩ hsI'
        apply hmem
        have htfu : pointIicZeroFlowPair.X.tf (pointIicZeroPoint u.1) = u.1 :=
          pointIicZeroPoint_tf_of_mem u.2
        simp only [MetricFlow.pStarBall, MetricFlow.pStarNbhd, mem_ofPred_eq, htf0, htfu]
        refine ⟨?_, hsI, ?_, ?_, ?_⟩
        · exact ⟨by linarith [neg_abs_le u.1],
            by linarith [(abs_lt.mp hu_abs).2]⟩
        · nlinarith [sq_nonneg r]
        · linarith [neg_abs_le u.1]
        · exact wassersteinOne_pointIicZero_nu_lt hsI' hr
            (pointIicZeroPoint 0) (pointIicZeroPoint u.1)
            (by linarith [sq_nonneg r])
            (by
              rw [htf0, htfu]
              linarith [neg_abs_le u.1])
    obtain ⟨O, hO, hOT⟩ := isOpen_induced_iff.mp hTsub
    refine ⟨univ ×ˢ O, isOpen_univ.prod hO, fun p t ht => ?_⟩
    have hiff : (⟨t, ht⟩ : Iic (0 : ℝ)) ∈ Tsub ↔ t ∈ O := by
      rw [← hOT]
      rfl
    simp only [mem_prod, mem_univ, true_and]
    exact hiff
  time_preserving := fun _ _ ht => pointIicZeroPoint_tf_of_mem ht
  local_isometry := fun t ht _ => by
    refine ⟨univ, isOpen_univ, mem_univ _, ?_, fun q₁ _ q₂ _ => ?_⟩
    · have himg :
          ((fun _ : EuclideanZero =>
            (⟨pointIicZeroPoint t,
              pointIicZeroPoint_tf_of_mem ht⟩ :
              pointIicZeroFlowPair.X.Slice t)) '' univ) = univ := by
        ext y
        simp only [mem_image, mem_univ, true_and, iff_true]
        have : Subsingleton (pointIicZeroFlowPair.X.Slice t) :=
          instSubsingletonPointSlice (Iic 0) t
        exact ⟨0, Subsingleton.elim _ y⟩
      rw [himg]
      exact isOpen_univ
    · rw [dist_self, ENNReal.ofReal_zero]
      exact (riemannianEDistOf_euclideanZero_eq_zero _ q₁ q₂).symm

/-- On `pointIicZeroFlowPair.X`, the $0$-dimensional regular part is all of
$\mathrm{Iic}\,0 = (-\infty, 0]$, including the final slice $t = 0$. -/
theorem pointMetricFlow_IicZero_regularPartOfDim_zero :
    pointIicZeroFlowPair.X.regularPartOfDim 0 = univ :=
  eq_univ_of_forall fun x => ⟨pointIicZeroEndpointRegularPointChart x⟩

/-- Positive regression witness: the final time-zero slice of `pointIicZeroFlowPair.X` **is**
regular (its point lies in `regularPartOfDim 0`), because the endpoint chart above has time
carrier `Iic 0`. -/
theorem pointIicZero_zero_mem_regularPartOfDim_zero :
    pointIicZeroPoint 0 ∈ pointIicZeroFlowPair.X.regularPartOfDim 0 := by
  rw [pointMetricFlow_IicZero_regularPartOfDim_zero]
  exact mem_univ _

/-- Concrete `RegularSpacetimeData` for the pointed flow `pointIicZeroFlowPair.X`, now with
regular set all of `(-\infty, 0]`. -/
abbrev pointIicZeroSpacetimeData :
    RegularSpacetimeData pointIicZeroFlowPair.X 0 where
  regSet := univ
  regSet_eq := pointMetricFlow_IicZero_regularPartOfDim_zero.symm
  chartAt := fun x₀ _ => pointIicZeroEndpointRegularPointChart x₀
  chartAt_U_subset := fun _ _ => Subset.rfl
  sliceVolume := fun t ht =>
    (pointIicZeroSliceProba t ht : Measure (pointIicZeroFlowPair.X.Slice t)).withDensity
      (fun _ => ENNReal.ofReal euclideanZeroTotalVol)
  sliceVolume_chart := fun x₀ _ t ht A _ => by
    have : Subsingleton (pointIicZeroFlowPair.X.Slice t) :=
      instSubsingletonPointSlice (Iic 0) t
    by_cases h0 : (0 : EuclideanZero) ∈ A
    · have hA : A = univ := eq_univ_of_forall fun p => by
        rw [Subsingleton.elim p 0]; exact h0
      have himg :
          (((pointIicZeroEndpointRegularPointChart x₀).phiSlice t ht) '' A) = univ := by
        ext y
        simp only [mem_image, mem_univ, iff_true]
        exact ⟨0, h0, Subsingleton.elim _ y⟩
      rw [himg, hA, withDensity_apply _ MeasurableSet.univ, setLIntegral_const,
        measure_univ, mul_one]
      exact ofReal_euclideanZeroTotalVol
    · have hA : A = ∅ := by
        ext p
        simp only [mem_empty_iff_false, iff_false]
        intro hp
        rw [Subsingleton.elim p 0] at hp
        exact h0 hp
      subst hA
      simp
  rmNorm := fun _ => 0
  rmNorm_chart := fun _ _ p t _ => (euclideanSpaceTimeModel_rmNorm_zero 0 _ t p).symm
  ricNorm := fun _ => 0
  ricNorm_chart := fun _ _ p t _ => (euclideanSpaceTimeModel_ricNorm_zero 0 _ t p).symm
  scalarCurv := fun _ => 0
  scalarCurv_chart := fun _ _ p t _ => (euclideanSpaceTimeModel_scalar_zero 0 _ t p).symm
  survivesTo := fun _ s => s ∈ Iic (0 : ℝ)
  timeFlow := fun _ s => pointIicZeroPoint s
  survivesTo_self := fun x _ => ⟨x.2, pointIicZeroPoint_eq_of_mem x.2⟩
  timeFlow_mem_and_tf := fun _ _ s _ hs => by
    exact ⟨mem_univ _, pointIicZeroPoint_tf_of_mem hs⟩
  timeFlow_chart := fun _ _ _ _ _ _ hs => ⟨hs, rfl⟩
  heatKernel := fun _ _ => euclideanZeroTotalVol⁻¹
  heatKernel_pos := fun _ _ _ _ => inv_pos.mpr euclideanZeroTotalVol_pos
  nu_compl_regSlice_zero := fun _ _ _ _ => by simp
  nu_restrict_eq_withDensity := fun x s hs hst => by
    have hreg :
        {y : pointIicZeroFlowPair.X.Slice s |
          y.1 ∈ (univ : Set pointIicZeroFlowPair.X.X)} = univ :=
      eq_univ_of_forall fun y => mem_univ y.1
    rw [hreg, Measure.restrict_univ, Measure.restrict_univ]
    exact pointSlice_proba_eq_withDensity_inv_totalVol_of_mem hs
      (pointIicZeroFlowPair.X.nu x s hs hst.le)
      (pointIicZeroSliceProba s hs)
  heatKernel_conj_heat_eq := fun _ _ _ s _ _ => by
    refine ⟨contMDiff_const, fun _ => ?_⟩
    rw [laplacianAt_euclideanZero_eq_zero, euclideanSpaceTimeModel_scalar_zero,
      neg_zero, zero_mul, add_zero]
    exact hasDerivWithinAt_const s (Iic 0) euclideanZeroTotalVol⁻¹
  heatKernel_forward_heat_eq := fun _ _ _ _ t _ _ => by
    refine ⟨contMDiff_const, fun _ => ?_⟩
    rw [laplacianAt_euclideanZero_eq_zero]
    exact hasDerivWithinAt_const t (Iic 0) euclideanZeroTotalVol⁻¹

/-- Concrete `RegularSpacetimePairData` for the pointed flow `pointIicZeroFlowPair`, with
regular set all of `(-\infty, 0]`. -/
abbrev pointIicZeroSpacetimePairData :
    RegularSpacetimePairData pointIicZeroFlowPair 0 where
  toRegularSpacetimeData := pointIicZeroSpacetimeData
  conjHeatDensity := fun _ => euclideanZeroTotalVol⁻¹
  hasConjHeatDensity := by
    refine ⟨fun _ _ _ => inv_pos.mpr euclideanZeroTotalVol_pos,
      fun t ht _ => ?_,
      fun t ht => ?_,
      fun _ _ t _ => ⟨contMDiff_const, fun _ => ?_⟩⟩
    · have hreg : pointIicZeroSpacetimeData.regSlice t = univ := by
        ext y
        constructor
        · intro _; exact mem_univ y
        · intro _; exact mem_univ y.1
      change ((pointIicZeroFlowPair.mu t ht : Measure (pointIicZeroFlowPair.X.Slice t))
        (pointIicZeroSpacetimeData.regSlice t)ᶜ) = 0
      rw [hreg, compl_univ, measure_empty]
    · have hreg : pointIicZeroSpacetimeData.regSlice t = univ := by
        ext y
        constructor
        · intro _; exact mem_univ y
        · intro _; exact mem_univ y.1
      change ((pointIicZeroFlowPair.mu t ht : Measure (pointIicZeroFlowPair.X.Slice t)).restrict
          (pointIicZeroSpacetimeData.regSlice t)) =
        ((pointIicZeroSpacetimeData.sliceVolume t ht).restrict
          (pointIicZeroSpacetimeData.regSlice t)).withDensity
          (fun _ => ENNReal.ofReal euclideanZeroTotalVol⁻¹)
      rw [hreg, Measure.restrict_univ, Measure.restrict_univ]
      exact pointSlice_proba_eq_withDensity_inv_totalVol_of_mem ht
        (pointIicZeroFlowPair.mu t ht)
        (pointIicZeroSliceProba t ht)
    · rw [laplacianAt_euclideanZero_eq_zero, euclideanSpaceTimeModel_scalar_zero,
        neg_zero, zero_mul, add_zero]
      have hset : pointIicZeroFlowPair.X.I ∩
          (RealTimeInterval.infiniteClosed 0 0 le_rfl).carrier = Iic (0 : ℝ) := by
        ext s
        exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
      rw [hset]
      exact hasDerivWithinAt_const t (Iic (0 : ℝ)) euclideanZeroTotalVol⁻¹

/-- Positive final-slice regression: the time-zero slice of `pointIicZeroSpacetimePairData` is
regular, i.e. `t = 0` belongs to `R.regSet`. -/
@[simp]
theorem pointIicZero_zero_mem_regSet :
    pointIicZeroPoint 0 ∈ pointIicZeroSpacetimeData.regSet := by
  change pointIicZeroPoint 0 ∈ (univ : Set pointIicZeroFlowPair.X.X)
  exact mem_univ _

/-- The time-zero slice of the pair data is also regular. -/
@[simp]
theorem pointIicZero_zero_mem_pairRegSet :
    pointIicZeroPoint 0 ∈ pointIicZeroSpacetimePairData.regSet :=
  pointIicZero_zero_mem_regSet

/-- The original Section 2.1 closed-flow predicate excludes the final slice `t = 0`; after the
relative-open repair the point flow on `Iic 0` has regular final slice `t = 0`, so the original
predicate cannot hold for this data.  This records the incompatibility instead of silently
weakening the shared predicate. -/
theorem not_isClosedRicciFlowPairRepresentation_pointIicZero :
    ¬ IsClosedRicciFlowPairRepresentation 0 pointIicZeroFlowPair
        pointIicZeroSpacetimePairData := by
  intro h
  have h0 : pointIicZeroPoint 0 ∈ pointIicZeroSpacetimePairData.regSet :=
    pointIicZero_zero_mem_pairRegSet
  rw [h.1] at h0
  exact h0 (pointIicZeroPoint_tf_of_mem (by change (0 : ℝ) ≤ 0; norm_num))

/-- For every $\tau > 0$, `pointIicZeroSpacetimePairData.pairNashEntropy 0 τ` equals
$\log c_0 = \mathrm{Real.log}\,\mathrm{euclideanZeroTotalVol}$. -/
theorem pointIicZero_pairNashEntropy_eq {τ : ℝ} (hτ : 0 < τ) :
    pointIicZeroSpacetimePairData.pairNashEntropy 0 τ =
      Real.log euclideanZeroTotalVol := by
  unfold RegularSpacetimePairData.pairNashEntropy
  dsimp only
  have hs_mem : (0 : ℝ) - τ ∈ pointIicZeroFlowPair.X.I := by
    change (0 : ℝ) - τ ≤ 0
    linarith
  have hcond : (0 : ℝ) - τ ∈ pointIicZeroFlowPair.X.I ∧ 0 < τ := ⟨hs_mem, hτ⟩
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  have hreg :
      pointIicZeroSpacetimePairData.toRegularSpacetimeData.regSlice (0 - τ) = univ :=
    eq_univ_of_forall fun y => mem_univ y.1
  rw [hreg, Measure.restrict_univ]
  simp only [Nat.cast_zero, zero_div, Real.rpow_zero, one_mul, sub_zero]
  rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
    one_smul, Real.log_inv, neg_neg]

/-- `pointIicZeroFlowPair.IsPointedAtMax {0} 0` holds unconditionally. -/
theorem isPointedAtMax_pointIicZero :
    pointIicZeroFlowPair.IsPointedAtMax {0} 0 where
  isGreatest_I := isGreatest_Iic
  mem_J := mem_singleton 0
  fullyDefined := singleton_subset_iff.mpr (by change (0 : ℝ) ≤ 0; norm_num)
  nonempty_slice := ⟨pointSliceElem (Iic 0) 0 (by change (0 : ℝ) ≤ 0; norm_num)⟩
  subsingleton_slice := instSubsingletonPointSlice (Iic 0) 0

section TerminalKernelPairSanity

universe uE uH

local instance instMeasurableSpaceOfTopologicalSpace {α : Type*} [TopologicalSpace α] :
    MeasurableSpace α :=
  borel α

local instance instBorelSpaceOfTopologicalSpace {α : Type*} [TopologicalSpace α] :
    BorelSpace α :=
  ⟨rfl⟩

/-!
### 3E. Sanity checks for the repaired Black Box 2 pair identification

The predicate `IsTerminalKernelPair` ties `P_z` and `R_z` to `(S, K, z)` through the
time-preserving bijection `e`. The following lemmas record explicitly that this bijection
determines the slice distances (from `S`) and the slice measures (from `z`), so the earlier
existential witness `P_z` is no longer free.
-/

/-- Sanity check: `IsTerminalKernelPair` provides an identification `e` under which every slice
distance of `P_z` is exactly the Riemannian distance of `S.base.metric t`, transported by `e`.
In particular no slice distance of `P_z` is left free by the statement. -/
theorem IsTerminalKernelPair.slice_dist_determined
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    {z : TerminalKernel S K} {P : MetricFlowPair.{u}}
    {R : RegularSpacetimePairData P 3}
    (h : IsTerminalKernelPair (T := T) (hT := hT) (S := S) (K := K) z P R) :
    ∃ e : P.X.X ≃ {q : ℝ × M // q.1 ∈ Set.Ico 0 T},
      ∀ (t : ℝ) (x y : P.X.Slice t),
        ENNReal.ofReal (dist x y) =
          riemannianEDistOf (I := I) (S.base.metric t) (e x.1).1.2 (e y.1).1.2 := by
  obtain ⟨e, _, hdist, _⟩ := h.exists_equiv
  exact ⟨e, hdist⟩

/-- Uniqueness form of the distance clause: any distance function `d` whose `e`-transported
values are the Riemannian distances of `S.base.metric t` must equal the slice distance of `P`.
Thus the bijection `e` uniquely determines the slice distances from `S`. -/
theorem IsTerminalKernelPair.slice_dist_unique
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    {z : TerminalKernel S K} {P : MetricFlowPair.{u}}
    {R : RegularSpacetimePairData P 3}
    (h : IsTerminalKernelPair (T := T) (hT := hT) (S := S) (K := K) z P R)
    {d : ∀ t : ℝ, P.X.Slice t → P.X.Slice t → ℝ}
    (hd_nonneg : ∀ (t : ℝ) (x y : P.X.Slice t), 0 ≤ d t x y)
    (hd : ∀ (t : ℝ) (x y : P.X.Slice t),
      ENNReal.ofReal (d t x y) =
        riemannianEDistOf (I := I) (S.base.metric t)
          (Classical.choose h.exists_equiv x.1).1.2
          (Classical.choose h.exists_equiv y.1).1.2)
    (t : ℝ) (x y : P.X.Slice t) :
    d t x y = dist x y := by
  have hdist := (Classical.choose_spec h.exists_equiv).2.1
  apply (ENNReal.ofReal_eq_ofReal_iff (hd_nonneg t x y) dist_nonneg).mp
  rw [hd t x y, hdist t x y]

/-- Sanity check: `IsTerminalKernelPair` provides an identification `e` under which every
distinguished slice measure `P_z.mu t` is the pushforward of `z.measureVal t`. In particular the
measures of `P_z` are determined by `z` and `e`, not chosen independently. -/
theorem IsTerminalKernelPair.slice_measure_determined
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    {z : TerminalKernel S K} {P : MetricFlowPair.{u}}
    {R : RegularSpacetimePairData P 3}
    (h : IsTerminalKernelPair (T := T) (hT := hT) (S := S) (K := K) z P R) :
    ∃ e : P.X.X ≃ {q : ℝ × M // q.1 ∈ Set.Ico 0 T},
      ∀ (t : ℝ) (ht : t ∈ P.X.I),
        Measure.map (fun x : P.X.Slice t => (e x.1).1.2)
            (P.mu t ht : Measure (P.X.Slice t)) =
          (z.measureVal t : Measure M) := by
  obtain ⟨e, _, _, hmu, _⟩ := h.exists_equiv
  exact ⟨e, hmu⟩

/-- Uniqueness form of the measure clause, derived from `exists_equiv`: if the slice maps of
the chosen identification `e` are measurable embeddings, then any family of probability measures
whose `e`-pushforwards are the terminal measures `z.measureVal t` must coincide with `P.mu`.
Thus the bijection `e` uniquely determines the slice measures from `z`; the measurable-embedding
hypothesis is what makes pushforward by a bare bijection injective on measures. -/
theorem IsTerminalKernelPair.slice_measure_unique
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    {z : TerminalKernel S K} {P : MetricFlowPair.{u}}
    {R : RegularSpacetimePairData P 3}
    (h : IsTerminalKernelPair (T := T) (hT := hT) (S := S) (K := K) z P R)
    {μ : ∀ t : ℝ, t ∈ P.X.I → ProbabilityMeasure (P.X.Slice t)}
    (hμ : ∀ (t : ℝ) (ht : t ∈ P.X.I),
      Measure.map (fun x : P.X.Slice t =>
          (Classical.choose h.exists_equiv x.1).1.2)
          (μ t ht : Measure (P.X.Slice t)) =
        (z.measureVal t : Measure M))
    (hmeas : ∀ t : ℝ,
      MeasurableEmbedding (fun x : P.X.Slice t =>
        (Classical.choose h.exists_equiv x.1).1.2))
    (t : ℝ) (ht : t ∈ P.X.I) :
    μ t ht = P.mu t ht := by
  obtain ⟨-, -, hmuP, -⟩ := Classical.choose_spec h.exists_equiv
  apply ProbabilityMeasure.toMeasure_injective
  exact MeasurableEmbedding.map_injective (hmeas t) (by rw [hμ t ht, hmuP t ht])

theorem isChartSmoothCloseAt_pointIicZero_endpoint_id
    (eps_i : ℝ) (heps : 0 < eps_i) :
    IsChartSmoothCloseAt pointIicZeroSpacetimePairData pointIicZeroSpacetimePairData
      univ _root_.id _root_.id eps_i := by
  intro x _
  simp only [id_eq]
  refine ⟨mem_univ x, x, rfl, mem_univ x, fun t ht => ?_⟩
  let C := pointIicZeroSpacetimePairData.chartAt x (mem_univ x)
  have hcoord0 : ∀ (q : C.model.M) (s : ℝ), (C.phiInv (C.phi q s)).1 = 0 := by
    intro q s
    rfl
  have hVfwd : C.forwardOverlap C univ _root_.id t = univ := by
    ext p
    simp only [RegularPointChart.forwardOverlap, id_eq, mem_ofPred_eq, mem_univ]
    exact ⟨fun h => h.2, fun _ => ⟨trivial, C.phi_mem_U p ht.1⟩⟩
  have hVinv : C.inverseOverlap C univ _root_.id _root_.id t = univ := by
    ext q
    simp only [RegularPointChart.inverseOverlap, id_eq, mem_ofPred_eq, mem_univ]
    exact ⟨fun h => h.2, fun _ => ⟨by simp, C.phi_mem_U q ht.1⟩⟩
  have htime : ∀ q : C.model.M,
      C.timeOverlap C univ _root_.id _root_.id
        ((C.phiInv (C.phi q t)).1) = C.model.D.carrier := by
    intro q
    ext s
    constructor
    · intro h
      exact h.1
    · intro hs
      refine ⟨hs, ?_, ?_⟩
      · simp
      · simpa using C.phi_mem_U 0 hs
  refine ⟨?_, ?_, ?_, ?_, ?_, fun p _ => ⟨?_, fun r _ => ⟨?_, ?_, ?_⟩⟩⟩
  · rw [hVfwd]; exact isOpen_univ
  · rw [hVinv]; exact isOpen_univ
  · change ContMDiffOn C.model.I C.model.I ∞
      (fun p : C.model.M => (C.phiInv (C.phi p t)).1)
      (C.forwardOverlap C univ _root_.id t)
    rw [hVfwd]
    change ContMDiffOn C.model.I C.model.I ∞ (fun _ : C.model.M => (0 : C.model.M)) univ
    exact contMDiff_const.contMDiffOn
  · change ContMDiffOn C.model.I C.model.I ∞
      (fun q : C.model.M => (C.phiInv (C.phi q t)).1)
      (C.inverseOverlap C univ _root_.id _root_.id t)
    rw [hVinv]
    change ContMDiffOn C.model.I C.model.I ∞ (fun _ : C.model.M => (0 : C.model.M)) univ
    exact contMDiff_const.contMDiffOn
  · change ContMDiffOn C.model.I 𝓘(ℝ, ℝ) ∞
      (fun p : C.model.M =>
        pointIicZeroSpacetimePairData.conjHeatDensity (C.phi p t) -
          pointIicZeroSpacetimePairData.conjHeatDensity (C.phi p t))
      (C.forwardOverlap C univ _root_.id t)
    rw [hVfwd]
    have hzero : (fun p : C.model.M =>
        pointIicZeroSpacetimePairData.conjHeatDensity (C.phi p t) -
          pointIicZeroSpacetimePairData.conjHeatDensity (C.phi p t)) =
        fun _ => 0 := by
      ext p; ring
    rw [hzero]
    exact contMDiff_const.contMDiffOn
  · rw [htime p]
    exact self_mem_nhdsWithin
  · change CheegerGromovCompactness.mapDerivNorm r
      (fun z : C.model.E =>
        pointIicZeroSpacetimePairData.conjHeatDensity
          (C.phi ((extChartAt C.model.I p).symm z) t))
      (fun z : C.model.E =>
        pointIicZeroSpacetimePairData.conjHeatDensity
          (C.phi ((extChartAt C.model.I p).symm z) t))
      ((extChartAt C.model.I p) p) ≤ eps_i
    rw [mapDerivNorm_self]
    exact heps.le
  · have hconst :
        (fun z : C.model.E =>
          let e := extChartAt C.model.I p
          let p' := e.symm z
          let q' := (C.phiInv (C.phi p' t)).1
          derivWithin (fun s : ℝ =>
            e (C.phiInv (C.phi q' s)).1) C.model.D.carrier t) =
        fun _ : C.model.E => (0 : C.model.E) := by
      ext z
      dsimp only
      have hfun : (fun s : ℝ =>
          (extChartAt C.model.I p) (C.phiInv (C.phi
            ((C.phiInv (C.phi ((extChartAt C.model.I p).symm z) t)).1) s)).1) =
          fun _ : ℝ => (0 : C.model.E) := by
        ext s
        rw [hcoord0]
        rfl
      rw [hfun]
      simp
    change CheegerGromovCompactness.mapDerivNorm r
      (fun z : C.model.E =>
        let e := extChartAt C.model.I p
        let p' := e.symm z
        let q' := (C.phiInv (C.phi p' t)).1
        derivWithin (fun s : ℝ =>
          e (C.phiInv (C.phi q' s)).1) C.model.D.carrier t)
      (fun _ : C.model.E => (0 : C.model.E))
      ((extChartAt C.model.I p) p) ≤ eps_i
    rw [hconst, mapDerivNorm_self]
    exact heps.le
  · have hmetric : (fun z : C.model.E =>
        DifferentialGeometry.Geometry.pullbackMetricCoefficients
          (C.model.S.base.metric t)
          (fun z' : C.model.E => (C.phiInv (C.phi
            ((extChartAt C.model.I p).symm z') t)).1) z) =
        (fun z : C.model.E =>
          DifferentialGeometry.Geometry.pullbackMetricCoefficients
            (C.model.S.base.metric t)
            (fun z' : C.model.E => (extChartAt C.model.I p).symm z') z) := by
      ext z
      congr 1
    change CheegerGromovCompactness.mapDerivNorm r
      (fun z : C.model.E =>
        DifferentialGeometry.Geometry.pullbackMetricCoefficients
          (C.model.S.base.metric t)
          (fun z' : C.model.E =>
            (C.phiInv (C.phi ((extChartAt C.model.I p).symm z') t)).1) z)
      (fun z : C.model.E =>
        DifferentialGeometry.Geometry.pullbackMetricCoefficients
          (C.model.S.base.metric t)
          (fun z' : C.model.E => (extChartAt C.model.I p).symm z') z)
      ((extChartAt C.model.I p) p) ≤ eps_i
    rw [hmetric, mapDerivNorm_self]
    exact heps.le


/-- A proper natural-open subset of `pointIicZeroFlowPair.X` containing the whole chart carrier
`Iic 0`, used for the wild-extension endpoint regression. -/
def pointIicZeroWildU : Set pointIicZeroFlowPair.X.X :=
  {x | pointIicZeroFlowPair.X.tf x ∈ Ioc (-2 : ℝ) 0}

/-- Wild time reparametrization `t ↦ 1/2 - 1/(t+2)`, a surjection from `(-2,0]` onto `(-∞,0]`. -/
def pointIicZeroWildMap (t : ℝ) : ℝ := 1 / 2 - 1 / (t + 2)

/-- Wild extension for the endpoint chart: it maps the proper slab `(-2,0]` onto all of
`pointIicZeroFlowPair.X` and is constant outside the slab. -/
def pointIicZeroWildExtension (x : pointIicZeroFlowPair.X.X) :
    pointIicZeroFlowPair.X.X := by
  classical
  exact if x ∈ pointIicZeroWildU then
    pointIicZeroPoint (pointIicZeroWildMap (pointIicZeroFlowPair.X.tf x))
  else pointIicZeroPoint (-3)

theorem pointIicZeroWildExtension_of_mem {x : pointIicZeroFlowPair.X.X}
    (hx : x ∈ pointIicZeroWildU) :
    pointIicZeroWildExtension x =
      pointIicZeroPoint (pointIicZeroWildMap (pointIicZeroFlowPair.X.tf x)) := by
  unfold pointIicZeroWildExtension
  split_ifs
  · rfl

theorem isNaturalOpen_pointIicZeroWildU :
    pointIicZeroFlowPair.X.IsNaturalOpen pointIicZeroWildU := by
  have h : pointIicZeroWildU = {x : pointIicZeroFlowPair.X.X |
      pointIicZeroFlowPair.X.tf x ∈ Ioi (-2 : ℝ)} := by
    ext x
    change pointIicZeroFlowPair.X.tf x ∈ Ioc (-2 : ℝ) 0 ↔
      pointIicZeroFlowPair.X.tf x ∈ Ioi (-2 : ℝ)
    constructor
    · intro hx; exact hx.1
    · intro hx; exact ⟨hx, x.2⟩
  rw [h]
  exact isNaturalOpen_time_preimage pointIicZeroFlowPair.X (Ioi (-2 : ℝ)) isOpen_Ioi

theorem pointIicZeroWildU_ne_univ : pointIicZeroWildU ≠ univ := by
  intro h
  have hmem : pointIicZeroPoint (-3) ∈ pointIicZeroWildU := by
    rw [h]; exact mem_univ _
  change pointIicZeroFlowPair.X.tf (pointIicZeroPoint (-3)) ∈ Ioc (-2 : ℝ) 0 at hmem
  rw [pointIicZeroPoint_tf_of_mem (by change (-3 : ℝ) ≤ 0; norm_num)] at hmem
  exact (not_lt_of_ge (by norm_num : (-3 : ℝ) ≤ -2)) hmem.1

theorem pointIicZero_zero_mem_wildU : pointIicZeroPoint 0 ∈ pointIicZeroWildU := by
  change pointIicZeroFlowPair.X.tf (pointIicZeroPoint 0) ∈ Ioc (-2 : ℝ) 0
  rw [pointIicZeroPoint_tf_of_mem (by change (0 : ℝ) ≤ 0; norm_num)]
  exact ⟨by norm_num, le_rfl⟩

theorem pointIicZeroWildMap_surj {y : ℝ} (hy : y ≤ 0) :
    ∃ t ∈ Ioc (-2 : ℝ) 0, pointIicZeroWildMap t = y := by
  let u : ℝ := 1 / 2 - y
  have hu : 0 < u := by dsimp [u]; linarith
  refine ⟨1 / u - 2, ?_, ?_⟩
  · constructor
    · have : 0 < 1 / u := one_div_pos.mpr hu
      linarith
    · have hu2 : 1 / u ≤ 2 := by
        rw [div_le_iff₀ hu]
        dsimp [u]
        linarith
      linarith
  · dsimp [pointIicZeroWildMap]
    have ht2 : 1 / u - 2 + 2 = 1 / u := by ring
    rw [ht2, one_div_one_div]
    dsimp [u]
    ring

theorem pointIicZeroWildExtension_image :
    pointIicZeroWildExtension '' pointIicZeroWildU = univ := by
  ext y
  constructor
  · intro _; exact mem_univ y
  · intro _
    obtain ⟨t, htU, hty⟩ := pointIicZeroWildMap_surj y.2
    refine ⟨pointIicZeroPoint t, ?_, ?_⟩
    · change pointIicZeroFlowPair.X.tf (pointIicZeroPoint t) ∈ Ioc (-2 : ℝ) 0
      rw [pointIicZeroPoint_tf_of_mem htU.2]
      exact htU
    · have hmem : pointIicZeroPoint t ∈ pointIicZeroWildU := by
        change pointIicZeroFlowPair.X.tf (pointIicZeroPoint t) ∈ Ioc (-2 : ℝ) 0
        rw [pointIicZeroPoint_tf_of_mem htU.2]
        exact htU
      rw [pointIicZeroWildExtension_of_mem hmem]
      rw [pointIicZeroPoint_tf_of_mem htU.2, hty]
      exact pointIicZeroPoint_eq_of_mem y.2

theorem isChartSmoothCloseAt_pointIicZero_endpoint_wild
    (eps_i : ℝ) (heps : 0 < eps_i) :
    IsChartSmoothCloseAt pointIicZeroSpacetimePairData pointIicZeroSpacetimePairData
      pointIicZeroWildU pointIicZeroWildExtension _root_.id eps_i := by
  unfold IsChartSmoothCloseAt
  intro x hxU
  let a := pointIicZeroPoint (pointIicZeroWildMap (pointIicZeroFlowPair.X.tf x))
  have hpsi_x : pointIicZeroWildExtension x = a :=
    pointIicZeroWildExtension_of_mem hxU
  refine ⟨mem_univ x, a, hpsi_x, mem_univ a, fun t ht => ?_⟩
  let C_lim := pointIicZeroSpacetimePairData.chartAt x (mem_univ x)
  let C_i := pointIicZeroSpacetimePairData.chartAt a (mem_univ a)
  have hcoord0 : ∀ (q : C_i.model.M) (s : ℝ),
      (C_i.phiInv (pointIicZeroWildExtension (C_lim.phi q s))).1 = 0 := by
    intro q s
    rfl
  have hcoordInv : ∀ (q : C_i.model.M) (s : ℝ), (C_lim.phiInv (C_i.phi q s)).1 = 0 := by
    intro q s
    rfl
  have hVinv : C_i.inverseOverlap C_lim pointIicZeroWildU
      pointIicZeroWildExtension _root_.id t = univ := by
    ext q
    simp only [RegularPointChart.inverseOverlap, id_eq, mem_ofPred_eq, mem_univ]
    exact ⟨fun h => h.2, fun _ => ⟨by
      rw [pointIicZeroWildExtension_image]; exact mem_univ _, mem_univ _⟩⟩
  have htime : ∀ q : C_i.model.M,
      C_i.timeOverlap C_lim pointIicZeroWildU pointIicZeroWildExtension _root_.id
        ((C_i.phiInv (pointIicZeroWildExtension (C_lim.phi q t))).1) =
        C_i.model.D.carrier := by
    intro q
    ext s
    constructor
    · intro hs; exact hs.1
    · intro hs
      refine ⟨hs, ?_, mem_univ _⟩
      rw [pointIicZeroWildExtension_image]
      exact mem_univ _
  by_cases ht2 : -2 < t
  · have hphiU : ∀ q : C_lim.model.M, C_lim.phi q t ∈ pointIicZeroWildU := by
      intro q
      change pointIicZeroFlowPair.X.tf (C_lim.phi q t) ∈ Ioc (-2 : ℝ) 0
      rw [C_lim.time_preserving q t ht.1]
      exact ⟨ht2, mem_Iic.mp ht.1⟩
    have hVfwd : C_lim.forwardOverlap C_i pointIicZeroWildU
        pointIicZeroWildExtension t = univ := by
      ext p
      simp only [RegularPointChart.forwardOverlap, mem_ofPred_eq, mem_univ]
      exact ⟨fun h => h.2, fun _ => ⟨hphiU p, mem_univ _⟩⟩
    dsimp
    constructor
    · rw [hVfwd]; exact isOpen_univ
    constructor
    · rw [hVinv]; exact isOpen_univ
    constructor
    · change ContMDiffOn C_lim.model.I C_i.model.I ∞
        (fun p : C_lim.model.M =>
          (C_i.phiInv (pointIicZeroWildExtension (C_lim.phi p t))).1)
        (C_lim.forwardOverlap C_i pointIicZeroWildU pointIicZeroWildExtension t)
      rw [hVfwd]
      change ContMDiffOn C_lim.model.I C_i.model.I ∞
        (fun _ : C_lim.model.M => (0 : C_i.model.M)) univ
      exact contMDiff_const.contMDiffOn
    constructor
    · change ContMDiffOn C_i.model.I C_lim.model.I ∞
        (fun q : C_i.model.M => (C_lim.phiInv (C_i.phi q t)).1)
        (C_i.inverseOverlap C_lim pointIicZeroWildU pointIicZeroWildExtension _root_.id t)
      rw [hVinv]
      change ContMDiffOn C_i.model.I C_lim.model.I ∞
        (fun _ : C_i.model.M => (0 : C_lim.model.M)) univ
      exact contMDiff_const.contMDiffOn
    constructor
    · change ContMDiffOn C_lim.model.I 𝓘(ℝ, ℝ) ∞
        (fun p : C_lim.model.M =>
          pointIicZeroSpacetimePairData.conjHeatDensity
            (pointIicZeroWildExtension (C_lim.phi p t)) -
          pointIicZeroSpacetimePairData.conjHeatDensity (C_lim.phi p t))
        (C_lim.forwardOverlap C_i pointIicZeroWildU pointIicZeroWildExtension t)
      rw [hVfwd]
      have hzero : (fun p : C_lim.model.M =>
          pointIicZeroSpacetimePairData.conjHeatDensity
            (pointIicZeroWildExtension (C_lim.phi p t)) -
          pointIicZeroSpacetimePairData.conjHeatDensity (C_lim.phi p t)) =
          fun _ => 0 := by
        ext p; ring
      rw [hzero]
      exact contMDiff_const.contMDiffOn
    · intro p hp
      constructor
      · rw [htime p]
        exact self_mem_nhdsWithin
      · intro r hr
        constructor
        · change CheegerGromovCompactness.mapDerivNorm r
            (fun z : C_lim.model.E =>
              pointIicZeroSpacetimePairData.conjHeatDensity
                (pointIicZeroWildExtension (C_lim.phi ((extChartAt C_lim.model.I p).symm z) t)))
            (fun z : C_lim.model.E =>
              pointIicZeroSpacetimePairData.conjHeatDensity
                (C_lim.phi ((extChartAt C_lim.model.I p).symm z) t))
            ((extChartAt C_lim.model.I p) p) ≤ eps_i
          have hfun : (fun z : C_lim.model.E =>
              pointIicZeroSpacetimePairData.conjHeatDensity
                (pointIicZeroWildExtension (C_lim.phi ((extChartAt C_lim.model.I p).symm z) t))) =
              (fun z : C_lim.model.E =>
                pointIicZeroSpacetimePairData.conjHeatDensity
                  (C_lim.phi ((extChartAt C_lim.model.I p).symm z) t)) := by
            ext z; ring
          rw [hfun, mapDerivNorm_self]
          exact heps.le
        constructor
        · have hconst :
              (fun z : C_lim.model.E =>
                let e := extChartAt C_lim.model.I p
                let p' := e.symm z
                let q' := (C_i.phiInv
                  (pointIicZeroWildExtension (C_lim.phi p' t))).1
                derivWithin (fun s : ℝ =>
                  e (C_lim.phiInv (C_i.phi q' s)).1) C_i.model.D.carrier t) =
              fun _ : C_lim.model.E => (0 : C_lim.model.E) := by
            ext z
            dsimp only
            have hfun : (fun s : ℝ =>
                (extChartAt C_lim.model.I p) (C_lim.phiInv (C_i.phi
                  ((C_i.phiInv (pointIicZeroWildExtension
                    (C_lim.phi ((extChartAt C_lim.model.I p).symm z) t))).1) s)).1) =
                fun _ : ℝ => (0 : C_lim.model.E) := by
              ext s
              rw [hcoordInv]
              rfl
            rw [hfun]
            simp
          change CheegerGromovCompactness.mapDerivNorm r
            (fun z : C_lim.model.E =>
              let e := extChartAt C_lim.model.I p
              let p' := e.symm z
              let q' := (C_i.phiInv (pointIicZeroWildExtension (C_lim.phi p' t))).1
              derivWithin (fun s : ℝ =>
                e (C_lim.phiInv (C_i.phi q' s)).1) C_i.model.D.carrier t)
            (fun _ : C_lim.model.E => (0 : C_lim.model.E))
            ((extChartAt C_lim.model.I p) p) ≤ eps_i
          rw [hconst, mapDerivNorm_self]
          exact heps.le
        · have hmetric : (fun z : C_lim.model.E =>
              DifferentialGeometry.Geometry.pullbackMetricCoefficients
                (C_i.model.S.base.metric t)
                (fun z' : C_lim.model.E => (C_i.phiInv
                  (pointIicZeroWildExtension (C_lim.phi
                    ((extChartAt C_lim.model.I p).symm z') t))).1) z) =
              (fun z : C_lim.model.E =>
                DifferentialGeometry.Geometry.pullbackMetricCoefficients
                  (C_lim.model.S.base.metric t)
                  (fun z' : C_lim.model.E => (extChartAt C_lim.model.I p).symm z') z) := by
            ext z
            have hfun : (fun z' : C_lim.model.E => (C_i.phiInv
                (pointIicZeroWildExtension (C_lim.phi
                  ((extChartAt C_lim.model.I p).symm z') t))).1) =
                (fun z' : C_lim.model.E => (extChartAt C_lim.model.I p).symm z') := by
              funext z'
              rw [hcoord0]
              exact Subsingleton.elim (0 : C_i.model.M)
                ((extChartAt C_lim.model.I p).symm z')
            rw [hfun]
          change CheegerGromovCompactness.mapDerivNorm r
            (fun z : C_lim.model.E =>
              DifferentialGeometry.Geometry.pullbackMetricCoefficients
                (C_i.model.S.base.metric t)
                (fun z' : C_lim.model.E =>
                  (C_i.phiInv (pointIicZeroWildExtension (C_lim.phi
                    ((extChartAt C_lim.model.I p).symm z') t))).1) z)
            (fun z : C_lim.model.E =>
              DifferentialGeometry.Geometry.pullbackMetricCoefficients
                (C_lim.model.S.base.metric t)
                (fun z' : C_lim.model.E => (extChartAt C_lim.model.I p).symm z') z)
            ((extChartAt C_lim.model.I p) p) ≤ eps_i
          rw [hmetric, mapDerivNorm_self]
          exact heps.le
  · have hVfwd : C_lim.forwardOverlap C_i pointIicZeroWildU
      pointIicZeroWildExtension t = ∅ := by
      ext p
      simp only [RegularPointChart.forwardOverlap, mem_ofPred_eq]
      constructor
      · rintro ⟨hpU, _⟩
        change pointIicZeroFlowPair.X.tf (C_lim.phi p t) ∈ Ioc (-2 : ℝ) 0 at hpU
        rw [C_lim.time_preserving p t ht.1] at hpU
        exact absurd hpU.1 ht2
      · intro hp
        simp at hp
    dsimp
    constructor
    · rw [hVfwd]; exact isOpen_empty
    constructor
    · rw [hVinv]; exact isOpen_univ
    constructor
    · rw [hVfwd]; exact contMDiffOn_empty
    constructor
    · rw [hVinv]; exact contMDiff_const.contMDiffOn
    constructor
    · rw [hVfwd]; exact contMDiffOn_empty
    · intro p hp
      rw [hVfwd] at hp
      exact absurd hp (by simp)


end TerminalKernelPairSanity

end GenericTypeI.Audit

end
