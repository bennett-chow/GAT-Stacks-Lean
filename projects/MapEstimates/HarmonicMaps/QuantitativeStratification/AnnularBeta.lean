/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.L2Approximation
import HarmonicMaps.Analysis.Sobolev.RegularizedEnergyCenter
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import HarmonicMaps.QuantitativeStratification.AnnularCutoffEnergy
import HarmonicMaps.MeasureTheory.BallKernelExchange
import HarmonicMaps.Geometry.JonesBetaMeasurability

/-!
# Integrated active Jones estimates with a stopping cutoff

The actual stationary L² theorem, exact ball-kernel exchange, rough local
mass and shifted energy telescoping control the active geometric series.
Joint measurability gives almost-everywhere finiteness before the ordinary
integral is taken. The enlarged total mass remains explicit; localization,
its independent bound, graphical scales and continuous-radius assembly are
separate ingredients.
Source: Chow--Jiang--Naber, v49 Chapter8, `e:annular:beta_control13`
and the following argument.
-/
section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- The single-scale integrated L² estimate retains the original cutoff
on the variable of the beta number. The transported factor-three cutoff
appears only after the exact ball-kernel exchange. -/
theorem IsDomainStationary.lintegral_jonesBetaSq_active_le
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {k : ℕ} (hk : k ≤ d) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : δ ≤ ε / (8 * (5 : ℝ) ^ d))
    (μ : Measure E) [IsFiniteMeasure μ] {T : Set E}
    (hT : ∀ᵐ y ∂μ, y ∈ T) {c : E → ℝ} (hc : LipschitzWith 2 c)
    {r : ℝ} (hr : 0 < r)
    (hball : ∀ y ∈ ball (0 : E) (1 + r), ball y (4 * r) ⊆ Ω)
    (hsym : ∀ x ∈ T ∩ ball (0 : E) 1, c x < r →
      IsQuantitativelySymmetric hu k δ x (10 * r))
    (hnonsym : ∀ x ∈ T ∩ ball (0 : E) 1, c x < r →
      ¬ IsQuantitativelySymmetric hu (k + 1) ε x (2 * r))
    (B : ℝ≥0∞)
    (hmass : ∀ y ∈ T ∩ ball (0 : E) (1 + r),
      μ (ball y r) ≤ B * (ENNReal.ofReal r) ^ k) :
    (∫⁻ x in ball (0 : E) 1 ∩ {x | c x < r}, μ.jonesBetaSq k x r ∂μ) ≤
      ENNReal.ofReal (l2ApproximationConstant d ε) * B *
        ∫⁻ y in ball (0 : E) (1 + r) ∩ {y | c y < 3 * r},
          ENNReal.ofReal (regularizedDirichletEnergy hu y (4 * r) -
            regularizedDirichletEnergy hu y r) ∂μ := by
  classical
  let D : E → ℝ := fun y => regularizedDirichletEnergy hu y (4 * r) -
    regularizedDirichletEnergy hu y r
  let C : ℝ≥0∞ := ENNReal.ofReal (l2ApproximationConstant d ε)
  let w : ℝ≥0∞ := (ENNReal.ofReal r)⁻¹ ^ k
  let A : Set E := ball (0 : E) 1 ∩ {x | c x < r}
  have hA : MeasurableSet A := measurableSet_ball.inter
    (measurableSet_lt hc.continuous.measurable measurable_const)
  have hD : Measurable (fun y => ENNReal.ofReal (D y)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_regularizedDirichletEnergy_center hu (4 * r)).sub
        (continuous_regularizedDirichletEnergy_center hu r)).measurable
  have hDi : Integrable D μ :=
    (integrable_regularizedDirichletEnergy_center hu μ (4 * r)).sub
      (integrable_regularizedDirichletEnergy_center hu μ r)
  have hpoint : ∀ᵐ x ∂μ, x ∈ A → μ.jonesBetaSq k x r ≤
      C * w * ∫⁻ y in ball x r, ENNReal.ofReal (D y) ∂μ := by
    filter_upwards [hT] with x hxT hxA
    have hh := h.jonesBetaSq_le_of_symmetry hΩ hΩb hk hε hδ hr
      (hsym x ⟨hxT, hxA.1⟩ hxA.2) (hnonsym x ⟨hxT, hxA.1⟩ hxA.2)
      μ (measure_ne_top μ _)
    have hnonneg : 0 ≤ᵐ[μ.restrict (ball x r)] D := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have hy0 : y ∈ ball (0 : E) (1 + r) := by
        calc
          dist y 0 ≤ dist y x + dist x 0 := dist_triangle _ _ _
          _ < r + 1 := add_lt_add hy hxA.1
          _ = 1 + r := add_comm _ _
      exact sub_nonneg.mpr (h.monotoneOn_regularizedDirichletEnergy hΩ hΩb y
        (hball y hy0) ⟨hr, by linarith only [hr]⟩ ⟨by positivity, le_rfl⟩
        (by linarith only [hr]))
    have hint := ofReal_integral_eq_lintegral_ofReal hDi.integrableOn hnonneg
    have hC := (l2ApproximationConstant_pos hd hε).le
    change μ.jonesBetaSq k x r ≤ ENNReal.ofReal
      (l2ApproximationConstant d ε * r⁻¹ ^ k * ∫ y in ball x r, D y ∂μ) at hh
    rw [ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg (inv_nonneg.mpr hr.le) k)),
      ENNReal.ofReal_mul hC, ENNReal.ofReal_pow (inv_nonneg.mpr hr.le),
      ENNReal.ofReal_inv_of_pos hr, hint] at hh
    exact hh
  have hexchange := lintegral_active_ball_integral_le μ hT hc (0 : E) 1 r
    (fun y => ENNReal.ofReal (D y)) hD (B * (ENNReal.ofReal r) ^ k) hmass
  have hkernel : Measurable (fun x => ∫⁻ y in ball x r, ENNReal.ofReal (D y) ∂μ) := by
    have hF : Measurable (fun p : E × E =>
        if dist p.2 p.1 < r then ENNReal.ofReal (D p.2) else 0) :=
      (hD.comp measurable_snd).ite
        (measurableSet_lt (by fun_prop) measurable_const) measurable_const
    have hh := hF.lintegral_prod_right' (ν := μ)
    have heq (x : E) :
        (∫⁻ y, (if dist y x < r then ENNReal.ofReal (D y) else 0) ∂μ) =
          ∫⁻ y in ball x r, ENNReal.ofReal (D y) ∂μ := by
      simpa only [Set.indicator_apply, mem_ball] using
        (lintegral_indicator measurableSet_ball (fun y => ENNReal.ofReal (D y)) (μ := μ))
    simpa only [heq] using hh
  have hcancel : w * (ENNReal.ofReal r) ^ k = 1 := by
    dsimp only [w]
    rw [← mul_pow, ENNReal.inv_mul_cancel
      (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top, one_pow]
  calc
    _ ≤ ∫⁻ x in A, C * w * ∫⁻ y in ball x r, ENNReal.ofReal (D y) ∂μ ∂μ :=
      setLIntegral_mono_ae' hA hpoint
    _ = C * w * ∫⁻ x in A, ∫⁻ y in ball x r, ENNReal.ofReal (D y) ∂μ ∂μ :=
      lintegral_const_mul _ hkernel
    _ ≤ C * w * ((B * (ENNReal.ofReal r) ^ k) *
        ∫⁻ y in ball (0 : E) (1 + r) ∩ {y | c y < 3 * r},
          ENNReal.ofReal (D y) ∂μ) := mul_le_mul_right hexchange _
    _ = _ := by
      rw [show C * w * (B * (ENNReal.ofReal r) ^ k *
          (∫⁻ y in ball (0 : E) (1 + r) ∩ {y | c y < 3 * r},
            ENNReal.ofReal (D y) ∂μ)) =
          C * B * (w * (ENNReal.ofReal r) ^ k) *
            (∫⁻ y in ball (0 : E) (1 + r) ∩ {y | c y < 3 * r},
              ENNReal.ofReal (D y) ∂μ) by ring]
      rw [hcancel, mul_one]

/-- The entire active geometric-scale beta series is controlled by actual
stationarity, symmetry, rough local mass and the energy pinching at the
stopping radius. The zero stopping value uses its actual density limit.
The enlarged spatial mass remains visible in the conclusion. -/
theorem IsDomainStationary.tsum_lintegral_jonesBetaSq_active_le
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {k : ℕ} (hk : k ≤ d) {ε η δ : ℝ} (hε : 0 < ε)
    (hη : η ≤ ε / (8 * (5 : ℝ) ^ d)) (hδ : 0 ≤ δ)
    (μ : Measure E) [IsFiniteMeasure μ] {T : Set E}
    (hT : ∀ᵐ y ∂μ, y ∈ T) {c L : E → ℝ} (hc : LipschitzWith 2 c)
    (hball : ∀ y ∈ ball (0 : E) (3 / 2), ball y 2 ⊆ Ω)
    (hcutoff : ∀ y ∈ T ∩ ball (0 : E) (3 / 2), 0 ≤ c y)
    (hzero : ∀ y ∈ T ∩ ball (0 : E) (3 / 2), c y = 0 →
      Tendsto (regularizedDirichletEnergy hu y) (𝓝[>] 0) (𝓝 (L y)))
    (hpos : ∀ y ∈ T ∩ ball (0 : E) (3 / 2), 0 < c y →
      L y = regularizedDirichletEnergy hu y (c y))
    (hpinch : ∀ y ∈ T ∩ ball (0 : E) (3 / 2),
      regularizedDirichletEnergy hu y 2 - L y ≤ δ)
    (hsym : ∀ j : ℕ, ∀ x ∈ T ∩ ball (0 : E) 1,
      c x < (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j →
      IsQuantitativelySymmetric hu k η x (10 * ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j)))
    (hnonsym : ∀ j : ℕ, ∀ x ∈ T ∩ ball (0 : E) 1,
      c x < (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j →
      ¬ IsQuantitativelySymmetric hu (k + 1) ε x (2 * ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j)))
    (B : ℝ≥0∞)
    (hmass : ∀ j : ℕ, ∀ y ∈ T ∩ ball (0 : E) (3 / 2),
      μ (ball y ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j)) ≤
        B * (ENNReal.ofReal ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j)) ^ k) :
    (∑' j : ℕ, ∫⁻ x in ball (0 : E) 1 ∩
      {x | c x < (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j},
      μ.jonesBetaSq k x ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j) ∂μ) ≤
      ENNReal.ofReal (l2ApproximationConstant d ε) * B *
        ENNReal.ofReal ((4 : ℝ) ^ d * δ) * μ (ball (0 : E) (3 / 2)) := by
  classical
  let r : ℕ → ℝ := fun j => (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j
  let Y : Set E := ball (0 : E) (3 / 2)
  let D (j : ℕ) (y : E) : ℝ≥0∞ := ENNReal.ofReal
    (regularizedDirichletEnergy hu y (4 * r j) - regularizedDirichletEnergy hu y (r j))
  let F (j : ℕ) (y : E) : ℝ≥0∞ := if c y < 3 * r j then D j y else 0
  let C : ℝ≥0∞ := ENNReal.ofReal (l2ApproximationConstant d ε) * B
  have hr (j : ℕ) : 0 < r j := by dsimp only [r]; positivity
  have hrsmall (j : ℕ) : r j ≤ 1 / 8 := by
    exact mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
  have hsub (j : ℕ) : ball (0 : E) (1 + r j) ⊆ Y :=
    ball_subset_ball (by linarith only [hrsmall j])
  have hD (j : ℕ) : Measurable (D j) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_regularizedDirichletEnergy_center hu (4 * r j)).sub
        (continuous_regularizedDirichletEnergy_center hu (r j))).measurable
  have hF (j : ℕ) : Measurable (F j) :=
    (hD j).ite (measurableSet_lt hc.continuous.measurable measurable_const)
      measurable_const
  have hscale (j : ℕ) :
      (∫⁻ x in ball (0 : E) 1 ∩ {x | c x < r j}, μ.jonesBetaSq k x (r j) ∂μ) ≤
        C * ∫⁻ y in Y, F j y ∂μ := by
    have hh := h.lintegral_jonesBetaSq_active_le hd hΩ hΩb hk hε hη μ hT hc (hr j)
      (fun y hy => (ball_subset_ball (by linarith only [hrsmall j] : 4 * r j ≤ 2)).trans
        (hball y (hsub j hy))) (hsym j) (hnonsym j) B
      (fun y hy => hmass j y ⟨hy.1, hsub j hy.2⟩)
    apply hh.trans
    apply mul_le_mul_right
    calc
      _ ≤ ∫⁻ y in Y ∩ {y | c y < 3 * r j}, D j y ∂μ :=
        lintegral_mono_set (inter_subset_inter_left _ (hsub j))
      _ = ∫⁻ y in Y, F j y ∂μ := by
        have hcut : MeasurableSet {y | c y < 3 * r j} :=
          measurableSet_lt hc.continuous.measurable measurable_const
        symm
        change (∫⁻ y in Y, {y | c y < 3 * r j}.indicator (D j) y ∂μ) = _
        rw [lintegral_indicator hcut, Measure.restrict_restrict hcut, inter_comm]
  have hseries : ∀ᵐ y ∂μ.restrict Y,
      (∑' j, F j y) ≤ ENNReal.ofReal ((4 : ℝ) ^ d * δ) := by
    filter_upwards [ae_restrict_of_ae hT, ae_restrict_mem measurableSet_ball] with y hyT hyY
    exact h.tsum_regularizedEnergy_drop_above_third_cutoff_le hd hΩ hΩb y
      (hball y hyY) (hcutoff y ⟨hyT, hyY⟩) hδ (hzero y ⟨hyT, hyY⟩)
      (hpos y ⟨hyT, hyY⟩) (hpinch y ⟨hyT, hyY⟩)
  calc
    _ ≤ ∑' j, C * ∫⁻ y in Y, F j y ∂μ := ENNReal.tsum_le_tsum hscale
    _ = C * ∑' j, ∫⁻ y in Y, F j y ∂μ := ENNReal.tsum_mul_left
    _ = C * ∫⁻ y in Y, ∑' j, F j y ∂μ := by
      rw [lintegral_tsum (fun j => (hF j).aemeasurable)]
    _ ≤ C * ∫⁻ _y in Y, ENNReal.ofReal ((4 : ℝ) ^ d * δ) ∂μ :=
      mul_le_mul_right (lintegral_mono_ae hseries) C
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact (mul_assoc _ _ _).symm

end DeGiorgi

end
end

section

open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- The actual active Jones series has a finite ordinary integral. This uses
joint measurability of the genuine affine-plane infimum and the proved
stationary energy estimate; no beta summability premise is imposed. -/
theorem IsDomainStationary.integral_tsum_jonesBetaSq_active_le
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {k : ℕ} (hk : k ≤ d) {ε η δ : ℝ} (hε : 0 < ε)
    (hη : η ≤ ε / (8 * (5 : ℝ) ^ d)) (hδ : 0 ≤ δ)
    (μ : Measure E) [IsFiniteMeasure μ] {T : Set E}
    (hT : ∀ᵐ y ∂μ, y ∈ T) {c L : E → ℝ} (hc : LipschitzWith 2 c)
    (hball : ∀ y ∈ ball (0 : E) (3 / 2), ball y 2 ⊆ Ω)
    (hcutoff : ∀ y ∈ T ∩ ball (0 : E) (3 / 2), 0 ≤ c y)
    (hzero : ∀ y ∈ T ∩ ball (0 : E) (3 / 2), c y = 0 →
      Tendsto (regularizedDirichletEnergy hu y) (𝓝[>] 0) (𝓝 (L y)))
    (hpos : ∀ y ∈ T ∩ ball (0 : E) (3 / 2), 0 < c y →
      L y = regularizedDirichletEnergy hu y (c y))
    (hpinch : ∀ y ∈ T ∩ ball (0 : E) (3 / 2),
      regularizedDirichletEnergy hu y 2 - L y ≤ δ)
    (hsym : ∀ j : ℕ, ∀ x ∈ T ∩ ball (0 : E) 1,
      c x < (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j →
      IsQuantitativelySymmetric hu k η x (10 * ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j)))
    (hnonsym : ∀ j : ℕ, ∀ x ∈ T ∩ ball (0 : E) 1,
      c x < (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j →
      ¬ IsQuantitativelySymmetric hu (k + 1) ε x (2 * ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j)))
    (B : ℝ≥0)
    (hmass : ∀ j : ℕ, ∀ y ∈ T ∩ ball (0 : E) (3 / 2),
      μ (ball y ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j)) ≤
        (B : ℝ≥0∞) * (ENNReal.ofReal ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j)) ^ k) :
    let F : E → ℝ≥0∞ := fun x => ∑' j : ℕ,
      if c x < (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j then
        μ.jonesBetaSq k x ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j) else 0
    (∀ᵐ x ∂μ.restrict (ball (0 : E) 1), F x < ∞) ∧
      IntegrableOn (fun x => (F x).toReal) (ball (0 : E) 1) μ ∧
      (∫ x in ball (0 : E) 1, (F x).toReal ∂μ) ≤
        l2ApproximationConstant d ε * B * ((4 : ℝ) ^ d * δ) *
          (μ (ball (0 : E) (3 / 2))).toReal := by
  classical
  let r : ℕ → ℝ := fun j => (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j
  let f (j : ℕ) (x : E) : ℝ≥0∞ :=
    if c x < r j then μ.jonesBetaSq k x (r j) else 0
  let F : E → ℝ≥0∞ := fun x => ∑' j : ℕ, f j x
  let A : Set E := ball (0 : E) 1
  let K : ℝ≥0∞ := ENNReal.ofReal (l2ApproximationConstant d ε) * B *
    ENNReal.ofReal ((4 : ℝ) ^ d * δ) * μ (ball (0 : E) (3 / 2))
  have hf (j : ℕ) : Measurable (f j) :=
    ((μ.measurable_jonesBetaSq k).comp
      (measurable_id.prodMk measurable_const)).ite
        (measurableSet_lt hc.continuous.measurable measurable_const) measurable_const
  have hF : Measurable F := Measurable.tsum hf
  have heq : (∫⁻ x in A, F x ∂μ) = ∑' j : ℕ,
      ∫⁻ x in A ∩ {x | c x < r j}, μ.jonesBetaSq k x (r j) ∂μ := by
    rw [show F = fun x => ∑' j : ℕ, f j x from rfl,
      lintegral_tsum (fun j => (hf j).aemeasurable)]
    congr 1
    funext j
    change (∫⁻ x in A, {x | c x < r j}.indicator
      (fun x => μ.jonesBetaSq k x (r j)) x ∂μ) = _
    have hset : MeasurableSet {x | c x < r j} :=
      measurableSet_lt hc.continuous.measurable measurable_const
    rw [lintegral_indicator hset, Measure.restrict_restrict hset, inter_comm]
  have hbound : (∫⁻ x in A, F x ∂μ) ≤ K := by
    rw [heq]
    exact h.tsum_lintegral_jonesBetaSq_active_le hd hΩ hΩb hk hε hη hδ μ hT hc
      hball hcutoff hzero hpos hpinch hsym hnonsym B hmass
  have hK : K ≠ ∞ := by
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
        ENNReal.ofReal_ne_top) (measure_ne_top μ _)
  have hfinite : (∫⁻ x in A, F x ∂μ) ≠ ∞ := ne_top_of_le_ne_top hK hbound
  have hfae : ∀ᵐ x ∂μ.restrict A, F x < ∞ := ae_lt_top hF hfinite
  refine ⟨hfae, integrable_toReal_of_lintegral_ne_top hF.aemeasurable hfinite, ?_⟩
  rw [integral_toReal hF.aemeasurable hfae]
  have hh := ENNReal.toReal_mono hK hbound
  simpa only [K, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (l2ApproximationConstant_pos hd hε).le,
    ENNReal.toReal_ofReal (show 0 ≤ (4 : ℝ) ^ d * δ from
      mul_nonneg (pow_nonneg (by norm_num) d) hδ)] using hh

end DeGiorgi

end
end
