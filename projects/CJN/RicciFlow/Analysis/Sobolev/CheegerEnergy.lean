/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Topology.MetricSpace.AsymptoticLipschitz
import RicciFlow.Topology.MetricSpace.LowerSemicontinuousRelaxation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Cheeger energy from actual bounded Lipschitz representatives

The half-integral of the squared asymptotic Lipschitz constant is relaxed in
the actual L2 norm. The sequential formula is proved, rather than assumed,
and finite-energy points have actual bounded Lipschitz recovery sequences.
This is the convention of Ambrosio--Honda, arXiv:1605.07908v3, equation (4.1)
with p = 2. No quadraticity, minimal weak gradient, Riemannian identification,
or convergence between different metric measure spaces is asserted here.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Half the actual integral of the squared local asymptotic Lipschitz constant. -/
def lipschitzPreEnergy (μ : Measure X) (f : X → ℝ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * ∫⁻ x, asymptoticLipschitz f x ^ 2 ∂μ

/-- The infimum over bounded globally Lipschitz representatives of the actual L2 class. -/
def boundedLipschitzEnergy (μ : Measure X) (F : Lp ℝ 2 μ) : ℝ≥0∞ :=
  ⨅ (f : X →ᵇ ℝ) (K : ℝ≥0) (_ : LipschitzWith K f) (hf : MemLp f 2 μ)
    (_ : hf.toLp f = F), lipschitzPreEnergy μ f

/-- The L2 lower semicontinuous relaxation of bounded Lipschitz energy. -/
def cheegerEnergy (μ : Measure X) (F : Lp ℝ 2 μ) : ℝ≥0∞ :=
  lowerSemicontinuousRelaxation (boundedLipschitzEnergy μ) F

theorem lowerSemicontinuous_cheegerEnergy (μ : Measure X) :
    LowerSemicontinuous (cheegerEnergy μ) :=
  lowerSemicontinuous_lowerSemicontinuousRelaxation _

theorem cheegerEnergy_le_lipschitzPreEnergy {μ : Measure X} (f : X →ᵇ ℝ)
    {K : ℝ≥0} (hK : LipschitzWith K f) (hf : MemLp f 2 μ) :
    cheegerEnergy μ (hf.toLp f) ≤ lipschitzPreEnergy μ f := by
  apply (lowerSemicontinuousRelaxation_le _ _).trans
  exact iInf_le_of_le f (iInf_le_of_le K (iInf_le_of_le hK
    (iInf_le_of_le hf (iInf_le _ rfl))))

@[simp] theorem lipschitzPreEnergy_const (μ : Measure X) (c : ℝ) :
    lipschitzPreEnergy μ (fun _ : X => c) = 0 := by
  simp [lipschitzPreEnergy]

@[simp] theorem cheegerEnergy_zero (μ : Measure X) : cheegerEnergy μ 0 = 0 := by
  have h : cheegerEnergy μ ((MemLp.zero : MemLp (0 : X → ℝ) 2 μ).toLp 0) ≤
      lipschitzPreEnergy μ (fun _ : X => 0) :=
    cheegerEnergy_le_lipschitzPreEnergy (0 : X →ᵇ ℝ) (LipschitzWith.const 0) MemLp.zero
  rw [MemLp.toLp_zero, lipschitzPreEnergy_const] at h
  exact le_antisymm h bot_le

theorem lipschitzPreEnergy_le_lipschitzBound {μ : Measure X} {f : X → ℝ}
    {K : ℝ≥0} (hK : LipschitzWith K f) :
    lipschitzPreEnergy μ f ≤ (2 : ℝ≥0∞)⁻¹ * (K : ℝ≥0∞) ^ 2 * μ univ := by
  unfold lipschitzPreEnergy
  rw [mul_assoc]
  gcongr 1
  calc
    _ ≤ ∫⁻ _ : X, (K : ℝ≥0∞) ^ 2 ∂μ :=
      lintegral_mono fun x => pow_le_pow_left' (asymptoticLipschitz_le hK x) 2
    _ = _ := by simp

theorem cheegerEnergy_le_liminf {μ : Measure X} {F : ℕ → Lp ℝ 2 μ} {u : Lp ℝ 2 μ}
    (hF : Tendsto F atTop (𝓝 u)) :
    cheegerEnergy μ u ≤ liminf (fun n => cheegerEnergy μ (F n)) atTop := by
  have h := (lowerSemicontinuous_iff_le_liminf.mp (lowerSemicontinuous_cheegerEnergy μ)) u
  exact h.trans hF.liminf_le_liminf_comp

private theorem exists_near_lipschitz_energy_lt {μ : Measure X} (u : Lp ℝ 2 μ)
    {r : ℝ} (hr : 0 < r) {c : ℝ≥0∞} (hc : cheegerEnergy μ u < c) :
    ∃ (f : X →ᵇ ℝ) (K : ℝ≥0) (_ : LipschitzWith K f) (hf : MemLp f 2 μ),
      dist (hf.toLp f) u < r ∧ lipschitzPreEnergy μ f < c := by
  have hi : (⨅ v ∈ ball u r, boundedLipschitzEnergy μ v) ≤ cheegerEnergy μ u :=
    le_iSup_of_le r (le_iSup_of_le hr le_rfl)
  have hlt := hi.trans_lt hc
  simp only [iInf_lt_iff, exists_prop, boundedLipschitzEnergy] at hlt
  obtain ⟨v, hv, f, K, hK, hf, he, hE⟩ := hlt
  exact ⟨f, K, hK, hf, he ▸ hv, hE⟩

theorem exists_cheegerEnergy_recovery {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) :
    ∃ (f : ℕ → X →ᵇ ℝ) (K : ℕ → ℝ≥0) (_ : ∀ n, LipschitzWith (K n) (f n))
      (hf : ∀ n, MemLp (f n) 2 μ),
      Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 u) ∧
      Tendsto (fun n => lipschitzPreEnergy μ (f n)) atTop (𝓝 (cheegerEnergy μ u)) := by
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hw (n : ℕ) := exists_near_lipschitz_energy_lt u (hr n)
    (ENNReal.lt_add_right hu (ENNReal.ofReal_pos.mpr (hr n)).ne')
  choose f K hK hf hnear hE using hw
  have hlim : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 u) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hnear n).le) hr0
  have hupper : Tendsto (fun n => cheegerEnergy μ u + ENNReal.ofReal (r n))
      atTop (𝓝 (cheegerEnergy μ u)) := by
    simpa only [Function.comp_apply, ENNReal.ofReal_zero, add_zero] using
      (tendsto_const_nhds.add (ENNReal.continuous_ofReal.tendsto 0 |>.comp hr0))
  refine ⟨f, K, hK, hf, hlim, ?_⟩
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_ (by isBoundedDefault) (by isBoundedDefault)
  · exact (cheegerEnergy_le_liminf hlim).trans
      (liminf_le_liminf (Eventually.of_forall fun n =>
        cheegerEnergy_le_lipschitzPreEnergy (f n) (hK n) (hf n)))
  · exact (limsup_le_limsup (Eventually.of_forall fun n => (hE n).le)).trans hupper.limsup_eq.le

theorem cheegerEnergy_eq_iInf_liminf (μ : Measure X) (u : Lp ℝ 2 μ) :
    cheegerEnergy μ u =
      ⨅ (f : ℕ → X →ᵇ ℝ) (K : ℕ → ℝ≥0) (_ : ∀ n, LipschitzWith (K n) (f n))
        (hf : ∀ n, MemLp (f n) 2 μ)
        (_ : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 u)),
        liminf (fun n => lipschitzPreEnergy μ (f n)) atTop := by
  apply le_antisymm
  · refine le_iInf fun f => le_iInf fun K => le_iInf fun hK => le_iInf fun hf =>
      le_iInf fun hlim => ?_
    exact (cheegerEnergy_le_liminf hlim).trans
      (liminf_le_liminf (Eventually.of_forall fun n =>
        cheegerEnergy_le_lipschitzPreEnergy (f n) (hK n) (hf n)))
  · by_cases hu : cheegerEnergy μ u = ∞
    · rw [hu]; exact le_top
    · obtain ⟨f, K, hK, hf, hlim, hE⟩ := exists_cheegerEnergy_recovery u hu
      exact iInf_le_of_le f (iInf_le_of_le K (iInf_le_of_le hK
        (iInf_le_of_le hf (iInf_le_of_le hlim hE.liminf_eq.le))))
end MeasureTheory
