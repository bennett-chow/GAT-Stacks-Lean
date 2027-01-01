/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.CheegerEnergyMultiplierYoung
import RicciFlow.MeasureTheory.Function.L2MultiplierConvergence
import RicciFlow.Analysis.Estimates.MetricTestRecovery
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

/-!
# Compactly supported recovery of actual Cheeger energy

Proper metric spaces admit compact cutoffs whose Lipschitz constants tend to
zero. Weighted Young estimates and actual L2 multiplier convergence remove
supports at arbitrarily small cost in preenergy. Diagonalization gives compact
Lipschitz recovery with exactly the relaxed energy and its sequential formula.
An arbitrary basepoint supplies the cutoffs; no finite total measure is assumed.
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace Metric
variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- Compact cutoffs equal to one on expanding balls, with vanishing Lipschitz constants. -/
theorem exists_compact_lipschitz_cutoff_sequence (o : X) :
    ∃ χ : ℕ → X →ᵇ ℝ,
      (∀ n : ℕ, LipschitzWith ((n + 1 : ℝ≥0)⁻¹) (χ n)) ∧
      (∀ n, HasCompactSupport (χ n : X → ℝ)) ∧
      (∀ n x, χ n x ∈ Icc (0 : ℝ) 1) ∧
      (∀ n : ℕ, ∀ x ∈ closedBall o (n : ℝ), χ n x = 1) := by
  have hc (n : ℕ) := RicciFlow.Analysis.Estimates.exists_lipschitz_radial_cutoff o
    (show (n : ℝ) < (n : ℝ) + (n + 1) by linarith [Nat.cast_nonneg (α := ℝ) n])
    (isCompact_closedBall o ((n : ℝ) + (n + 1)))
  choose χ hχ hχc _ hχ01 hχone using hc
  let F (n : ℕ) : X →ᵇ ℝ := ofCompactSupport (χ n) (hχ n).continuous (hχc n)
  refine ⟨F, ?_, hχc, hχ01, hχone⟩
  intro n
  have he : Real.toNNReal (1 / (((n : ℝ) + (n + 1)) - n)) = (n + 1 : ℝ≥0)⁻¹ := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by rw [add_sub_cancel_left]; positivity), NNReal.coe_inv]
    simp
  change LipschitzWith ((n + 1 : ℝ≥0)⁻¹) (χ n)
  rw [← he]
  exact hχ n
end Metric

namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A finite-preenergy bounded Lipschitz function admits compact approximation
in both actual L2 distance and preenergy, with arbitrarily small error. -/
theorem exists_compact_lipschitz_preEnergy_approximation (o : X) {μ : Measure X}
    (f : X →ᵇ ℝ) {K : ℝ≥0} (hK : LipschitzWith K f) (hf : MemLp f 2 μ)
    (hEf : lipschitzPreEnergy μ f ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : X →ᵇ ℝ) (L : ℝ≥0), LipschitzWith L v ∧ HasCompactSupport (v : X → ℝ) ∧
      ∃ hv : MemLp v 2 μ, dist (hv.toLp v) (hf.toLp f) < ε ∧
        lipschitzPreEnergy μ v < lipschitzPreEnergy μ f + ENNReal.ofReal ε := by
  obtain ⟨χ, hχLip, hχc, hχ01, hχone⟩ := Metric.exists_compact_lipschitz_cutoff_sequence o
  let θ (n : ℕ) : ℝ≥0 := (n + 1)⁻¹
  have hθ (n : ℕ) : 0 < θ n := by dsimp [θ]; positivity
  have hχnorm (n : ℕ) : ‖χ n‖₊ ≤ 1 := by
    change ‖χ n‖ ≤ (1 : ℝ)
    apply (BoundedContinuousFunction.norm_le (by norm_num)).mpr
    intro x
    simpa only [Real.norm_of_nonneg (hχ01 n x).1] using (hχ01 n x).2
  have hχlim : ∀ᵐ x ∂μ, Tendsto (fun n => χ n x) atTop (𝓝 1) := by
    apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    obtain ⟨N, hN⟩ := exists_nat_ge (dist x o)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hχone n x (hN.trans (by exact_mod_cast hn))).symm
  have hL2 := BoundedContinuousFunction.tendsto_mulL2_of_pointwise_one χ hχ01 hχlim (hf.toLp f)
  let v : ℕ → X →ᵇ ℝ := fun n => χ n * f
  have hv (n : ℕ) : MemLp (v n) 2 μ := ((χ n).memLp_top).mul hf
  have hscalar : Tendsto (fun n => (hv n).toLp (v n)) atTop (𝓝 (hf.toLp f)) := by
    convert hL2 using 1
    funext n
    exact (BoundedContinuousFunction.mulL2_toLp (χ n) hf).symm
  have he (n : ℕ) : lipschitzPreEnergy μ (v n) ≤
      (1 + (θ n : ℝ≥0∞)) * lipschitzPreEnergy μ f +
        ((2 : ℝ≥0∞)⁻¹ * ((θ n : ℝ≥0∞) ^ 2 + θ n)) *
          ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
    have h := lipschitzPreEnergy_mul_le_young (μ := μ) (χ n) f (hχLip n) (θ n) (hθ n)
    rw [hf.lintegral_nnnorm_sq_eq_norm_toLp_sq] at h
    apply h.trans
    have hfirst : (1 + (θ n : ℝ≥0∞)) * (‖χ n‖₊ : ℝ≥0∞) ^ 2 * lipschitzPreEnergy μ f ≤
        (1 + (θ n : ℝ≥0∞)) * lipschitzPreEnergy μ f := by
      have hb : (‖χ n‖₊ : ℝ≥0∞) ^ 2 ≤ 1 := by exact_mod_cast pow_le_one₀ (by positivity) (hχnorm n)
      calc
        _ ≤ (1 + (θ n : ℝ≥0∞)) * 1 * lipschitzPreEnergy μ f :=
          mul_le_mul' (mul_le_mul' le_rfl hb) le_rfl
        _ = _ := by simp
    apply add_le_add hfirst
    apply le_of_eq
    congr 1
    have hθ0 : (θ n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hθ n).ne'
    rw [ENNReal.coe_inv (hθ n).ne']
    change (2 : ℝ≥0∞)⁻¹ * (1 + (θ n : ℝ≥0∞)⁻¹) * (θ n : ℝ≥0∞) ^ 2 = _
    rw [mul_assoc, add_mul, one_mul, pow_two, ← mul_assoc (θ n : ℝ≥0∞)⁻¹,
      ENNReal.inv_mul_cancel hθ0 ENNReal.coe_ne_top, one_mul]
  have hθlim : Tendsto (fun n => (θ n : ℝ≥0∞)) atTop (𝓝 0) := by
    have he (n : ℕ) : (θ n : ℝ≥0∞) = ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      simp [θ, one_div]
    simp_rw [he]
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using h
  have hboundlim : Tendsto (fun n =>
      (1 + (θ n : ℝ≥0∞)) * lipschitzPreEnergy μ f +
        ((2 : ℝ≥0∞)⁻¹ * ((θ n : ℝ≥0∞) ^ 2 + θ n)) *
          ENNReal.ofReal (‖hf.toLp f‖ ^ 2)) atTop (𝓝 (lipschitzPreEnergy μ f)) := by
    have hA := ENNReal.Tendsto.mul_const
      ((tendsto_const_nhds (x := (1 : ℝ≥0∞))).add hθlim) (Or.inr hEf)
    have hp : Tendsto (fun n => (θ n : ℝ≥0∞) ^ 2 + θ n) atTop (𝓝 0) := by
      simpa only [zero_pow (by norm_num : 2 ≠ 0), zero_add] using
        (ENNReal.Tendsto.pow (n := 2) hθlim).add hθlim
    have hB := ((ENNReal.continuous_const_mul (a := (2 : ℝ≥0∞)⁻¹) (by norm_num)).tendsto 0).comp
      hp
    have hC := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (‖hf.toLp f‖ ^ 2)) hB
      (Or.inr ENNReal.ofReal_ne_top)
    simpa using hA.add hC
  have hlt : lipschitzPreEnergy μ f < lipschitzPreEnergy μ f + ENNReal.ofReal ε :=
    ENNReal.lt_add_right hEf (ne_of_gt (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨n, hn1, hn2⟩ := (hscalar.eventually (ball_mem_nhds (hf.toLp f) hε)).and
    (hboundlim.eventually (Iio_mem_nhds hlt)) |>.exists
  exact ⟨v n, ‖χ n‖₊ * K + ‖f‖₊ * θ n,
    BoundedContinuousFunction.lipschitzWith_mul_real (hχLip n) hK,
    (hχc n).mul_right, hv n, hn1, (he n).trans_lt hn2⟩

/-- Every finite-energy class has a compactly supported Lipschitz recovery sequence
whose preenergies converge to its actual Cheeger energy. -/
theorem exists_compact_cheegerEnergy_recovery (o : X) {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) :
    ∃ (f : ℕ → X →ᵇ ℝ) (K : ℕ → ℝ≥0) (_ : ∀ n, LipschitzWith (K n) (f n))
      (_ : ∀ n, HasCompactSupport (f n : X → ℝ)) (hf : ∀ n, MemLp (f n) 2 μ),
      Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 u) ∧
      Tendsto (fun n => lipschitzPreEnergy μ (f n)) atTop (𝓝 (cheegerEnergy μ u)) := by
  obtain ⟨f, K, hK, hf, hlim, hE⟩ := exists_cheegerEnergy_recovery u hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hE.eventually (Iio_mem_nhds (lt_top_iff_ne_top.mpr hu)))
  have hfinite (n : ℕ) : lipschitzPreEnergy μ (f (n + N)) ≠ ∞ :=
    (hN (n + N) (Nat.le_add_left N n)).ne
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose v L hL hc hv hnear hEv using fun n =>
    exists_compact_lipschitz_preEnergy_approximation o (f (n + N))
      (hK (n + N)) (hf (n + N)) (hfinite n) (hr n)
  have hshift := hlim.comp (tendsto_add_atTop_nat N)
  have hvlim : Tendsto (fun n => (hv n).toLp (v n)) atTop (𝓝 u) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hb : Tendsto (fun n => r n + dist ((hf (n + N)).toLp (f (n + N))) u)
        atTop (𝓝 0) := by
      simpa using hr0.add (tendsto_iff_dist_tendsto_zero.mp hshift)
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hb
    calc
      _ ≤ dist ((hv n).toLp (v n)) ((hf (n + N)).toLp (f (n + N))) +
          dist ((hf (n + N)).toLp (f (n + N))) u := dist_triangle _ _ _
      _ ≤ _ := add_le_add (hnear n).le le_rfl
  have hupper : Tendsto (fun n => lipschitzPreEnergy μ (f (n + N)) + ENNReal.ofReal (r n))
      atTop (𝓝 (cheegerEnergy μ u)) := by
    simpa only [Function.comp_apply, ENNReal.ofReal_zero, add_zero] using
      (hE.comp (tendsto_add_atTop_nat N)).add
        (ENNReal.continuous_ofReal.tendsto 0 |>.comp hr0)
  refine ⟨v, L, hL, hc, hv, hvlim, ?_⟩
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_ (by isBoundedDefault) (by isBoundedDefault)
  · exact (cheegerEnergy_le_liminf hvlim).trans
      (liminf_le_liminf (Eventually.of_forall fun n =>
        cheegerEnergy_le_lipschitzPreEnergy (v n) (hL n) (hv n)))
  · exact (limsup_le_limsup (Eventually.of_forall fun n => (hEv n).le)).trans hupper.limsup_eq.le


/-- Compactly supported Lipschitz sequences give the same relaxed energy,
including infinite energy. -/
theorem cheegerEnergy_eq_iInf_liminf_compact (o : X) (μ : Measure X) (u : Lp ℝ 2 μ) :
    cheegerEnergy μ u =
      ⨅ (f : ℕ → X →ᵇ ℝ) (K : ℕ → ℝ≥0) (_ : ∀ n, LipschitzWith (K n) (f n))
        (_ : ∀ n, HasCompactSupport (f n : X → ℝ)) (hf : ∀ n, MemLp (f n) 2 μ)
        (_ : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 u)),
        liminf (fun n => lipschitzPreEnergy μ (f n)) atTop := by
  apply le_antisymm
  · refine le_iInf fun f => le_iInf fun K => le_iInf fun hK => le_iInf fun _hc =>
      le_iInf fun hf => le_iInf fun hlim => ?_
    exact (cheegerEnergy_le_liminf hlim).trans
      (liminf_le_liminf (Eventually.of_forall fun n =>
        cheegerEnergy_le_lipschitzPreEnergy (f n) (hK n) (hf n)))
  · by_cases hu : cheegerEnergy μ u = ∞
    · rw [hu]; exact le_top
    · obtain ⟨f, K, hK, hc, hf, hlim, hE⟩ := exists_compact_cheegerEnergy_recovery o u hu
      exact iInf_le_of_le f (iInf_le_of_le K (iInf_le_of_le hK (iInf_le_of_le hc
        (iInf_le_of_le hf (iInf_le_of_le hlim hE.liminf_eq.le)))))

end MeasureTheory
