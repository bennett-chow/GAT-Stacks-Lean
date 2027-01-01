/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopeRecovery
import RicciFlow.Analysis.Sobolev.CheegerEnergyMultiplier
import RicciFlow.Analysis.Estimates.MetricTestRecovery
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

/-!
# Recovery of Cheeger energy inside a fixed buffer

A finite-energy L2 class vanishing outside a closed ball admits bounded
Lipschitz recovery supported in any strictly larger closed ball. Scalar L2
convergence and convergence of the actual raw preenergies are simultaneous.
A cutoff is identically one near the smaller ball; its slope error is bounded
by a constant times the scalar L2 approximation error. No finiteness or local
finiteness of the measure is required.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Exact Cheeger-energy recovery with all supports inside one fixed larger ball. -/
theorem exists_cheegerEnergy_recovery_supported_closedBall (o : X) {μ : Measure X}
    (u : Lp ℝ 2 μ) (hu : cheegerEnergy μ u ≠ ∞) {a b : ℝ} (hab : a < b)
    (hsupp : ∀ᵐ x ∂μ, x ∉ closedBall o a → u x = 0) :
    ∃ (f : ℕ → X →ᵇ ℝ) (K : ℕ → ℝ≥0) (_ : ∀ n, LipschitzWith (K n) (f n))
      (_ : ∀ n, HasCompactSupport (f n : X → ℝ))
      (_ : ∀ n, tsupport (f n : X → ℝ) ⊆ closedBall o b) (hf : ∀ n, MemLp (f n) 2 μ),
      Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 u) ∧
      Tendsto (fun n => lipschitzPreEnergy μ (f n)) atTop (𝓝 (cheegerEnergy μ u)) := by
  let a' := (a + b) / 2
  have haa' : a < a' := by dsimp only [a']; linarith
  have ha'b : a' < b := by dsimp only [a']; linarith
  obtain ⟨χ, hχ, hχc, hχsupp, hχ01, hχone⟩ :=
    RicciFlow.Analysis.Estimates.exists_lipschitz_radial_cutoff o ha'b
      (isCompact_closedBall o b)
  let ψ : X →ᵇ ℝ := ofCompactSupport χ hχ.continuous hχc
  let L := Real.toNNReal (1 / (b - a'))
  let U := ball o a'
  have hψ : LipschitzWith L ψ := hχ
  have hU : IsOpen U := isOpen_ball
  have hAU : closedBall o a ⊆ U := closedBall_subset_ball haa'
  have hone (x : X) (hx : x ∈ U) : ψ x = 1 := hχone x (ball_subset_closedBall hx)
  have hu0 : ∀ᵐ x ∂μ, x ∉ U → u x = 0 := hsupp.mono fun x hx hnot =>
    hx (fun h => hnot (hAU h))
  have hfix : ψ.mulL2 μ u = u := by
    apply Lp.ext
    filter_upwards [ψ.coeFn_mulL2 μ u, hu0] with x hx h0
    rw [hx]
    by_cases hxU : x ∈ U
    · rw [hone x hxU, one_mul]
    · rw [h0 hxU, mul_zero]
  obtain ⟨f, K, hK, hf, hs, G, _hG, hflim, hVlim, henergy⟩ :=
    exists_cheegerEnergy_slope_recovery u hu
  let F (n : ℕ) := (hf n).toLp (f n)
  let V (n : ℕ) := (hs n).toLp (fun x => (asymptoticLipschitz (f n) x).toReal)
  let v (n : ℕ) : X →ᵇ ℝ := ψ * f n
  let J (n : ℕ) := ‖ψ‖₊ * K n + ‖f n‖₊ * L
  have hvLip (n : ℕ) : LipschitzWith (J n) (v n) :=
    BoundedContinuousFunction.lipschitzWith_mul_real hψ (hK n)
  have hv (n : ℕ) : MemLp (v n) 2 μ := ψ.memLp_top.mul (hf n)
  have hvlim : Tendsto (fun n => (hv n).toLp (v n)) atTop (𝓝 u) := by
    have hh := ((ψ.mulL2 μ).continuous.tendsto u).comp hflim
    rw [hfix] at hh
    convert hh using 1
    funext n
    exact (ψ.mulL2_toLp (hf n)).symm
  let W (n : ℕ) : Lp ℝ 2 μ := V n + (L : ℝ) • |F n - u|
  have hWlim : Tendsto W atTop (𝓝 G) := by
    have he : Tendsto (fun n => |F n - u|) atTop (𝓝 (0 : Lp ℝ 2 μ)) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [norm_abs_eq_norm, sub_self, norm_zero] using (hflim.sub_const u).norm
    simpa only [smul_zero, add_zero] using hVlim.add (he.const_smul (L : ℝ))
  have hslope (n : ℕ) : ∀ᵐ x ∂μ, (asymptoticLipschitz (v n) x).toReal ≤ W n x := by
    filter_upwards [hu0, (hs n).coeFn_toLp, (hf n).coeFn_toLp,
      Lp.coeFn_add (V n) ((L : ℝ) • |F n - u|), Lp.coeFn_smul (L : ℝ) |F n - u|,
      Lp.coeFn_abs (F n - u), Lp.coeFn_sub (F n) u] with x hx hV hF hA hB hC hD
    change (asymptoticLipschitz (v n) x).toReal ≤ (V n + (L : ℝ) • |F n - u|) x
    rw [hA, Pi.add_apply, hB, Pi.smul_apply, smul_eq_mul, hC,
      hD, Pi.sub_apply, show V n x = _ from hV, show F n x = _ from hF]
    by_cases hxU : x ∈ U
    · have heq : (v n : X → ℝ) =ᶠ[𝓝 x] f n := by
        filter_upwards [hU.mem_nhds hxU] with y hy
        change ψ y * f n y = f n y
        rw [hone y hy, one_mul]
      rw [asymptoticLipschitz_congr heq]
      exact le_add_of_nonneg_right (mul_nonneg L.coe_nonneg (abs_nonneg _))
    · have hp := asymptoticLipschitz_mul_le_of_bounded hψ
        (C := 1) (fun y => by
          change ‖χ y‖ ≤ (1 : ℝ)
          simpa only [NNReal.coe_one, Real.norm_of_nonneg (hχ01 y).1] using (hχ01 y).2)
        (f n) x
      simp only [ENNReal.coe_one, one_mul] at hp
      have hfin : asymptoticLipschitz (f n) x + (‖f n x‖₊ : ℝ≥0∞) * (L : ℝ≥0∞) ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨asymptoticLipschitz_ne_top (hK n) x,
        ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top⟩
      have ht := ENNReal.toReal_mono hfin hp
      rw [ENNReal.toReal_add (asymptoticLipschitz_ne_top (hK n) x)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)] at ht
      simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm, Real.norm_eq_abs] at ht
      rw [hx hxU, sub_zero]
      exact ht.trans_eq (by rw [mul_comm])
  have hupper (n : ℕ) : lipschitzPreEnergy μ (v n) ≤
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖W n‖ ^ 2) :=
    lipschitzPreEnergy_le_half_norm_sq_of_slope_le (hvLip n) (W n) (hslope n)
  have hElim : Tendsto (fun n => (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖W n‖ ^ 2))
      atTop (𝓝 (cheegerEnergy μ u)) := by
    rw [henergy]
    exact ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_ofReal.tendsto _).comp (hWlim.norm.pow 2))
      (Or.inr (by norm_num))
  refine ⟨v, J, hvLip, fun n => hχc.mul_right, fun n => ?_, hv, hvlim, ?_⟩
  · exact (tsupport_mul_subset_left (f := (ψ : X → ℝ)) (g := (f n : X → ℝ))).trans hχsupp
  · refine tendsto_of_le_liminf_of_limsup_le ?_ ?_ (by isBoundedDefault) (by isBoundedDefault)
    · exact (cheegerEnergy_le_liminf hvlim).trans
        (liminf_le_liminf (Eventually.of_forall fun n =>
          cheegerEnergy_le_lipschitzPreEnergy (v n) (hvLip n) (hv n)))
    · exact (limsup_le_limsup (Eventually.of_forall hupper)).trans hElim.limsup_eq.le
end MeasureTheory
