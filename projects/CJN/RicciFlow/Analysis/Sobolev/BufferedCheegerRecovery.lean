/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.CheegerEnergy
import RicciFlow.Topology.MetricSpace.AsymptoticLipschitzCalculus
import RicciFlow.Topology.MetricSpace.AsymptoticLipschitzMultiplier
import RicciFlow.Analysis.Estimates.MetricTestRecovery

/-! Cheeger recovery in one prescribed support buffer. If the measure is
carried by a smaller open ball, a fixed cutoff is locally one almost everywhere.
Multiplication preserves the actual L2 classes and preenergies, so recovery
can be localized in a fixed larger closed ball without any added energy. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace RicciFlow.Analysis.Sobolev

/-- An observation measure carried by a smaller ball has a Cheeger recovery
sequence in one fixed larger support buffer. The cutoff is locally one on the
observation, so both the scalar classes and the actual preenergies are preserved. -/
theorem exists_cheegerEnergy_recovery_supported_in_ball
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X]
    (o : X) {a b : ℝ} (hab : a < b) {μ : Measure X}
    (hμ : ∀ᵐ x ∂μ, x ∈ Metric.ball o a)
    (u : Lp ℝ 2 μ) (hu : cheegerEnergy μ u ≠ (⊤ : ℝ≥0∞)) :
    ∃ (f : ℕ → X →ᵇ ℝ) (K : ℕ → ℝ≥0) (_ : ∀ n, LipschitzWith (K n) (f n))
      (_ : ∀ n, HasCompactSupport (f n : X → ℝ))
      (_ : ∀ n, tsupport (f n : X → ℝ) ⊆ Metric.closedBall o b)
      (hf : ∀ n, MemLp (f n) 2 μ),
      Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 u) ∧
      Tendsto (fun n => lipschitzPreEnergy μ (f n)) atTop (𝓝 (cheegerEnergy μ u)) := by
  obtain ⟨ψ, K, hK, hψ, hlim, hE⟩ := exists_cheegerEnergy_recovery u hu
  obtain ⟨χ, hχ, hχc, hχs, hχ01, hχone⟩ :=
    Estimates.exists_lipschitz_radial_cutoff o hab (isCompact_closedBall o b)
  let χb : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup χ hχ.continuous 1
    (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hχ01 x).1]; exact (hχ01 x).2)
  let f (n : ℕ) : X →ᵇ ℝ := χb * ψ n
  have heq (n : ℕ) : (f n : X → ℝ) =ᵐ[μ] ψ n := by
    filter_upwards [hμ] with x hx
    change χ x * ψ n x = ψ n x
    rw [hχone x (Metric.ball_subset_closedBall hx), one_mul]
  have hf (n : ℕ) : MemLp (f n) 2 μ := (hψ n).ae_eq (heq n).symm
  have hslope (n : ℕ) : asymptoticLipschitz (f n) =ᵐ[μ] asymptoticLipschitz (ψ n) := by
    filter_upwards [hμ] with x hx
    apply asymptoticLipschitz_congr
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    change χ y * ψ n y = ψ n y
    rw [hχone y (Metric.ball_subset_closedBall hy), one_mul]
  have hpre (n : ℕ) : lipschitzPreEnergy μ (f n) = lipschitzPreEnergy μ (ψ n) := by
    unfold lipschitzPreEnergy
    congr 1
    apply lintegral_congr_ae
    filter_upwards [hslope n] with x hx
    rw [hx]
  have hLp (n : ℕ) : (hf n).toLp (f n) = (hψ n).toLp (ψ n) :=
    MemLp.toLp_congr (hf n) (hψ n) (heq n)
  refine ⟨f, fun n => ‖χb‖₊ * K n + ‖ψ n‖₊ * Real.toNNReal (1 / (b - a)),
    fun n => BoundedContinuousFunction.lipschitzWith_mul_real hχ (hK n),
    fun n => hχc.mul_right, fun n => tsupport_mul_subset_left.trans hχs, hf, ?_, ?_⟩
  · simpa only [hLp] using hlim
  · simpa only [hpre] using hE

end RicciFlow.Analysis.Sobolev
