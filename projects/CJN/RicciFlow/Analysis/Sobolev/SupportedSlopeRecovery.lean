/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.SupportedCheegerRecovery
import RicciFlow.Analysis.Sobolev.StrongSlopeRecovery

/-!
# Exact support-preserving recovery of canonical slopes

Finite-energy classes supported in a closed ball have bounded Lipschitz recovery
inside a prescribed larger closed ball, with simultaneous scalar L2, raw-energy
and strong canonical-slope convergence. No measure finiteness is required.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction RealInnerProductSpace
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Finite-energy functions supported in a closed ball admit exact recovery
inside a larger closed ball, including strong L2 convergence of their raw slopes. -/
theorem exists_supported_cheegerEnergy_slope_recovery (o : X) {μ : Measure X}
    (u : Lp ℝ 2 μ) (hu : cheegerEnergy μ u ≠ ∞) {a b : ℝ} (hab : a < b)
    (hsupp : ∀ᵐ x ∂μ, x ∉ closedBall o a → u x = 0) :
    ∃ (f : ℕ → X →ᵇ ℝ) (K : ℕ → ℝ≥0) (_ : ∀ n, LipschitzWith (K n) (f n))
      (_ : ∀ n, HasCompactSupport (f n : X → ℝ))
      (_ : ∀ n, tsupport (f n : X → ℝ) ⊆ closedBall o b)
      (hf : ∀ n, MemLp (f n) 2 μ)
      (hs : ∀ n, MemLp (fun x => (asymptoticLipschitz (f n) x).toReal) 2 μ),
      Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 u) ∧
      Tendsto (fun n => lipschitzPreEnergy μ (f n)) atTop (𝓝 (cheegerEnergy μ u)) ∧
      Tendsto (fun n => (hs n).toLp (fun x => (asymptoticLipschitz (f n) x).toReal))
        atTop (𝓝 (minimalRelaxedSlope u hu)) := by
  obtain ⟨f, K, hK, hfc, hfs, hf, hlim, hE⟩ :=
    exists_cheegerEnergy_recovery_supported_closedBall o u hu hab hsupp
  obtain ⟨σ, hσ, hs, hslim⟩ := exists_subsequence_slope_tendsto_minimalRelaxedSlope
    u hu f K hK hf hlim hE
  exact ⟨fun n => f (σ n), fun n => K (σ n), fun n => hK (σ n),
    fun n => hfc (σ n), fun n => hfs (σ n), fun n => hf (σ n), hs,
    hlim.comp hσ.tendsto_atTop, hE.comp hσ.tendsto_atTop, hslim⟩
end MeasureTheory
