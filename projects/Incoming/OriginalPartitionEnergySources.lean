/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePartitionEnergy
import OriginalMixedLawSources

/-! # Partition energy in the moving concentration estimate -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The derivative bound depends on the product of the potential
bound B and the overlap error α, with fixed mixed trace cost M. -/
def nativeChartConcentrationContract : Prop :=
  ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (σ : Measure X) [IsFiniteMeasure σ] (S : Set X) (a : X), a ∈ closure S →
    ∀ (d : ℕ) (c D L b t : ℝ), 0 < c → 0 < D → 0 < L → 0 < b → 0 < t →
    (∀ᶠ y in 𝓝[S] a, nativeLogarithmicTest (σ.restrict (Metric.ball a t))
      d c D (L / t ^ d) (fun _ => 1) y) →
    ∀ k : X → ℝ, Integrable k σ → (∀ᵐ z ∂σ, 0 ≤ k z) →
    (∀ᵐ z ∂σ.restrict (Metric.ball a t), b ≤ t ^ d * k z) →
    ∀ (W : X → ℝ) (α M B : ℝ), Measurable W → 0 ≤ α → 0 ≤ M → 0 ≤ B →
    let μ := σ.withDensity (fun z => ENNReal.ofReal (k z))
    (∃ ℓ p u q : X → ℝ, Integrable ℓ σ ∧ Integrable ℓ μ ∧ (∀ z, |ℓ z| ≤ B) ∧
      Integrable p σ ∧ Integrable u σ ∧ Integrable q σ ∧
      (∀ᵐ z ∂σ, 0 ≤ p z ∧ 0 ≤ q z ∧
        ∀ t : ℝ, 0 ≤ p z * (t * t) + 2 * u z * t + q z) ∧
      nativePartitionGreen σ p α M ∧
      (∫ z, q z ∂σ) = (∫ z, ℓ z ∂σ) - ∫ z, ℓ z ∂μ ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
        (∫ z, ψ (W z) ∂μ) = (∫ z, ψ (W z) ∂σ) - ∫ z, deriv ψ (W z) * u z ∂σ) →
    IsFiniteMeasure μ ∧ μ.real univ = σ.real univ ∧
    c * D * b / (2 * L) ≤ μ.real (Metric.ball a t) ∧
    ∀ (ψ : ℝ → ℝ) (J : ℝ), ContDiff ℝ ∞ ψ → 0 ≤ J → (∀ s, |deriv ψ s| ≤ J) →
      (∫ z, ψ (W z) ∂μ) ≤ (∫ z, ψ (W z) ∂σ) +
        J * Real.sqrt (4 * (α * B) * M * σ.real univ)

/-- Use the compact Green differences instead of an a priori
integrated energy for the patched scalar. -/
theorem native_chart_concentration : nativeChartConcentrationContract := by
  intro X _ _ _ σ _ S a ha d c D L b t hc hD hL hb ht hlog k hk hk0 hk1 W α M B hW
    hα hM hB μ hs
  obtain ⟨ℓ, p, u, q, hi, hj, hℓ, hp, hu, hq, hpos, hg, hqeq, hψ⟩ := hs
  have hst : nativeMixedStokes σ μ W (2 * α * M) B :=
    ⟨ℓ, p, u, q, hi, hj, hℓ, hp, hu, hq, hpos,
      native_partition_energy σ p α M hp hα hg, hqeq, hψ⟩
  have h := native_moving_concentration σ S a ha d c D L b t hc hD hL hb ht hlog k hk hk0 hk1
    W (2 * α * M) B hW (by positivity) hB hst
  rw [show 4 * (α * B) * M * σ.real univ = 2 * (2 * α * M) * B * σ.real univ by ring]
  exact h

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_concentration))

end DifferentialGeometry.PDE.RicciFlow
end
