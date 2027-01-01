/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeMixedLaw
import OriginalLogarithmicMeanSources

/-! # Moving mass on a fiber, including singular anchors -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The logarithmic mean is used with the constant test on the
outer ball. Its scale t can depend on the anchor. The density
lower bound has exactly the opposite power. -/
def nativeMovingConcentrationContract : Prop :=
  ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (σ : Measure X) [IsFiniteMeasure σ] (S : Set X) (a : X), a ∈ closure S →
    ∀ (d : ℕ) (c D L b t : ℝ), 0 < c → 0 < D → 0 < L → 0 < b → 0 < t →
    (∀ᶠ y in 𝓝[S] a, nativeLogarithmicTest (σ.restrict (Metric.ball a t))
      d c D (L / t ^ d) (fun _ => 1) y) →
    ∀ k : X → ℝ, Integrable k σ → (∀ᵐ z ∂σ, 0 ≤ k z) →
    (∀ᵐ z ∂σ.restrict (Metric.ball a t), b ≤ t ^ d * k z) →
    ∀ (W : X → ℝ) (A B : ℝ), Measurable W → 0 ≤ A → 0 ≤ B →
    let μ := σ.withDensity (fun z => ENNReal.ofReal (k z))
    nativeMixedStokes σ μ W A B →
    IsFiniteMeasure μ ∧ μ.real univ = σ.real univ ∧
    c * D * b / (2 * L) ≤ μ.real (Metric.ball a t) ∧
    ∀ (ψ : ℝ → ℝ) (J : ℝ), ContDiff ℝ ∞ ψ → 0 ≤ J → (∀ s, |deriv ψ s| ≤ J) →
      (∫ z, ψ (W z) ∂μ) ≤ (∫ z, ψ (W z) ∂σ) +
        J * Real.sqrt (2 * A * B * σ.real univ)

private theorem density_ball {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {σ : Measure X} {k : X → ℝ} (hk : Integrable k σ) (hk0 : ∀ᵐ z ∂σ, 0 ≤ k z)
    (a : X) (t : ℝ) :
    (σ.withDensity (fun z => ENNReal.ofReal (k z))).real (Metric.ball a t) =
      ∫ z in Metric.ball a t, k z ∂σ := by
  rw [← setIntegral_one_eq_measureReal, setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    hk.restrict.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ Metric.isOpen_ball.measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hk0] with z hz
  simp [ENNReal.toReal_ofReal hz]

/-- At scale t choose the outer ball around a, derive its unweighted
mass, then cancel the reciprocal power in the moving density. -/
theorem native_moving_concentration : nativeMovingConcentrationContract := by
  intro X _ _ _ σ _ S a ha d c D L b t hc hD hL hb ht hlog k hk hk0 hk1 W A B hW hA hB μ hs
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hk.2
  obtain ⟨hm, hbound⟩ := native_mixed_law σ μ W A B hW hA hB hs
  refine ⟨hμ, hm, ?_, ?_⟩
  · have h := native_logarithmic_mean S a ha (σ.restrict (Metric.ball a t)) d c D
      (L / t ^ d) hc hD (by positivity) (fun _ => 1) (integrable_const _)
      (Eventually.of_forall fun _ => zero_le_one) continuousAt_const hlog
    rw [setIntegral_one_eq_measureReal] at h
    have hl : c * D * t ^ d ≤ 2 * L * σ.real (Metric.ball a t) := by
      field_simp at h
      linarith only [h]
    have hi := integral_mono_ae (integrable_const b) (hk.restrict.const_mul (t ^ d)) hk1
    rw [setIntegral_const, smul_eq_mul, integral_const_mul] at hi
    rw [density_ball hk hk0 a t, div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (pow_pos ht d)
    linarith only [mul_le_mul_of_nonneg_right hl hb.le,
      mul_le_mul_of_nonneg_left hi hL.le]
  · intro ψ J hψ hJ hψJ
    have hh := (abs_le.mp (hbound ψ J hψ hJ hψJ)).2
    linarith only [hh]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_moving_concentration))

end DifferentialGeometry.PDE.RicciFlow
end
