/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.WeylFourierAmplitudes

/-! # A reusable amplitude recurrence engine for smooth lower-order perturbations -/

noncomputable section
open Set Filter Function MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing
open RicciFlow.VolumeDichotomy.ParabolicFourier
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "X" => ℝ × E
local notation "P" => ℝ × ℝ × (E →L[ℝ] ℝ)
local notation "μ" => Measure.prod (volume : Measure ℝ) (modelHaar (E := E))

/-- Once each exact integration-by-parts step gains the parabolic scale,
compact parameter bounds give decay of every order. No equation or principal
symbol is postulated here: the consumer supplies its proved recurrence. -/
theorem parabolic_decay_of_amplitude_recurrence {K : Set X} (hK : IsCompact K)
    {u : X → ℝ} (hu : IntegrableOn u K μ) (B : ℕ → P → X → ℂ)
    (continuous : ∀ n, ContinuousOn (uncurry (B n))
      ((Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℝ × (E →L[ℝ] ℝ)) 1) ×ˢ K))
    (recurrence : ∀ j (h : ℝ), h ∈ Ioc (0 : ℝ) 1 → ∀ (τ : ℝ) (ξ : E →L[ℝ] ℝ),
      ‖(τ, ξ)‖ = 1 →
      (∫ z in K, (u z : ℂ) * (wave (phase h τ ξ) z * B j (h, τ, ξ) z) ∂μ) =
        (h : ℂ) * ∫ z in K,
          (u z : ℂ) * (wave (phase h τ ξ) z * B (j + 1) (h, τ, ξ) z) ∂μ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ), h ∈ Ioc (0 : ℝ) 1 →
      ∀ (τ : ℝ) (ξ : E →L[ℝ] ℝ), ‖(τ, ξ)‖ = 1 →
      ‖∫ z in K, (u z : ℂ) * (wave (phase h τ ξ) z * B 0 (h, τ, ξ) z) ∂μ‖ ≤ h ^ n * C := by
  let H : Set P := Icc (0 : ℝ) 1 ×ˢ Metric.sphere 0 1
  have compact : IsCompact H := isCompact_Icc.prod (isCompact_sphere _ _)
  obtain ⟨D,bd⟩ := (compact.prod hK).exists_bound_of_continuousOn (continuous n)
  let C := max D 0 * ∫ z in K, |u z| ∂μ
  refine ⟨C,mul_nonneg (le_max_right _ _) (integral_nonneg fun _ => abs_nonneg _),?_⟩
  intro h hh τ ξ hnorm
  let θ : P := (h, τ, ξ)
  have member : θ ∈ H :=
    ⟨⟨hh.1.le,hh.2⟩,by simpa only [Metric.mem_sphere,dist_zero_right] using hnorm⟩
  let pair := fun j => ∫ z in K, (u z : ℂ) * (wave (phase h τ ξ) z * B j θ z) ∂μ
  have power (j : ℕ) : pair 0 = (h : ℂ) ^ j * pair j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have step := recurrence j h hh τ ξ hnorm
      change pair j = (h : ℂ) * pair (j + 1) at step
      calc
        pair 0 = (h : ℂ) ^ j * (h * pair (j + 1)) := by rw [← step]; exact ih
        _ = _ := by rw [pow_succ]; ring
  have bound : ‖pair n‖ ≤ C := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ z in K, max D 0 * |u z| ∂μ := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (hu.abs.const_mul _)
        filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
        simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_wave,one_mul]
        rw [mul_comm (max D 0)]
        exact mul_le_mul_of_nonneg_left ((bd (θ,z) ⟨member,hz⟩).trans (le_max_left _ _))
          (abs_nonneg _)
      _ = C := integral_const_mul ..
  change ‖pair 0‖ ≤ _
  rw [power n,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh.1]
  exact mul_le_mul_of_nonneg_left bound (pow_nonneg hh.1.le n)

end RicciFlow.VolumeDichotomy.Closing
