/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPotentialDecay
import RicciFlow.VolumeDichotomy.WeylFourierFrequency

/-! # Ordinary Fourier decay from the potential amplitude recurrence -/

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
local notation "Idx" => Fin (Module.finrank ℝ E)
local notation "μ" => Measure.prod (volume : Measure ℝ) (modelHaar (E := E))

/-- Normalizing the frequency is independent of the zeroth-order coefficient. -/
theorem covector_decay_of_parabolic_bounds {K : Set X} (u : X → ℝ) (χ : X → ℂ)
    (normalized : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ), h ∈ Ioc (0 : ℝ) 1 →
      ∀ (τ : ℝ) (ξ : E →L[ℝ] ℝ), ‖(τ, ξ)‖ = 1 →
        ‖∫ z in K, (u z : ℂ) * (wave (phase h τ ξ) z * χ z) ∂μ‖ ≤ h ^ n * C)
    (n : ℕ) :
    ∃ C : ℝ, ∀ (τ : ℝ) (ξ : E →L[ℝ] ℝ), (1 + |τ| + ‖ξ‖) ^ n *
      ‖∫ z in K, (u z : ℂ) * (wave (phase 1 τ ξ) z * χ z) ∂μ‖ ≤ C := by
  obtain ⟨D,hD,hb⟩ := normalized (2*n)
  let M := ∫ z in K, ‖(u z : ℂ)*χ z‖ ∂μ
  refine ⟨3 ^ n * max M D,?_⟩
  intro τ ξ
  by_cases hbig : 1 ≤ max |τ| ‖ξ‖
  · obtain ⟨h,hh,hn,hw⟩ := exists_normalizing_scale τ ξ hbig
    have hh0 := hh.1.ne'
    have he : phase h (h ^ 2*τ) (h • ξ) = phase 1 τ ξ := by
      apply ContinuousLinearMap.ext
      intro z
      simp [phase,hh0,smul_eq_mul]
    have hscaled := hb h hh _ _ hn
    rw [he, pow_mul] at hscaled
    apply (mul_le_mul_of_nonneg_left hscaled (by positivity)).trans
    calc
      _ = ((1+|τ|+‖ξ‖)*h ^ 2) ^ n*D := by rw [mul_pow]; ring
      _ ≤ 3 ^ n * max M D := mul_le_mul (pow_le_pow_left₀ (by positivity) hw n)
        (le_max_right _ _) hD (by positivity)
  · have hlow := max_lt_iff.mp (lt_of_not_ge hbig)
    have hw : 1+|τ|+‖ξ‖ ≤ 3 := by linarith [hlow.1,hlow.2]
    have hb' : ‖∫ z in K, (u z : ℂ)*(wave (phase 1 τ ξ) z*χ z) ∂μ‖ ≤ M := by
      apply (norm_integral_le_integral_norm _).trans_eq
      simp [M, norm_wave]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hw n) (hb'.trans (le_max_left _ _))
      (norm_nonneg _) (by positivity)

/-- Every compact smooth test of an actual potential-equation solution has
ordinary Fourier decay of every polynomial order. -/
theorem potential_decay_covectors {Ω K : Set X} (op : IsOpen Ω)
    (compact : IsCompact K) (sub : K ⊆ Ω)
    {A : X → Matrix Idx Idx ℝ} {β : X → Idx → ℝ} {c u : X → ℝ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω)
    (sc : ContDiffOn ℝ ∞ c Ω) (pos : ∀ z ∈ Ω, (A z).PosDef)
    (weak : StationaryPotentialDistributionalEquation (modelHaar (E := E)) A β c u Ω)
    {χ : X → ℂ} (sχ : ContDiff ℝ ∞ χ) (support : tsupport χ ⊆ K) (n : ℕ) :
    ∃ C : ℝ, ∀ (τ : ℝ) (ξ : E →L[ℝ] ℝ), (1 + |τ| + ‖ξ‖) ^ n *
      ‖∫ z in K, (u z : ℂ) * (wave (phase 1 τ ξ) z * χ z) ∂μ‖ ≤ C :=
  covector_decay_of_parabolic_bounds u χ
    (potential_decay_normalized op compact sub sA sB pos sc weak sχ support) n

end RicciFlow.VolumeDichotomy.Closing
