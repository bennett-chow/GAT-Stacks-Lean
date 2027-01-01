/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.WeylFourierAmplitudes

/-! # From parabolic frequency dilations to ordinary polynomial decay -/

noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry.Integral.Measure
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.ParabolicFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "X" => ℝ × E
local notation "Idx" => Fin (Module.finrank ℝ E)
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "μ" => Measure.prod (volume : Measure ℝ) (modelHaar (E := E))

omit [FiniteDimensional ℝ E] in
/-- Each large frequency is a parabolic dilate of a frequency on the fixed unit sphere.
Two powers of the small parameter control one ordinary Fourier weight. -/
theorem exists_normalizing_scale (τ : ℝ) (ξ : E →L[ℝ] ℝ) (hbig : 1 ≤ max |τ| ‖ξ‖) :
    ∃ h ∈ Ioc (0:ℝ) 1, ‖(h^2*τ,h • ξ)‖ = 1 ∧ (1+|τ|+‖ξ‖)*h^2 ≤ 3 := by
  let R := max (Real.sqrt |τ|) ‖ξ‖
  have ht : |τ| ≤ R^2 := by
    calc |τ| = (Real.sqrt |τ|)^2 := (Real.sq_sqrt (abs_nonneg τ)).symm
         _ ≤ R^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
  have hx : ‖ξ‖ ≤ R := le_max_right _ _
  have hR : 1 ≤ R := by
    rcases le_max_iff.mp hbig with h | h
    · exact (Real.one_le_sqrt.mpr h).trans (le_max_left _ _)
    · exact h.trans hx
  have hpos : 0 < R := by linarith
  refine ⟨R⁻¹,⟨inv_pos.mpr hpos,inv_le_one_of_one_le₀ hR⟩,?_,?_⟩
  · rw [Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    apply le_antisymm
    · apply max_le
      · rw [inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hpos), mul_one]; exact ht
      · rw [inv_mul_le_iff₀ hpos, mul_one]; exact hx
    · rcases le_total ‖ξ‖ (Real.sqrt |τ|) with h | h
      · apply le_max_of_le_left
        have he : R^2 = |τ| := by dsimp [R]; rw [max_eq_left h, Real.sq_sqrt (abs_nonneg τ)]
        rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hpos),one_mul,he]
      · apply le_max_of_le_right
        have he : R = ‖ξ‖ := max_eq_right h
        rw [inv_mul_eq_div, le_div_iff₀ hpos,one_mul,he]
  · rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hpos)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) hpos.le, sq_nonneg (R-1)]

theorem decay_covectors {Ω K : Set X} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {A : X → Matrix Idx Idx ℝ} {β : X → Idx → ℝ} {u : X → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω) (hp : ∀ z ∈ Ω, (A z).PosDef)
    (hu : RegularityHormanderEuclideanEquation A β u Ω)
    {χ : X → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K) (n : ℕ) :
    ∃ C : ℝ, ∀ τ : ℝ, ∀ ξ : E →L[ℝ] ℝ, (1+|τ|+‖ξ‖)^n *
      ‖∫ z in K, (u z : ℂ)*(wave (phase 1 τ ξ) z*χ z) ∂μ‖ ≤ C := by
  obtain ⟨D,hD,hb⟩ := decay_normalized hΩ hK hKΩ hA hβ hp hu hχ hχK (2*n)
  let M := ∫ z in K, ‖(u z : ℂ)*χ z‖ ∂μ
  refine ⟨3^n * max M D,?_⟩
  intro τ ξ
  by_cases hbig : 1 ≤ max |τ| ‖ξ‖
  · obtain ⟨h,hh,hn,hw⟩ := exists_normalizing_scale τ ξ hbig
    have hh0 := hh.1.ne'
    have he : phase h (h^2*τ) (h • ξ) = phase 1 τ ξ := by
      apply ContinuousLinearMap.ext
      intro z
      simp [phase,hh0,smul_eq_mul]
    have hscaled := hb h hh _ _ hn
    rw [he, pow_mul] at hscaled
    apply (mul_le_mul_of_nonneg_left hscaled (by positivity)).trans
    calc
      _ = ((1+|τ|+‖ξ‖)*h^2)^n*D := by rw [mul_pow]; ring
      _ ≤ 3^n * max M D := mul_le_mul (pow_le_pow_left₀ (by positivity) hw n)
        (le_max_right _ _) hD (by positivity)
  · have hlow := max_lt_iff.mp (lt_of_not_ge hbig)
    have hw : 1+|τ|+‖ξ‖ ≤ 3 := by linarith [hlow.1,hlow.2]
    have hb' : ‖∫ z in K, (u z : ℂ)*(wave (phase 1 τ ξ) z*χ z) ∂μ‖ ≤ M := by
      apply (norm_integral_le_integral_norm _).trans_eq
      simp [M, norm_wave]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hw n) (hb'.trans (le_max_left _ _))
      (norm_nonneg _) (by positivity)

end RicciFlow.VolumeDichotomy.ParabolicFourier
