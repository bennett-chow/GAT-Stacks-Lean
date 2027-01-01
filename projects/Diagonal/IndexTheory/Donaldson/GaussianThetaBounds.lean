import IndexTheory.Donaldson.HalfShiftedTheta
import IndexTheory.Donaldson.Reduction

/-!
# Uniform bounds for theta series with a lower bound on the exponents

These are estimates for an actual complex exponential series.  Summability at
one positive height is an explicit hypothesis; proving this hypothesis for a
general positive integral lattice remains a separate geometric-analysis task.
No Poisson transformation or lattice characterization is assumed here.
-/

namespace IndexTheory.Donaldson
open Complex

universe u

/-- The complex exponential series associated to a real exponent function. -/
noncomputable def gaussianTheta {ι : Type u} (weight : ι → ℝ) (τ : ℂ) : ℂ :=
  ∑' v, exp (Real.pi * I * (weight v : ℂ) * τ)

theorem norm_gaussianTheta_term {ι : Type u} (weight : ι → ℝ) (v : ι) (τ : ℂ) :
    ‖exp (Real.pi * I * (weight v : ℂ) * τ)‖ = Real.exp (-Real.pi * weight v * τ.im) := by
  rw [norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- A termwise majorant valid at every real part of `τ`. -/
theorem gaussianTheta_term_bound {ι : Type u} {weight : ι → ℝ} {a y₀ : ℝ}
    (ha : ∀ v, a ≤ weight v) {τ : ℂ} (hy : y₀ ≤ τ.im) (v : ι) :
    ‖exp (Real.pi * I * (weight v : ℂ) * τ)‖ ≤
      Real.exp (-Real.pi * a * (τ.im - y₀)) * Real.exp (-Real.pi * weight v * y₀) := by
  rw [norm_gaussianTheta_term, ← Real.exp_add, Real.exp_le_exp]
  have h := mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (ha v)))
    (sub_nonneg.mpr hy)
  nlinarith

/-- Absolute convergence propagates from one height to all greater heights,
provided the exponents have a uniform lower bound. -/
theorem summable_norm_gaussianTheta_of_le {ι : Type u} {weight : ι → ℝ} {a y₀ : ℝ}
    (ha : ∀ v, a ≤ weight v)
    (hs : Summable (fun v => Real.exp (-Real.pi * weight v * y₀)))
    {τ : ℂ} (hy : y₀ ≤ τ.im) :
    Summable (fun v => ‖exp (Real.pi * I * (weight v : ℂ) * τ)‖) :=
  .of_nonneg_of_le (fun _ => norm_nonneg _) (gaussianTheta_term_bound ha hy)
    (hs.mul_left (Real.exp (-Real.pi * a * (τ.im - y₀))))

/-- Complex summability at all greater heights. -/
theorem summable_gaussianTheta_of_le {ι : Type u} {weight : ι → ℝ} {a y₀ : ℝ}
    (ha : ∀ v, a ≤ weight v)
    (hs : Summable (fun v => Real.exp (-Real.pi * weight v * y₀)))
    {τ : ℂ} (hy : y₀ ≤ τ.im) :
    Summable (fun v => exp (Real.pi * I * (weight v : ℂ) * τ)) :=
  (summable_norm_gaussianTheta_of_le ha hs hy).of_norm

/-- Quantitative uniform estimate from one convergent Gaussian majorant. -/
theorem norm_gaussianTheta_le {ι : Type u} {weight : ι → ℝ} {a y₀ : ℝ}
    (ha : ∀ v, a ≤ weight v)
    (hs : Summable (fun v => Real.exp (-Real.pi * weight v * y₀)))
    {τ : ℂ} (hy : y₀ ≤ τ.im) :
    ‖gaussianTheta weight τ‖ ≤ Real.exp (-Real.pi * a * (τ.im - y₀)) *
      ∑' v, Real.exp (-Real.pi * weight v * y₀) := by
  have hn := summable_norm_gaussianTheta_of_le ha hs hy
  refine (norm_tsum_le_tsum_norm hn).trans ?_
  convert hn.tsum_mono (hs.mul_left (Real.exp (-Real.pi * a * (τ.im - y₀))))
    (gaussianTheta_term_bound ha hy) using 1
  rw [tsum_mul_left]

/-- The bound in normalized form: the constant depends only on the reference
height and exponent function, not on `τ`. -/
theorem norm_gaussianTheta_div_exp_le {ι : Type u} {weight : ι → ℝ} {a y₀ : ℝ}
    (ha : ∀ v, a ≤ weight v)
    (hs : Summable (fun v => Real.exp (-Real.pi * weight v * y₀)))
    {τ : ℂ} (hy : y₀ ≤ τ.im) :
    ‖gaussianTheta weight τ‖ / Real.exp (-Real.pi * a * τ.im) ≤
      Real.exp (Real.pi * a * y₀) * ∑' v, Real.exp (-Real.pi * weight v * y₀) := by
  rw [div_le_iff₀ (Real.exp_pos _)]
  calc
    ‖gaussianTheta weight τ‖ ≤ Real.exp (-Real.pi * a * (τ.im - y₀)) *
        ∑' v, Real.exp (-Real.pi * weight v * y₀) := norm_gaussianTheta_le ha hs hy
    _ = _ := by
      rw [show -Real.pi * a * (τ.im - y₀) =
        Real.pi * a * y₀ + -Real.pi * a * τ.im by ring, Real.exp_add]
      ring

/-- Uniform boundedness of the shadow quotient, with an explicit constant.
Only convergence at the reference height and the exponent lower bound remain
as hypotheses; the denominator estimate is already proved. -/
theorem norm_gaussianTheta_div_halfShiftedTheta_pow_le {ι : Type u}
    {weight : ι → ℝ} (n : ℕ) {y₀ : ℝ}
    (ha : ∀ v, (n : ℝ) / 4 ≤ weight v)
    (hs : Summable (fun v => Real.exp (-Real.pi * weight v * y₀)))
    {τ : ℂ} (hy : y₀ ≤ τ.im) (hstrip : 1 / 2 ≤ τ.im) :
    ‖gaussianTheta weight τ / halfShiftedTheta τ ^ n‖ ≤
      Real.exp (Real.pi * ((n : ℝ) / 4) * y₀) *
        ∑' v, Real.exp (-Real.pi * weight v * y₀) := by
  have hd : Real.exp (-Real.pi * ((n : ℝ) / 4) * τ.im) ≤
      ‖halfShiftedTheta τ‖ ^ n := by
    calc
      Real.exp (-Real.pi * ((n : ℝ) / 4) * τ.im) =
          Real.exp (-Real.pi * τ.im / 4) ^ n := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_norm_halfShiftedTheta hstrip) n
  rw [norm_div, norm_pow]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) (Real.exp_pos _) hd).trans
    (norm_gaussianTheta_div_exp_le ha hs hy)

section IntegralShadow

variable {V : Type u} [AddCommGroup V] [Module ℤ V]

/-- The exponent of the shadow term indexed by `v`: writing it as
`Q(2v+c,2v+c)/4` avoids choosing a real embedding of the integral lattice. -/
noncomputable def integralShadowExponent (B : LinearMap.BilinForm ℤ V) (c v : V) : ℝ :=
  (B ((2 : ℤ) • v + c) ((2 : ℤ) • v + c) : ℝ) / 4

/-- Translating a characteristic vector by twice an integral vector preserves
the characteristic condition. -/
theorem isCharacteristic_two_smul_add (B : LinearMap.BilinForm ℤ V) {c : V}
    (hc : IsCharacteristic B c) (v : V) : IsCharacteristic B ((2 : ℤ) • v + c) := by
  intro x
  obtain ⟨k, hk⟩ := hc x
  refine ⟨B v x + k, ?_⟩
  have hv : (2 : ℤ) • v = v + v := by
    rw [show (2 : ℤ) = 1 + 1 by rfl, add_zsmul, one_zsmul]
  rw [hv]
  simp only [map_add, LinearMap.add_apply]
  linear_combination hk

/-- The characteristic-vector lower bound is precisely the shadow-exponent
lower bound needed at the nontrivial cusp. -/
theorem rank_div_four_le_integralShadowExponent (B : LinearMap.BilinForm ℤ V)
    (hbound : CharacteristicBound B) {c : V} (hc : IsCharacteristic B c) (v : V) :
    (Module.finrank ℤ V : ℝ) / 4 ≤ integralShadowExponent B c v := by
  unfold integralShadowExponent
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast hbound _ (isCharacteristic_two_smul_add B hc v)

/-- The actual shadow exponential series in integral coordinates. -/
noncomputable def integralShadowTheta (B : LinearMap.BilinForm ℤ V) (c : V) (τ : ℂ) : ℂ :=
  gaussianTheta (integralShadowExponent B c) τ

/-- The uniform shadow-quotient bound specialized to an actual integral form.
General-lattice Gaussian convergence remains visible in `hs`. -/
theorem norm_integralShadowTheta_div_halfShiftedTheta_pow_le
    (B : LinearMap.BilinForm ℤ V) (hbound : CharacteristicBound B)
    {c : V} (hc : IsCharacteristic B c) {y₀ : ℝ}
    (hs : Summable (fun v => Real.exp (-Real.pi * integralShadowExponent B c v * y₀)))
    {τ : ℂ} (hy : y₀ ≤ τ.im) (hstrip : 1 / 2 ≤ τ.im) :
    ‖integralShadowTheta B c τ / halfShiftedTheta τ ^ Module.finrank ℤ V‖ ≤
      Real.exp (Real.pi * ((Module.finrank ℤ V : ℝ) / 4) * y₀) *
        ∑' v, Real.exp (-Real.pi * integralShadowExponent B c v * y₀) :=
  norm_gaussianTheta_div_halfShiftedTheta_pow_le (Module.finrank ℤ V)
    (rank_div_four_le_integralShadowExponent B hbound hc) hs hy hstrip

end IntegralShadow

end IndexTheory.Donaldson
