/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Algebra.QuadraticDiscriminant
import RicciFlow.Geometry.Flow.RicciFlow.NativeLogarithmicMean

/-! # Comparison with a moving positive mixed test -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The potential ℓ includes the positive coefficient of the logarithm.
The three densities are the diagonal and mixed differential energies
of W and ℓ against the same positive closed test, relative to σ. -/
def nativeMixedStokes {X : Type*} [MeasurableSpace X] (σ μ : Measure X)
    (W : X → ℝ) (A B : ℝ) : Prop :=
  ∃ ℓ p u q : X → ℝ, Integrable ℓ σ ∧ Integrable ℓ μ ∧ (∀ z, |ℓ z| ≤ B) ∧
    Integrable p σ ∧ Integrable u σ ∧ Integrable q σ ∧
    (∀ᵐ z ∂σ, 0 ≤ p z ∧ 0 ≤ q z ∧
      ∀ t : ℝ, 0 ≤ p z * (t * t) + 2 * u z * t + q z) ∧
    (∫ z, p z ∂σ) ≤ A ∧
    (∫ z, q z ∂σ) = (∫ z, ℓ z ∂σ) - ∫ z, ℓ z ∂μ ∧
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
      (∫ z, ψ (W z) ∂μ) = (∫ z, ψ (W z) ∂σ) - ∫ z, deriv ψ (W z) * u z ∂σ

/-- Exact mass and a distribution estimate with no pointwise bound
on the moving measure density or on derivatives of ℓ. -/
def nativeMixedLawContract : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] (σ μ : Measure X) [IsFiniteMeasure σ]
    [IsFiniteMeasure μ] (W : X → ℝ) (A B : ℝ), Measurable W → 0 ≤ A → 0 ≤ B →
    nativeMixedStokes σ μ W A B →
    μ.real univ = σ.real univ ∧
    ∀ (ψ : ℝ → ℝ) (D : ℝ), ContDiff ℝ ∞ ψ → 0 ≤ D → (∀ t, |deriv ψ t| ≤ D) →
      |(∫ z, ψ (W z) ∂μ) - ∫ z, ψ (W z) ∂σ| ≤
        D * Real.sqrt (2 * A * B * σ.real univ)

private theorem integrated_cross {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {p u q g : X → ℝ} {D : ℝ}
    (hp : Integrable p σ) (hu : Integrable u σ) (hq : Integrable q σ)
    (hpos : ∀ᵐ z ∂σ, 0 ≤ p z ∧ 0 ≤ q z ∧
      ∀ t : ℝ, 0 ≤ p z * (t * t) + 2 * u z * t + q z)
    (hg : Measurable g) (hb : ∀ z, |g z| ≤ D) :
    (∫ z, g z * u z ∂σ) ^ 2 ≤ D ^ 2 * (∫ z, p z ∂σ) * ∫ z, q z ∂σ := by
  have hgu : Integrable (fun z => g z * u z) σ :=
    hu.bdd_mul hg.aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa using hb z)
  have h (x : ℝ) : 0 ≤ D ^ 2 * (∫ z, p z ∂σ) * (x * x) +
      2 * (∫ z, g z * u z ∂σ) * x + ∫ z, q z ∂σ := by
    have hi := (hp.const_mul (D ^ 2)).mul_const (x * x)
    have hj := (hgu.const_mul 2).mul_const x
    have hij : Integrable (fun z => D ^ 2 * p z * (x * x) + 2 * (g z * u z) * x) σ :=
      hi.add hj
    rw [← integral_const_mul, ← integral_mul_const, ← integral_const_mul,
      ← integral_mul_const, ← integral_add hi hj, ← integral_add hij hq]
    apply integral_nonneg_of_ae
    filter_upwards [hpos] with z hz
    have hs : g z ^ 2 ≤ D ^ 2 := by
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hb z))).mpr (hb z)
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hz.1) (sq_nonneg x)
    change 0 ≤ D ^ 2 * p z * (x * x) + 2 * (g z * u z) * x + q z
    linarith only [hh, hz.2.2 (g z * x)]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

/-- Evaluate the Stokes identity on the constant one before estimating
the logarithmic energy. Integrate the full positive quadratic so that
the zero-energy cases require no divisions. -/
theorem native_mixed_law : nativeMixedLawContract := by
  intro X _ σ μ _ _ W A B hW hA hB hs
  obtain ⟨ℓ, p, u, q, _, _, hb, hp, hu, hq, hpos, he, hl, htest⟩ := hs
  have hm : μ.real univ = σ.real univ := by
    simpa using htest (fun _ => 1) contDiff_const
  refine ⟨hm, ?_⟩
  intro ψ D hψ hD hd
  have hle (ν : Measure X) [IsFiniteMeasure ν] : |∫ z, ℓ z ∂ν| ≤ B * ν.real univ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => by simpa using hb z)
  have hq' : (∫ z, q z ∂σ) ≤ 2 * B * σ.real univ := by
    have hh := hle μ
    rw [hm] at hh
    linarith only [hl, (abs_le.mp hh).1, (abs_le.mp (hle σ)).2]
  have hg := (hψ.continuous_deriv (by simp)).measurable.comp hW
  have hc := integrated_cross hp hu hq hpos hg (D := D) (fun z => hd (W z))
  have hq0 : 0 ≤ ∫ z, q z ∂σ := integral_nonneg_of_ae (hpos.mono fun _ hz => hz.2.1)
  rw [htest ψ hψ, sub_right_comm, sub_self, zero_sub, abs_neg]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  exact hc.trans ((mul_le_mul (mul_le_mul_of_nonneg_left he (sq_nonneg D)) hq'
    hq0 (by positivity)).trans_eq (by ring))

end DifferentialGeometry.PDE.RicciFlow
end
