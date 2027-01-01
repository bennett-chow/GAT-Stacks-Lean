/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.LeviTests
import RicciFlow.Analysis.Distribution.PositiveStrip
import RicciFlow.Analysis.Distribution.TentMoment
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Testing a positive joint current on a product chart

All derivatives act on smooth test functions. A smooth probability density
in the imaginary parameter eliminates the derivatives in that coordinate.
-/

open Set Function MeasureTheory
open scoped ContDiff

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The signed spatial weight is continuous and supported inside the test support. -/
theorem spatialWeight_regular (J : E → E) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : E) :
    Continuous (spatialWeight J φ v) ∧ tsupport (spatialWeight J φ v) ⊆ tsupport φ := by
  have h (w : E) : ContDiff ℝ ∞ (fun y => fderiv ℝ φ y w) :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have reg (w : E) : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ φ y w) x w) :=
    ((h w).continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨((reg v).add (reg (J v))).div_const _, closure_minimal ?_ (isClosed_tsupport _)⟩
  intro x hx
  by_contra hmem
  have van (w : E) : fderiv ℝ (fun y => fderiv ℝ φ y w) x w = 0 := by
    by_contra hn
    exact hmem (tsupport_fderiv_apply_subset ℝ w (tsupport_fderiv_apply_subset ℝ w
      (subset_tsupport (fun a => fderiv ℝ (fun y => fderiv ℝ φ y w) a w) hn)))
  exact hx (by simp [spatialWeight, van])

private theorem zero_derivative {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) : (∫ q, deriv χ q) = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => (hχ.differentiable (by simp) x).hasDerivAt)
    ((hχ.deriv' (n := ∞)).continuous.integrable_of_hasCompactSupport hc.deriv)
    (hχ.continuous.integrable_of_hasCompactSupport hc)

/-- Integrate out the imaginary parameter. The background and the potential
are independent of it. The auxiliary density need not be even. -/
theorem integral_leviTest_product (J : E → E) {φ : E → ℝ} {ψ χ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hi : (∫ q, χ q) = 1) (v : E) (s : ℝ)
    (x : E) (r b u : ℝ) :
    (∫ q, φ x * ψ r * χ q * b / 2 +
      u * leviTest J (fun p => φ p.1 * ψ p.2.1 * χ p.2.2) v (-2 * s) 0 x r q) =
      ψ r / 2 * (φ x * b + spatialWeight J φ v x * u) -
        s * deriv ψ r * (fderiv ℝ φ x v * u) +
        s ^ 2 * deriv (deriv ψ) r * (φ x * u) := by
  let a := ψ r / 2 * (φ x * b + spatialWeight J φ v x * u) -
    s * deriv ψ r * (fderiv ℝ φ x v * u) + s ^ 2 * deriv (deriv ψ) r * (φ x * u)
  let m := s * fderiv ℝ φ x (J v) * ψ r * u
  let n := s ^ 2 * φ x * ψ r * u
  have h₁ : ContDiff ℝ ∞ (deriv χ) := hχ.deriv'
  have h₂ : ContDiff ℝ ∞ (deriv (deriv χ)) := h₁.deriv'
  have ia := (hχ.continuous.integrable_of_hasCompactSupport hc (μ := volume)).const_mul a
  have im := (h₁.continuous.integrable_of_hasCompactSupport hc.deriv (μ := volume)).const_mul m
  have it : Integrable (fun q => a * χ q - m * deriv χ q) := ia.sub im
  have in' := (h₂.continuous.integrable_of_hasCompactSupport hc.deriv.deriv
    (μ := volume)).const_mul n
  calc
    _ = ∫ q, a * χ q - m * deriv χ q + n * deriv (deriv χ) q := by
      apply integral_congr_ae
      filter_upwards with q
      rw [leviTest_product J hφ hψ hχ]
      unfold a m n
      ring
    _ = a := by
      rw [integral_add it in', integral_sub ia im, integral_const_mul, integral_const_mul,
        integral_const_mul, hi, zero_derivative hχ hc, zero_derivative h₁ hc.deriv]
      ring

end Real

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Positivity of the joint complex Hessian plus the spatial background
in distributional coordinates. The potential is independent of the imaginary
parameter. Test all constant complex directions and all nonnegative smooth
compact densities on the product, not just products of densities. -/
def HasPositiveJointCurrent (μ : Measure E) (U : Set E) (R : ℝ) (J : E → E)
    (b : E → E → ℝ) (u : E → ℝ → ℝ) : Prop :=
  Continuous (uncurry u) ∧ (∀ v, Continuous (fun x => b x v)) ∧
  ∀ Φ : E × ℝ × ℝ → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
    tsupport Φ ⊆ U ×ˢ (Ioo (-R) R ×ˢ univ) → (∀ p, 0 ≤ Φ p) →
    ∀ (v : E) (a c : ℝ),
      0 ≤ ∫ r, ∫ x, (∫ q, Φ (x, r, q) * b x v / 2 +
        u x r * Real.leviTest J Φ v a c x r q) ∂μ

variable {μ : Measure E} {U : Set E} {R : ℝ} {J : E → E} {b : E → E → ℝ}
    {u : E → ℝ → ℝ} {φ : E → ℝ}

omit [NormedSpace ℝ E] [MeasurableSpace E] in
private theorem support_product (φ : E → ℝ) (ψ χ : ℝ → ℝ) :
    tsupport (fun p : E × ℝ × ℝ => φ p.1 * ψ p.2.1 * χ p.2.2) ⊆
      tsupport φ ×ˢ (tsupport ψ ×ˢ tsupport χ) := by
  refine closure_minimal ?_ ((isClosed_tsupport _).prod
    ((isClosed_tsupport _).prod (isClosed_tsupport _)))
  intro p hp
  change φ p.1 * ψ p.2.1 * χ p.2.2 ≠ 0 at hp
  exact ⟨subset_tsupport φ (left_ne_zero_of_mul (left_ne_zero_of_mul hp)),
    subset_tsupport ψ (right_ne_zero_of_mul (left_ne_zero_of_mul hp)),
    subset_tsupport χ (right_ne_zero_of_mul hp)⟩

private theorem integral_three {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f g h : X → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) (hh : Integrable h ν)
    (a b c : ℝ) :
    (∫ x, a * f x - b * g x + c * h x ∂ν) =
      a * (∫ x, f x ∂ν) - b * (∫ x, g x ∂ν) + c * ∫ x, h x ∂ν := by
  have e : Integrable (fun x => a * f x - b * g x) ν :=
    (hf.const_mul _).sub (hg.const_mul _)
  rw [integral_add e (hh.const_mul c), integral_sub (hf.const_mul a) (hg.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul]

variable [BorelSpace E] [IsLocallyFiniteMeasure μ]

/-- The three continuous coefficient functions satisfy the scalar strip
inequality. In particular the sign in front of the first test derivative
is negative. No derivatives of the potential are assumed. -/
theorem HasPositiveJointCurrent.strip (h : HasPositiveJointCurrent μ U R J b u)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U)
    (hp : ∀ x, 0 ≤ φ x) (v : E) (s : ℝ) :
    Real.PositiveStrip R s
      (fun r => ((∫ x, φ x * b x v ∂μ) + ∫ x, Real.spatialWeight J φ v x * u x r ∂μ) / 2)
      (fun r => ∫ x, fderiv ℝ φ x v * u x r ∂μ) (fun r => ∫ x, φ x * u x r ∂μ) := by
  obtain ⟨hu, hb, pos⟩ := h
  intro ψ hψ ck sk pk
  let k : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let χ := k.normed (volume : Measure ℝ)
  have hχ : ContDiff ℝ ∞ χ := k.contDiff_normed
  have cχ : HasCompactSupport χ := k.hasCompactSupport_normed
  let Φ := fun p : E × ℝ × ℝ => φ p.1 * ψ p.2.1 * χ p.2.2
  have sup := support_product φ ψ χ
  have test := pos Φ (by unfold Φ; fun_prop)
    ((hc.prod (ck.prod cχ)).of_isClosed_subset (isClosed_tsupport _) sup)
    (fun _ e => ⟨hs (sup e).1, sk (sup e).2.1, trivial⟩)
    (fun p => mul_nonneg (mul_nonneg (hp _) (pk _)) (k.nonneg_normed _)) v (-2 * s) 0
  let ρ := Real.spatialWeight J φ v
  let D := fun x => fderiv ℝ φ x v
  let B := ∫ x, φ x * b x v ∂μ
  let A := fun r => (B + ∫ x, ρ x * u x r ∂μ) / 2
  let M := fun r => ∫ x, D x * u x r ∂μ
  let H := fun r => ∫ x, φ x * u x r ∂μ
  obtain ⟨hr, sr⟩ := Real.spatialWeight_regular J hφ v
  have cr : HasCompactSupport ρ := hc.of_isClosed_subset (isClosed_tsupport _) sr
  have hD : Continuous D := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have cD : HasCompactSupport D := hc.fderiv_apply ℝ v
  have reduce (r : ℝ) :
      (∫ x, (∫ q, Φ (x, r, q) * b x v / 2 +
        u x r * Real.leviTest J Φ v (-2 * s) 0 x r q) ∂μ) =
      1 * (ψ r * A r) - s * (deriv ψ r * M r) + s ^ 2 * (deriv (deriv ψ) r * H r) := by
    have ur : Continuous (fun x => u x r) := hu.comp (continuous_id.prodMk continuous_const)
    have ib : Integrable (fun x => φ x * b x v) μ :=
      (hφ.continuous.mul (hb v)).integrable_of_hasCompactSupport hc.mul_right
    have ir : Integrable (fun x => ρ x * u x r) μ :=
      (hr.mul ur).integrable_of_hasCompactSupport cr.mul_right (μ := μ)
    have isum : Integrable (fun x => φ x * b x v + ρ x * u x r) μ := ib.add ir
    have im : Integrable (fun x => D x * u x r) μ :=
      (hD.mul ur).integrable_of_hasCompactSupport cD.mul_right
    have ih : Integrable (fun x => φ x * u x r) μ :=
      (hφ.continuous.mul ur).integrable_of_hasCompactSupport hc.mul_right
    unfold Φ
    simp_rw [Real.integral_leviTest_product J hφ hψ hχ cχ k.integral_normed]
    rw [integral_three isum im ih, integral_add ib ir]
    unfold A M H B ρ D
    ring
  have ha : Continuous A :=
    (continuous_const.add (continuous_spatial_pairing hr cr hu)).div_const _
  have hm : Continuous M := continuous_spatial_pairing hD cD hu
  have hh : Continuous H := continuous_spatial_pairing hφ.continuous hc hu
  have first : ContDiff ℝ ∞ (deriv ψ) := hψ.deriv'
  have second : ContDiff ℝ ∞ (deriv (deriv ψ)) := first.deriv'
  have iA : Integrable (fun r => ψ r * A r) :=
    (hψ.continuous.mul ha).integrable_of_hasCompactSupport ck.mul_right
  have iM : Integrable (fun r => deriv ψ r * M r) :=
    (first.continuous.mul hm).integrable_of_hasCompactSupport ck.deriv.mul_right
  have iH : Integrable (fun r => deriv (deriv ψ) r * H r) :=
    (second.continuous.mul hh).integrable_of_hasCompactSupport ck.deriv.deriv.mul_right
  simp_rw [reduce] at test
  rw [integral_three iA iM iH, one_mul] at test
  exact test

end MeasureTheory
