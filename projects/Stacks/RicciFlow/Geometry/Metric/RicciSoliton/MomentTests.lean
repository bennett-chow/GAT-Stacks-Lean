/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Metric.RicciSoliton.QuadraticDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Ordered

/-! # From moments to continuous tests

Let `ν_T` be finite measures on `ℝ`. Suppose that for every `n` the moment
`∫_{[0,1]} xⁿ dν_T` tends to `L/(n+1)`, which is the `n`th moment of `L dx` on `[0,1]`. Then
`∫_{[0,1]} φ dν_T → L ∫₀¹ φ dx` for every continuous `φ : ℝ → ℝ`.

The proof views integration over `[0,1]` as a continuous linear functional on
`C([0,1], ℝ)`. Its norm is at most the mass `ν_T([0,1])`. That mass is the moment with
`n = 0`, so it tends to `L` and is eventually at most `L + 1`. No separate mass bound is
needed. Polynomials are dense by Weierstrass, which is the content of `continuous_tests`.

In the volume dichotomy, `ν_T` is the pushforward of `T⁻¹ H dμ` by `x = e^{-f/T}`, and the
moments are the rescaled Gaussian integrals of `gaussian_moment`.
The conclusion is exactly the hypothesis `hν` of `sublevel_ramps`.
-/

namespace RicciFlow.Geometry.QuadraticDensity

open MeasureTheory Filter Set Polynomial
open scoped Topology

/-- A continuous function on `[0,1]`, extended to `ℝ` by constants, is bounded by its sup
norm. -/
private lemma norm_iccExtend_le (f : C(Icc (0 : ℝ) 1, ℝ)) (x : ℝ) :
    ‖IccExtend zero_le_one f x‖ ≤ ‖f‖ := by
  rw [IccExtend_apply]
  exact f.norm_coe_le_norm _

private lemma integrable_iccExtend (m : Measure ℝ) [IsFiniteMeasure m]
    (f : C(Icc (0 : ℝ) 1, ℝ)) : Integrable (IccExtend zero_le_one f) m :=
  Integrable.of_bound (ContinuousMap.IccExtend zero_le_one f).continuous.aestronglyMeasurable
    ‖f‖ (Eventually.of_forall (norm_iccExtend_le f))

/-- Integration against a finite measure, as a continuous linear functional on
`C([0,1], ℝ)`. A function on `[0,1]` is extended to `ℝ` by constants. -/
private noncomputable def iccIntegral (m : Measure ℝ) [IsFiniteMeasure m] :
    C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, IccExtend zero_le_one f x ∂m
      map_add' := fun f g => by
        rw [← integral_add (integrable_iccExtend m f) (integrable_iccExtend m g)]
        rfl
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        rfl }
    (m.real univ) (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖∫ x, IccExtend zero_le_one f x ∂m‖ ≤ ‖f‖ * m.real univ :=
            norm_integral_le_of_norm_le_const (Eventually.of_forall (norm_iccExtend_le f))
        _ = m.real univ * ‖f‖ := mul_comm _ _)

private lemma iccIntegral_apply (m : Measure ℝ) [IsFiniteMeasure m] (f : C(Icc (0 : ℝ) 1, ℝ)) :
    iccIntegral m f = ∫ x, IccExtend zero_le_one f x ∂m := rfl

private lemma norm_iccIntegral_le (m : Measure ℝ) [IsFiniteMeasure m] :
    ‖iccIntegral m‖ ≤ m.real univ :=
  LinearMap.mkContinuous_norm_le _ measureReal_nonneg _

/-- Over `[0,1]`, the constant extension of the restriction of `φ` integrates like `φ`. -/
private lemma setIntegral_iccExtend (m : Measure ℝ) (φ : ℝ → ℝ) (f : C(Icc (0 : ℝ) 1, ℝ))
    (hf : ∀ x : Icc (0 : ℝ) 1, f x = φ x) :
    ∫ x in Icc (0 : ℝ) 1, IccExtend zero_le_one f x ∂m = ∫ x in Icc (0 : ℝ) 1, φ x ∂m :=
  setIntegral_congr_fun measurableSet_Icc fun x hx => by
    rw [IccExtend_of_mem _ _ hx, hf]

/-- **Moments give continuous tests.** If the moments on `[0,1]` of the finite measures `ν T`
converge to those of `L dx`, then
`∫_{[0,1]} φ dν_T → L ∫₀¹ φ` for every continuous `φ`. This is the hypothesis `hν` of
`sublevel_ramps`. -/
-- BEGIN READER moment_tests
theorem moment_tests {ν : ℝ → Measure ℝ} [∀ T, IsFiniteMeasure (ν T)] {L : ℝ}
    (hm : ∀ n : ℕ, Tendsto (fun T => ∫ x in Icc (0 : ℝ) 1, x ^ n ∂ν T) atTop
      (𝓝 (L / (n + 1))))
    (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Tendsto (fun T => ∫ x in Icc (0 : ℝ) 1, φ x ∂ν T) atTop
      (𝓝 (L * ∫ x in (0 : ℝ)..1, φ x)) := by
  -- The zeroth moment is the mass of `[0,1]`; it converges, so it is eventually bounded.
  have hb : ∀ᶠ T in atTop, (ν T).real (Icc 0 1) ≤ L + 1 := by
    have h0 := hm 0
    simp only [pow_zero, integral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply MeasurableSet.univ, univ_inter, Nat.cast_zero, zero_add,
      div_one] at h0
    exact h0.eventually (eventually_le_nhds (lt_add_one L))
  -- Lebesgue measure on `[0,1]` is finite.
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply MeasurableSet.univ, Real.volume_Icc]⟩
  let μ : ℝ → C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] ℝ := fun T => iccIntegral ((ν T).restrict (Icc 0 1))
  let lim₀ : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] ℝ := L • iccIntegral (volume.restrict (Icc 0 1))
  -- The interval integral of a function on `[0,1]` is its set integral over `[0,1]`.
  have hvol (g : ℝ → ℝ) : ∫ x in (0 : ℝ)..1, g x = ∫ x in Icc (0 : ℝ) 1, g x := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  have hlim (f : C(Icc (0 : ℝ) 1, ℝ)) (g : ℝ → ℝ) (hf : ∀ x : Icc (0 : ℝ) 1, f x = g x) :
      lim₀ f = L * ∫ x in (0 : ℝ)..1, g x := by
    simp only [lim₀, FunLike.coe_smul, Pi.smul_apply, iccIntegral_apply, smul_eq_mul]
    rw [setIntegral_iccExtend _ g f hf, hvol]
  have happ (T : ℝ) (f : C(Icc (0 : ℝ) 1, ℝ)) (g : ℝ → ℝ) (hf : ∀ x : Icc (0 : ℝ) 1, f x = g x) :
      μ T f = ∫ x in Icc (0 : ℝ) 1, g x ∂ν T := by
    simp only [μ, iccIntegral_apply]
    exact setIntegral_iccExtend _ g f hf
  have hpow (n : ℕ) (x : Icc (0 : ℝ) 1) :
      (X ^ n : ℝ[X]).toContinuousMapOn (Icc 0 1) x = (x : ℝ) ^ n := by simp
  have key := continuous_tests (μ := μ) (ν := lim₀) (B := L + 1)
    (hb.mono fun T hT => (norm_iccIntegral_le _).trans (by
      rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter]; exact hT))
    (fun n => by
      simp only [happ _ _ (fun x : ℝ => x ^ n) (hpow n), hlim _ (fun x : ℝ => x ^ n) (hpow n)]
      convert hm n using 2
      rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero n)]
      ring)
    (ContinuousMap.restrict (Icc 0 1) ⟨φ, hφ⟩)
  rw [hlim _ φ (fun _ => rfl)] at key
  exact key.congr fun T => happ T _ φ (fun _ => rfl)
-- END READER moment_tests

end RicciFlow.Geometry.QuadraticDensity
