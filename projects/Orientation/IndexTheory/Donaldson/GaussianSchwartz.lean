import IndexTheory.Donaldson.GaussianFourierAdapter
import IndexTheory.Donaldson.External.SpherePacking.ForMathlib.RadialSchwartz.OneSided
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The complex Gaussian as an actual Schwartz function

A smooth exponential profile decays with all derivatives on the nonnegative
half-line. The checked radial-cutoff construction packages its composition
with the squared norm as a Schwartz function, in every dimension.
-/

namespace IndexTheory.Donaldson
open Complex
open scoped UpperHalfPlane

/-- Iterated real derivatives of a complex exponential profile. -/
theorem iteratedDeriv_cexp_mul_real (c : ℂ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun r : ℝ => Complex.exp (c * (r : ℂ))) x =
      c ^ n * Complex.exp (c * (x : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : deriv (fun r : ℝ => Complex.exp (c * (r : ℂ))) =
        fun r : ℝ => c * Complex.exp (c * (r : ℂ)) := by
      funext r
      have h := ((hasDerivAt_const_mul c (x := (r : ℂ))).cexp).comp_ofReal
      simpa [mul_comm] using h.deriv
    rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field, ih]
    ring_nf

/-- An explicit polynomial-times-exponential bound on the nonnegative axis. -/
theorem pow_mul_exp_neg_le {a : ℝ} (ha : 0 < a) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ k * Real.exp (-a * x) ≤ (k.factorial : ℝ) / a ^ k := by
  have he := Real.pow_div_factorial_le_exp (a * x) (mul_nonneg ha.le hx) k
  have hf : (0 : ℝ) < k.factorial := by positivity
  have ha' : 0 < a ^ k := pow_pos ha k
  have hh : a ^ k * x ^ k ≤ Real.exp (a * x) * k.factorial := by
    simpa [mul_pow] using (div_le_iff₀ hf).mp he
  apply (le_div_iff₀ ha').mpr
  calc
    x ^ k * Real.exp (-a * x) * a ^ k =
        (a ^ k * x ^ k) * Real.exp (-(a * x)) := by ring_nf
    _ ≤ (Real.exp (a * x) * k.factorial) * Real.exp (-(a * x)) :=
      mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
    _ = k.factorial := by rw [Real.exp_neg]; field_simp

/-- All derivatives of a complex exponential with negative real coefficient
have polynomially weighted bounds on the nonnegative half-line. -/
theorem cexp_mul_real_decay {c : ℂ} (hc : c.re < 0) (k n : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x →
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun r : ℝ => Complex.exp (c * (r : ℂ))) x‖ ≤ C := by
  refine ⟨‖c‖ ^ n * ((k.factorial : ℝ) / (-c.re) ^ k), ?_⟩
  intro x hx
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_cexp_mul_real,
    norm_mul, norm_pow, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Real.norm_of_nonneg hx]
  have hh := pow_mul_exp_neg_le (neg_pos.mpr hc) k hx
  have he : -(-c.re) * x = c.re * x := by ring_nf
  rw [he] at hh
  nlinarith [mul_le_mul_of_nonneg_left hh (pow_nonneg (norm_nonneg c) n)]

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The genuine Gaussian Schwartz function; no analytic obligations are fields
supplied by a caller. -/
noncomputable def gaussianSchwartz (τ : ℍ) : SchwartzMap V ℂ :=
  RadialSchwartz.Bridge.schwartzMap_norm_sq_of_contDiff_decay_nonneg
    (fun r : ℝ => Complex.exp ((Real.pi * Complex.I * (τ : ℂ)) * (r : ℂ)))
    (by exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp)
    (cexp_mul_real_decay (by
      simpa [Complex.mul_re, Complex.mul_im] using
        neg_neg_of_pos (mul_pos Real.pi_pos τ.im_pos)))

@[simp]
theorem gaussianSchwartz_apply (τ : ℍ) (v : V) :
    gaussianSchwartz V τ v = euclideanGaussian τ v := by
  change RadialSchwartz.Bridge.schwartzMap_norm_sq_of_contDiff_decay_nonneg _ _ _ v = _
  calc
    _ = Complex.exp ((Real.pi * Complex.I * (τ : ℂ)) * ((‖v‖ ^ 2 : ℝ) : ℂ)) := by
      exact RadialSchwartz.Bridge.schwartzMap_norm_sq_of_contDiff_decay_nonneg_apply _ _ _ v
    _ = euclideanGaussian τ v := by
      simp only [euclideanGaussian, Complex.ofReal_pow]
      congr 1
      ring_nf

end IndexTheory.Donaldson
