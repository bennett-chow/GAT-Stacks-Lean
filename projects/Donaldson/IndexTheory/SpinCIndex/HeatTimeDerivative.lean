import IndexTheory.SpinCIndex.HeatSeries
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Positive-time derivatives of the original heat series

Polynomial coefficient bounds and heat summability at an earlier positive
time justify differentiation in the original Banach space. The derivative is
the convergent series with the original rates, not an assumed heat equation.
Geometric identification of those rates with the original differential
operator remains a separate comparison.
-/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace Real

/-- Summability of nonnegative spectral heat weights persists at later times. -/
theorem summable_exp_neg_mul_of_le_time {ι : Type*}
    (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i) {δ t : ℝ} (hδt : δ ≤ t)
    (hs : Summable (fun i => Real.exp (-δ * rate i))) :
    Summable (fun i => Real.exp (-t * rate i)) :=
  Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (fun i => exp_neg_mul_le_of_le_time (hrate i) hδt) hs

end Real

namespace IndexTheory.SpinCIndex

variable {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Multiplication by one original spectral rate raises the polynomial degree
by one. This includes zero modes without any division by their rates. -/
theorem norm_rate_smul_le_polynomial (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i)
    (v : ι → F) (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hv : ∀ i, ‖v i‖ ≤ C * (rate i + 1) ^ m) (i : ι) :
    ‖(-rate i) • v i‖ ≤ C * (rate i + 1) ^ (m + 1) := by
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (hrate i)]
  calc
    _ ≤ rate i * (C * (rate i + 1) ^ m) :=
      mul_le_mul_of_nonneg_left (hv i) (hrate i)
    _ ≤ (rate i + 1) * (C * (rate i + 1) ^ m) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (mul_nonneg hC (pow_nonneg (by linarith [hrate i]) _))
    _ = _ := by rw [pow_succ]; ring

/-- The positive-time Banach derivative is the sum of the actual differentiated
heat coefficients. The quarter-time hypothesis supplies a neighborhood-wide
summable derivative bound and also convergence of the original series. -/
theorem hasDerivAt_heatSeries (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i)
    (v : ι → F) (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hv : ∀ i, ‖v i‖ ≤ C * (rate i + 1) ^ m)
    {t : ℝ} (ht : 0 < t)
    (hs : Summable (fun i => Real.exp (-(t / 4) * rate i))) :
    HasDerivAt (fun s : ℝ => ∑' i, Real.exp (-s * rate i) • v i)
      (∑' i, Real.exp (-t * rate i) • ((-rate i) • v i)) t := by
  have hhalf : 0 < t / 2 := by positivity
  have hsumhalf : Summable (fun i => Real.exp (-((t / 2) / 2) * rate i)) := by
    simpa only [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hs
  have hmajor := (Real.summable_one_add_pow_heat_of_halfTime rate hrate
    hhalf hsumhalf (m + 1)).mul_left C
  have hderiv (i : ι) (s : ℝ) :
      HasDerivAt (fun r : ℝ => Real.exp (-r * rate i) • v i)
        (Real.exp (-s * rate i) • ((-rate i) • v i)) s := by
    simpa only [Pi.neg_apply, id_eq, neg_one_mul, smul_smul] using
      (((hasDerivAt_id s).neg.mul_const (rate i)).exp.smul_const (v i))
  have hbound (i : ι) (s : ℝ) (hs' : s ∈ Set.Ioi (t / 2)) :
      ‖Real.exp (-s * rate i) • ((-rate i) • v i)‖ ≤
        C * ((rate i + 1) ^ (m + 1) * Real.exp (-(t / 2) * rate i)) := by
    exact heat_smul_norm_le_majorant rate hrate
      (fun j (_ : ℝ) => (-rate j) • v j) id (Set.Ioi (t / 2)) C hC (m + 1)
      (fun j _ _ => norm_rate_smul_le_polynomial rate hrate v C hC m hv j)
      (fun _ h => h.le) i s hs'
  have hbase := summable_norm_heat_smul_of_polynomial_bound rate hrate v C m hv ht
    (Real.summable_exp_neg_mul_of_le_time rate hrate (by linarith : t / 4 ≤ t / 2) hs)
  exact hasDerivAt_tsum_of_isPreconnected hmajor isOpen_Ioi (convex_Ioi (t / 2)).isPreconnected
    (fun i s _ => hderiv i s) hbound (by exact show t / 2 < t by linarith)
    hbase.of_norm (by exact show t / 2 < t by linarith)

omit [CompleteSpace F] in
/-- Every polynomial spectral power has a polynomial coefficient bound. -/
theorem norm_rate_pow_smul_le_polynomial (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i)
    (v : ι → F) (C : ℝ) (m n : ℕ)
    (hv : ∀ i, ‖v i‖ ≤ C * (rate i + 1) ^ m) (i : ι) :
    ‖(-rate i) ^ n • v i‖ ≤ C * (rate i + 1) ^ (m + n) := by
  rw [norm_smul, norm_pow, norm_neg, Real.norm_of_nonneg (hrate i)]
  calc
    _ ≤ (rate i + 1) ^ n * (C * (rate i + 1) ^ m) :=
      mul_le_mul (pow_le_pow_left₀ (hrate i) (by linarith) n) (hv i)
        (norm_nonneg _) (pow_nonneg (by linarith [hrate i]) n)
    _ = _ := by rw [pow_add]; ring

/-- The nth candidate time derivative in the original Banach carrier. Its
convergence and derivative recursion are proved below at positive times. -/
def heatSeriesJet (rate : ι → ℝ) (v : ι → F) (n : ℕ) (t : ℝ) : F :=
  ∑' i, Real.exp (-t * rate i) • ((-rate i) ^ n • v i)

omit [CompleteSpace F] in
/-- The zeroth jet is exactly the original heat series. -/
theorem heatSeriesJet_zero (rate : ι → ℝ) (v : ι → F) (t : ℝ) :
    heatSeriesJet rate v 0 t = ∑' i, Real.exp (-t * rate i) • v i := by
  simp only [heatSeriesJet, pow_zero, one_smul]

omit [CompleteSpace F] in
/-- All finite time-derivative series converge absolutely under the same
positive-time summability and polynomial coefficient hypotheses. -/
theorem summable_norm_heatSeriesJet (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i)
    (v : ι → F) (C : ℝ) (m n : ℕ)
    (hv : ∀ i, ‖v i‖ ≤ C * (rate i + 1) ^ m)
    {t : ℝ} (ht : 0 < t)
    (hs : Summable (fun i => Real.exp (-(t / 2) * rate i))) :
    Summable (fun i => ‖Real.exp (-t * rate i) • ((-rate i) ^ n • v i)‖) :=
  summable_norm_heat_smul_of_polynomial_bound rate hrate
    (fun i => (-rate i) ^ n • v i) C (m + n)
    (norm_rate_pow_smul_le_polynomial rate hrate v C m n hv) ht hs

/-- The jets are actual successive derivatives, with the original negative
rates and including zero modes. No formal differentiation of a divergent sum. -/
theorem hasDerivAt_heatSeriesJet (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i)
    (v : ι → F) (C : ℝ) (hC : 0 ≤ C) (m n : ℕ)
    (hv : ∀ i, ‖v i‖ ≤ C * (rate i + 1) ^ m)
    {t : ℝ} (ht : 0 < t)
    (hs : Summable (fun i => Real.exp (-(t / 4) * rate i))) :
    HasDerivAt (heatSeriesJet rate v n) (heatSeriesJet rate v (n + 1) t) t := by
  have hd := hasDerivAt_heatSeries rate hrate (fun i => (-rate i) ^ n • v i)
    C hC (m + n) (norm_rate_pow_smul_le_polynomial rate hrate v C m n hv) ht hs
  change HasDerivAt (fun s : ℝ => ∑' i, Real.exp (-s * rate i) •
    ((-rate i) ^ n • v i)) (heatSeriesJet rate v (n + 1) t) t
  simpa only [heatSeriesJet, pow_succ', mul_smul] using hd

/-- Every jet is continuous on positive times when all earlier positive-time
heat weights are summable. -/
theorem continuousOn_heatSeriesJet (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i)
    (v : ι → F) (C : ℝ) (hC : 0 ≤ C) (m n : ℕ)
    (hv : ∀ i, ‖v i‖ ≤ C * (rate i + 1) ^ m)
    (hs : ∀ t : ℝ, 0 < t → Summable (fun i => Real.exp (-t * rate i))) :
    ContinuousOn (heatSeriesJet rate v n) (Set.Ioi 0) := by
  intro t ht
  exact (hasDerivAt_heatSeriesJet rate hrate v C hC m n hv ht
    (hs (t / 4) (div_pos ht (by norm_num)))).continuousAt.continuousWithinAt

/-- The explicit series jets equal Mathlib's actual iterated derivatives on
positive times. Earlier-time summability is supplied uniformly as a theorem. -/
theorem iteratedDeriv_heatSeries (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i)
    (v : ι → F) (C : ℝ) (hC : 0 ≤ C) (m n : ℕ)
    (hv : ∀ i, ‖v i‖ ≤ C * (rate i + 1) ^ m)
    (hs : ∀ t : ℝ, 0 < t → Summable (fun i => Real.exp (-t * rate i)))
    {t : ℝ} (ht : 0 < t) :
    iteratedDeriv n (heatSeriesJet rate v 0) t = heatSeriesJet rate v n t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv n (heatSeriesJet rate v 0) =ᶠ[𝓝 t]
        heatSeriesJet rate v n := by
      filter_upwards [Ioi_mem_nhds ht] with s hs'
      exact ih hs'
    rw [he.deriv_eq]
    exact (hasDerivAt_heatSeriesJet rate hrate v C hC m n hv ht
      (hs (t / 4) (div_pos ht (by norm_num)))).deriv

/-- The original polynomially bounded heat series is smooth at all positive
times, with each finite derivative represented by its proved convergent jet. -/
theorem contDiffOn_heatSeries (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i)
    (v : ι → F) (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hv : ∀ i, ‖v i‖ ≤ C * (rate i + 1) ^ m)
    (hs : ∀ t : ℝ, 0 < t → Summable (fun i => Real.exp (-t * rate i))) :
    ContDiffOn ℝ ∞ (heatSeriesJet rate v 0) (Set.Ioi 0) := by
  have he (n : ℕ) : Set.EqOn
      (iteratedDerivWithin n (heatSeriesJet rate v 0) (Set.Ioi 0))
      (heatSeriesJet rate v n) (Set.Ioi 0) := by
    intro t ht
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioi ht]
    exact iteratedDeriv_heatSeries rate hrate v C hC m n hv hs ht
  apply (contDiffOn_iff_continuousOn_differentiableOn_deriv isOpen_Ioi.uniqueDiffOn).mpr
  constructor
  · intro n _
    exact (continuousOn_heatSeriesJet rate hrate v C hC m n hv hs).congr (he n)
  · intro n _
    have hd : DifferentiableOn ℝ (heatSeriesJet rate v n) (Set.Ioi 0) := by
      intro t ht
      exact (hasDerivAt_heatSeriesJet rate hrate v C hC m n hv ht
        (hs (t / 4) (div_pos ht (by norm_num)))).differentiableAt.differentiableWithinAt
    exact hd.congr (he n)

end IndexTheory.SpinCIndex
