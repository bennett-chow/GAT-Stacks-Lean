import IndexTheory.Analysis.HeatWeightMoments
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Polynomially bounded heat series away from time zero

Ayush's polynomial-moment estimate is reused unchanged. These results turn
explicit polynomial bounds on eigenvector values or jets into absolute and
uniform convergence of the corresponding Banach-valued heat series. They do
not produce the geometric bounds themselves.
-/

noncomputable section

open Filter
open scoped Topology

namespace Real

/-- Half-time heat summability absorbs every power of `rate + 1`, including
the zero modes. The original spectral rates are unchanged. -/
theorem summable_one_add_pow_heat_of_halfTime {ι : Type*}
    (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i) {t : ℝ} (ht : 0 < t)
    (hs : Summable (fun i => Real.exp (-(t / 2) * rate i))) (m : ℕ) :
    Summable (fun i => (rate i + 1) ^ m * Real.exp (-t * rate i)) := by
  have hs' : Summable (fun i => Real.exp (-(t / 2) * (rate i + 1))) := by
    simpa only [mul_add, mul_one, Real.exp_add] using hs.mul_right (Real.exp (-(t / 2)))
  have hm := summable_pow_mul_exp_neg_mul_of_halfTime (fun i => rate i + 1)
    (fun i => add_nonneg (hrate i) zero_le_one) ht hs' m
  apply (hm.mul_left (Real.exp t)).congr
  intro i
  calc
    _ = (rate i + 1) ^ m * (Real.exp t * Real.exp (-t * (rate i + 1))) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- Heat decay at a later time is bounded by heat decay at an earlier time. -/
theorem exp_neg_mul_le_of_le_time {r δ t : ℝ} (hr : 0 ≤ r) (ht : δ ≤ t) :
    Real.exp (-t * r) ≤ Real.exp (-δ * r) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg ht) hr

end Real

namespace IndexTheory.SpinCIndex

variable {ι X F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Polynomially bounded vector coefficients have absolutely convergent
heat series at positive time, with an explicit scalar majorant. -/
theorem summable_norm_heat_smul_of_polynomial_bound
    (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i) (v : ι → F)
    (C : ℝ) (m : ℕ) (hv : ∀ i, ‖v i‖ ≤ C * (rate i + 1) ^ m)
    {t : ℝ} (ht : 0 < t) (hs : Summable (fun i => Real.exp (-(t / 2) * rate i))) :
    Summable (fun i => ‖Real.exp (-t * rate i) • v i‖) := by
  have hm := (Real.summable_one_add_pow_heat_of_halfTime rate hrate ht hs m).mul_left C
  apply Summable.of_nonneg_of_le (fun i => norm_nonneg _) _ hm
  intro i
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-t * rate i) * (C * (rate i + 1) ^ m) :=
      mul_le_mul_of_nonneg_left (hv i) (Real.exp_pos _).le
    _ = _ := by ring

/-- A uniform polynomial coefficient bound supplies one summable majorant
throughout any parameter set where time is bounded below by a positive value. -/
theorem heat_smul_norm_le_majorant
    (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i) (v : ι → X → F)
    (time : X → ℝ) (s : Set X) (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hv : ∀ i x, x ∈ s → ‖v i x‖ ≤ C * (rate i + 1) ^ m)
    {δ : ℝ} (htime : ∀ x ∈ s, δ ≤ time x) (i : ι) (x : X) (hx : x ∈ s) :
    ‖Real.exp (-time x * rate i) • v i x‖ ≤
      C * ((rate i + 1) ^ m * Real.exp (-δ * rate i)) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-time x * rate i) * (C * (rate i + 1) ^ m) :=
      mul_le_mul_of_nonneg_left (hv i x hx) (Real.exp_pos _).le
    _ ≤ Real.exp (-δ * rate i) * (C * (rate i + 1) ^ m) :=
      mul_le_mul_of_nonneg_right (Real.exp_neg_mul_le_of_le_time (hrate i) (htime x hx))
        (mul_nonneg hC (pow_nonneg (add_nonneg (hrate i) zero_le_one) m))
    _ = _ := by ring

variable [CompleteSpace F]

/-- Partial heat sums converge uniformly wherever time has a positive lower
bound and the coefficient polynomial bound is uniform. -/
theorem tendstoUniformlyOn_heatSeries
    (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i) (v : ι → X → F)
    (time : X → ℝ) (s : Set X) (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hv : ∀ i x, x ∈ s → ‖v i x‖ ≤ C * (rate i + 1) ^ m)
    {δ : ℝ} (hδ : 0 < δ) (htime : ∀ x ∈ s, δ ≤ time x)
    (hs : Summable (fun i => Real.exp (-(δ / 2) * rate i))) :
    TendstoUniformlyOn
      (fun a : Finset ι => fun x => ∑ i ∈ a, Real.exp (-time x * rate i) • v i x)
      (fun x => ∑' i, Real.exp (-time x * rate i) • v i x) atTop s :=
  tendstoUniformlyOn_tsum
    ((Real.summable_one_add_pow_heat_of_halfTime rate hrate hδ hs m).mul_left C)
    (heat_smul_norm_le_majorant rate hrate v time s C hC m hv htime)

/-- Continuous polynomially bounded coefficient fields give a continuous heat
sum on every such positive-time parameter region. -/
theorem continuousOn_heatSeries [TopologicalSpace X]
    (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i) (v : ι → X → F)
    (time : X → ℝ) (s : Set X) (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hv : ∀ i x, x ∈ s → ‖v i x‖ ≤ C * (rate i + 1) ^ m)
    (hvc : ∀ i, ContinuousOn (v i) s) (htc : ContinuousOn time s)
    {δ : ℝ} (hδ : 0 < δ) (htime : ∀ x ∈ s, δ ≤ time x)
    (hs : Summable (fun i => Real.exp (-(δ / 2) * rate i))) :
    ContinuousOn (fun x => ∑' i, Real.exp (-time x * rate i) • v i x) s := by
  apply continuousOn_tsum _
    ((Real.summable_one_add_pow_heat_of_halfTime rate hrate hδ hs m).mul_left C)
    (heat_smul_norm_le_majorant rate hrate v time s C hC m hv htime)
  intro i
  exact (htc.neg.mul_const (rate i)).rexp.smul (hvc i)

end IndexTheory.SpinCIndex
