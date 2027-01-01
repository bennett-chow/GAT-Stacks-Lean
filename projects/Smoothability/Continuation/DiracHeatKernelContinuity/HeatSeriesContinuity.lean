import Continuation.DiracHeatKernel.HeatSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Uniform convergence and continuity of polynomial heat series -/

noncomputable section

open Filter
open scoped Topology

namespace IndexTheory.SpinCIndex

variable {ι X F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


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
