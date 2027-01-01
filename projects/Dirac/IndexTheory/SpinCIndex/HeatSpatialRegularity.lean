import IndexTheory.SpinCIndex.HeatSeries
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Spatial derivatives of heat series in a fixed local model

The inputs are actual smooth coefficient functions and quantitative bounds on
their actual iterated Frechet derivatives. In a bundle application they are
local chart expressions after a proved smooth cutoff/extension. This theorem
does not assume or construct a global trivialization of a nontrivial bundle.
-/

noncomputable section

open scoped ContDiff

namespace IndexTheory.SpinCIndex

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- The fixed-time heat weight factors through every actual spatial derivative. -/
theorem iteratedFDeriv_heatTerm (rate : ι → ℝ) (v : ι → E → F)
    (hv : ∀ j, ContDiff ℝ ∞ (v j)) (t : ℝ) (n : ℕ) (j : ι) (x : E) :
    iteratedFDeriv ℝ n (fun y => Real.exp (-t * rate j) • v j y) x =
      Real.exp (-t * rate j) • iteratedFDeriv ℝ n (v j) x :=
  iteratedFDeriv_const_smul_apply' ((hv j).contDiffAt.of_le (by simp))

/-- Quantitative bounds on the actual coefficient jets give smoothness of the
same summed heat series in its fixed local model. Exponents may depend on order. -/
theorem contDiff_heatSeries_of_derivative_bounds
    (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j) (v : ι → E → F)
    (hv : ∀ j, ContDiff ℝ ∞ (v j)) (C : ℕ → ℝ) (m : ℕ → ℕ)
    (hbound : ∀ n j x, ‖iteratedFDeriv ℝ n (v j) x‖ ≤ C n * (rate j + 1) ^ m n)
    {t : ℝ} (ht : 0 < t)
    (hs : Summable (fun j => Real.exp (-(t / 2) * rate j))) :
    ContDiff ℝ ∞ (fun x => ∑' j, Real.exp (-t * rate j) • v j x) := by
  apply contDiff_tsum (fun j => (hv j).const_smul (Real.exp (-t * rate j)))
    (v := fun n j => C n * ((rate j + 1) ^ m n * Real.exp (-t * rate j)))
  · intro n _
    exact (Real.summable_one_add_pow_heat_of_halfTime rate hrate ht hs (m n)).mul_left (C n)
  · intro n j x _
    rw [iteratedFDeriv_heatTerm rate v hv, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ Real.exp (-t * rate j) * (C n * (rate j + 1) ^ m n) :=
        mul_le_mul_of_nonneg_left (hbound n j x) (Real.exp_pos _).le
      _ = _ := by ring

/-- Each iterated spatial derivative equals the convergent series of the
original coefficient derivatives. This is the termwise identity needed to
apply an actual local second-order differential operator to the kernel. -/
theorem iteratedFDeriv_heatSeries_of_derivative_bounds
    (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j) (v : ι → E → F)
    (hv : ∀ j, ContDiff ℝ ∞ (v j)) (C : ℕ → ℝ) (m : ℕ → ℕ)
    (hbound : ∀ n j x, ‖iteratedFDeriv ℝ n (v j) x‖ ≤ C n * (rate j + 1) ^ m n)
    {t : ℝ} (ht : 0 < t)
    (hs : Summable (fun j => Real.exp (-(t / 2) * rate j))) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (fun y => ∑' j, Real.exp (-t * rate j) • v j y) x =
      ∑' j, Real.exp (-t * rate j) • iteratedFDeriv ℝ n (v j) x := by
  have hsum (k : ℕ) :
      Summable (fun j => C k * ((rate j + 1) ^ m k * Real.exp (-t * rate j))) :=
    (Real.summable_one_add_pow_heat_of_halfTime rate hrate ht hs (m k)).mul_left (C k)
  have hb (k : ℕ) (j : ι) (y : E) :
      ‖iteratedFDeriv ℝ k (fun z => Real.exp (-t * rate j) • v j z) y‖ ≤
        C k * ((rate j + 1) ^ m k * Real.exp (-t * rate j)) := by
    rw [iteratedFDeriv_heatTerm rate v hv, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ Real.exp (-t * rate j) * (C k * (rate j + 1) ^ m k) :=
        mul_le_mul_of_nonneg_left (hbound k j y) (Real.exp_pos _).le
      _ = _ := by ring
  rw [iteratedFDeriv_tsum_apply (N := ⊤)
    (fun j => (hv j).const_smul (Real.exp (-t * rate j)))
    (fun k _ => hsum k) (fun k j y _ => hb k j y) (by simp)]
  apply tsum_congr
  intro j
  exact iteratedFDeriv_heatTerm rate v hv t n j x

end IndexTheory.SpinCIndex
