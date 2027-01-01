import IndexTheory.SpinCIndex.BundleHeatSmooth
import Mathlib.Analysis.Complex.Basic

/-!
# Polynomial coefficients in smooth original-bundle heat sums

Local polynomial bounds for the unweighted original sections imply bounds
after multiplication by polynomially polynomially bounded complex coefficients. The section is
constructed in the original carrier; the same atlas is required to be complex
linear as well as real linear.
-/

noncomputable section

open Bundle Filter
open scoped Topology Manifold ContDiff

namespace IndexTheory.SpinCIndex

variable {ι E H M F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℂ (V x)]
  [∀ x, CompleteSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]

/-- The original-bundle heat series with polynomially bounded complex coefficients has an
actual smooth representative, derived from unweighted local derivative bounds. -/
theorem exists_section_polynomialHeatSeries
    (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j) (v : ι → ∀ x, V x)
    (C₀ : ℝ) (m₀ : ℕ) (hb : ∀ j x, ‖v j x‖ ≤ C₀ * (rate j + 1) ^ m₀)
    (vloc : M → ι → E → F) (hv : ∀ p j, ContDiff ℝ ∞ (vloc p j))
    (C : M → ℕ → ℝ) (m : M → ℕ → ℕ)
    (hbound : ∀ p n j z, ‖iteratedFDeriv ℝ n (vloc p j) z‖ ≤ C p n * (rate j + 1) ^ m p n)
    (hloc : ∀ p, ∀ᶠ x in 𝓝 p, ∀ j,
      (trivializationAt F V p ⟨x, v j x⟩).2 = vloc p j (extChartAt I p x))
    (a : ι → ℂ) (A : ℝ) (hA : 0 ≤ A) (q : ℕ)
    (ha : ∀ j, ‖a j‖ ≤ A * (rate j + 1) ^ q)
    {t : ℝ} (ht : 0 < t) (hs : Summable (fun j => Real.exp (-(t / 2) * rate j))) :
    ∃ s : ContMDiffSection I F ∞ V,
      ∀ x, s x = ∑' j, Real.exp (-t * rate j) • (a j • v j x) := by
  let w (j : ι) (x : M) := a j • v j x
  let wl (p : M) (j : ι) (z : E) := a j • vloc p j z
  have hwl (p : M) (j : ι) : ContDiff ℝ ∞ (wl p j) := (hv p j).const_smul (a j)
  have hwb (j : ι) (x : M) : ‖w j x‖ ≤ (A * C₀) * (rate j + 1) ^ (q + m₀) := by
    change ‖a j • v j x‖ ≤ _
    rw [norm_smul]
    exact (mul_le_mul (ha j) (hb j x) (norm_nonneg _) (mul_nonneg hA (pow_nonneg (by linarith [hrate j]) q))).trans_eq
      (by rw [pow_add]; ring)
  have hsum (x : M) : Summable (fun j => Real.exp (-t * rate j) • w j x) :=
    (summable_norm_heat_smul_of_polynomial_bound rate hrate (fun j => w j x)
      (A * C₀) (q + m₀) (fun j => hwb j x) ht hs).of_norm
  have hj (p : M) (n : ℕ) (j : ι) (z : E) :
      ‖iteratedFDeriv ℝ n (wl p j) z‖ ≤ (A * C p n) * (rate j + 1) ^ (q + m p n) := by
    rw [iteratedFDeriv_const_smul_apply' ((hv p j).contDiffAt.of_le (by simp))]
    exact (ContinuousMultilinearMap.opNorm_smul_le (a j) (iteratedFDeriv ℝ n (vloc p j) z)).trans
      ((mul_le_mul (ha j) (hbound p n j z)
        (ContinuousMultilinearMap.opNorm_nonneg _)
        (mul_nonneg hA (pow_nonneg (by linarith [hrate j]) q))).trans_eq (by rw [pow_add]; ring))
  have hl (p : M) : ∀ᶠ x in 𝓝 p, ∀ j,
      (trivializationAt F V p ⟨x, w j x⟩).2 = wl p j (extChartAt I p x) := by
    filter_upwards [hloc p, (trivializationAt F V p).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V p)] with x hx hbase j
    change (trivializationAt F V p ⟨x, a j • v j x⟩).2 = a j • vloc p j (extChartAt I p x)
    rw [(trivializationAt F V p).linear ℂ hbase |>.map_smul, hx j]
  exact ⟨heatSeriesSection rate hrate w wl hwl (fun p n => A * C p n) (fun p n => q + m p n) hj t ht hs hsum hl,
    fun _ => rfl⟩

end IndexTheory.SpinCIndex
