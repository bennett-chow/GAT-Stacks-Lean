import IndexTheory.SpinCIndex.BundlePolynomialHeat
import IndexTheory.SpinCIndex.SectionKernel

/-!
# Smooth columns of the actual two-fiber spectral kernel

Fixing the input point and input vector gives polynomially growing coefficients,
not generally bounded Hilbert Fourier coefficients. The polynomial section-sum
construction gives an actual original smooth output section. It agrees with the
already convergent operator-valued kernel, not a newly defined substitute.
Joint regularity in the input point and time is a separate obligation.
-/

noncomputable section
open Bundle Filter
open scoped Topology Manifold ContDiff

namespace IndexTheory.SpinCIndex

variable {ι E H M F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, CompleteSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]

/-- Every original kernel column is a genuine smooth section once the actual
local eigensection jet bounds and heat counting are supplied. -/
theorem exists_smooth_spectralKernelColumn
    (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j) (v : ι → ∀ x, V x)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (m₀ : ℕ) (hb : ∀ j x, ‖v j x‖ ≤ C₀ * (rate j + 1) ^ m₀)
    (vloc : M → ι → E → F) (hv : ∀ p j, ContDiff ℝ ∞ (vloc p j))
    (C : M → ℕ → ℝ) (m : M → ℕ → ℕ)
    (hbound : ∀ p n j z, ‖iteratedFDeriv ℝ n (vloc p j) z‖ ≤ C p n * (rate j + 1) ^ m p n)
    (hloc : ∀ p, ∀ᶠ x in 𝓝 p, ∀ j,
      (trivializationAt F V p ⟨x, v j x⟩).2 = vloc p j (extChartAt I p x))
    {t : ℝ} (ht : 0 < t) (hs : Summable (fun j => Real.exp (-(t / 2) * rate j)))
    (y : M) (ξ : V y) :
    ∃ s : ContMDiffSection I F ∞ V, ∀ x, s x = spectralSectionKernel v rate t x y ξ := by
  have ha (j : ι) : ‖inner ℂ (v j y) ξ‖ ≤ (C₀ * ‖ξ‖) * (rate j + 1) ^ m₀ := by
    calc
      _ ≤ ‖v j y‖ * ‖ξ‖ := norm_inner_le_norm _ _
      _ ≤ (C₀ * (rate j + 1) ^ m₀) * ‖ξ‖ :=
        mul_le_mul_of_nonneg_right (hb j y) (norm_nonneg _)
      _ = _ := by ring
  obtain ⟨s, hsval⟩ := exists_section_polynomialHeatSeries rate hrate v C₀ m₀ hb
    vloc hv C m hbound hloc (fun j => inner ℂ (v j y) ξ) (C₀ * ‖ξ‖)
    (mul_nonneg hC₀ (norm_nonneg _)) m₀ ha ht hs
  refine ⟨s, fun x => ?_⟩
  rw [hsval x]
  have hk := (hasSum_spectralSectionKernel v rate hrate C₀ hC₀ m₀ hb ht hs x y).mapL
    (ContinuousLinearMap.apply ℂ (V x) ξ)
  simpa only [ContinuousLinearMap.apply_apply, smul_apply,
    InnerProductSpace.rankOne_apply] using hk.tsum_eq

end IndexTheory.SpinCIndex
