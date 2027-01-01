import IndexTheory.Geometry.CollarHeatKernels
import IndexTheory.Geometry.CollarKernelTimeContinuity
import IndexTheory.Geometry.CollarKernelTimeMinus

/-! # Time derivatives of the actual weighted collar kernel operators -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.Collar
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data E M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (Y × ℝ) M ∞)

/-- The whole weighted plus collar operator has the actual time derivative,
including where either cutoff vanishes or either point is outside the neck. -/
theorem hasDerivAt_collarKernelPlus {R ε : ℝ} (K : Set M)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ0 : ∀ u, R / 2 < u → ψ u = 0) (hψε : ∀ u, u < -ε → ψ u = 0)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    (Pr : M → Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (x y : K) :
    HasDerivAt (fun r => B08.collarKernel WM c (cylKernel4 WY WM h oY c c.symm) Pr ψ ϕ K r x y)
      (B08.collarKernel WM c (cylKernel4Dt WY WM h oY c c.symm) Pr ψ ϕ K t x y) t := by
  by_cases hx : neckWeight c ψ x = 0
  · simpa only [B08.collarKernel,hx,zero_mul,zero_smul] using
      hasDerivAt_const t (0 : Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n)
  by_cases hy : neckWeight c ϕ y = 0
  · simpa only [B08.collarKernel,hy,mul_zero,zero_smul] using
      hasDerivAt_const t (0 : Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n)
  obtain ⟨x₀,u,hu,hxu⟩ := exists_cylPoint_of_neckWeight_ne_zero hKs hψ0 hψε x.property hx
  obtain ⟨y₀,v,hv,hyv⟩ := exists_cylPoint_of_neckWeight_ne_zero hKs hϕ0 hϕε y.property hy
  have hxu0 : (c.symm x).2 ≤ 0 := by rw [hxu]; exact neg_nonpos.mpr hu
  have hyv0 : (c.symm y).2 ≤ 0 := by rw [hyv]; exact neg_nonpos.mpr hv
  have hd := (hasDerivAt_cylKernel4_time WY WM h oY c c.symm ht ht1 x y hxu0 hyv0).clm_comp
    (hasDerivAt_const t (Pr y))
  simp only [ContinuousLinearMap.comp_zero,add_zero] at hd
  exact hd.const_smul (neckWeight c ψ x * neckWeight c ϕ y)

/-- The whole weighted minus collar operator has the actual time derivative,
including where either cutoff vanishes or either point is outside the neck. -/
theorem hasDerivAt_collarKernelMinus {R ε : ℝ} (K : Set M)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ0 : ∀ u, R / 2 < u → ψ u = 0) (hψε : ∀ u, u < -ε → ψ u = 0)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    (Pr : M → Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (x y : K) :
    HasDerivAt (fun r => B08.collarKernel WM c (cylKernel4Minus WY WM h oY c c.symm) Pr ψ ϕ K r x y)
      (B08.collarKernel WM c (cylKernel4MinusDt WY WM h oY c c.symm) Pr ψ ϕ K t x y) t := by
  by_cases hx : neckWeight c ψ x = 0
  · simpa only [B08.collarKernel,hx,zero_mul,zero_smul] using
      hasDerivAt_const t (0 : Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n)
  by_cases hy : neckWeight c ϕ y = 0
  · simpa only [B08.collarKernel,hy,mul_zero,zero_smul] using
      hasDerivAt_const t (0 : Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n)
  obtain ⟨x₀,u,hu,hxu⟩ := exists_cylPoint_of_neckWeight_ne_zero hKs hψ0 hψε x.property hx
  obtain ⟨y₀,v,hv,hyv⟩ := exists_cylPoint_of_neckWeight_ne_zero hKs hϕ0 hϕε y.property hy
  have hxu0 : (c.symm x).2 ≤ 0 := by rw [hxu]; exact neg_nonpos.mpr hu
  have hyv0 : (c.symm y).2 ≤ 0 := by rw [hyv]; exact neg_nonpos.mpr hv
  have hd := (hasDerivAt_cylKernel4Minus_time WY WM h oY c c.symm ht ht1 x y hxu0 hyv0).clm_comp
    (hasDerivAt_const t (Pr y))
  simp only [ContinuousLinearMap.comp_zero,add_zero] at hd
  exact hd.const_smul (neckWeight c ψ x * neckWeight c ϕ y)

end IndexTheory.Collar
