import IndexTheory.Geometry.CollarKernelPairedSeries
import IndexTheory.Analysis.APSKernelIntertwine

/-! # Paired symmetry of the actual collar kernels -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory.Collar
open SpectralEta
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EM) M} {o : ManifoldOrientation 𝓘(ℝ, EM) M 4}
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}
local notation "FormsM" => DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
  DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 × DifferentialForm 𝓘(ℝ, EM) M 4

include hχ

/-- The actual positive collar kernel is symmetric on chiral forms, with its two cutoff weights transposed. -/
theorem fibrePair4_cylKernel4_symm (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) {H B : FormsM}
    (hH : H ∈ (signatureComplex4 g o).plus) (hB : B ∈ (signatureComplex4 g o).plus)
    {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hϕ : ContDiff ℝ ∞ ϕ)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {y y' : Y} {s s' : ℝ} (hpS : ((y,s) : Y × ℝ) ∈ c.source)
    (hpV : ((y,s) : Y × ℝ) ∈ V) (hχ1 : χ (y,s) = 1)
    (hpS' : ((y',s') : Y × ℝ) ∈ c.source) (hpV' : ((y',s') : Y × ℝ) ∈ V)
    (hχ1' : χ (y',s') = 1) (hs : s ≤ 0) (hs' : s' ≤ 0) :
    fibrePair4 WM g H (c (y,s))
      ((neckWeight c ψ (c (y,s)) * neckWeight c ϕ (c (y',s'))) •
        cylKernel4 WY WM h oY c c.symm t (c (y,s)) (c (y',s')) (formVec4 WM B (c (y',s')))) =
    fibrePair4 WM g B (c (y',s'))
      ((neckWeight c ϕ (c (y',s')) * neckWeight c ψ (c (y,s))) •
        cylKernel4 WY WM h oY c c.symm t (c (y',s')) (c (y,s)) (formVec4 WM H (c (y,s)))) := by
  have hl := (hasSum_cylKernel4_pairing WY WM (hχ := hχ) hc hχV hH hwS hwV
    hψ hψ0 hψε ht ht1 hpS hpV hχ1 hpS' hs hs' (formVec4 WM B (c (y',s')))).mul_left
      (neckWeight c ϕ (c (y',s')))
  have hr := (hasSum_cylKernel4_pairing WY WM (hχ := hχ) hc hχV hB hwS hwV
    hϕ hϕ0 hϕε ht ht1 hpS' hpV' hχ1' hpS hs' hs (formVec4 WM H (c (y,s)))).mul_left
      (neckWeight c ψ (c (y,s)))
  have heq := hl.unique (HasSum.congr_fun hr fun i => by
    rw [neckWeight_apply_of_mem c ψ hpS, neckWeight_apply_of_mem c ϕ hpS',
      apsHeatKernel_symm (evenSigEigenvalue h oY i) t (-s') (-s)]
    ring)
  simp only [map_smul, smul_eq_mul] at heq ⊢
  nlinarith [heq]

/-- The actual negative collar kernel is symmetric on chiral forms, with its two cutoff weights transposed. -/
theorem fibrePair4_cylKernel4Minus_symm (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) {H B : FormsM}
    (hH : H ∈ (signatureComplex4 g o).minus) (hB : B ∈ (signatureComplex4 g o).minus)
    {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hϕ : ContDiff ℝ ∞ ϕ)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {y y' : Y} {s s' : ℝ} (hpS : ((y,s) : Y × ℝ) ∈ c.source)
    (hpV : ((y,s) : Y × ℝ) ∈ V) (hχ1 : χ (y,s) = 1)
    (hpS' : ((y',s') : Y × ℝ) ∈ c.source) (hpV' : ((y',s') : Y × ℝ) ∈ V)
    (hχ1' : χ (y',s') = 1) (hs : s ≤ 0) (hs' : s' ≤ 0) :
    fibrePair4 WM g H (c (y,s))
      ((neckWeight c ψ (c (y,s)) * neckWeight c ϕ (c (y',s'))) •
        cylKernel4Minus WY WM h oY c c.symm t (c (y,s)) (c (y',s')) (formVec4 WM B (c (y',s')))) =
    fibrePair4 WM g B (c (y',s'))
      ((neckWeight c ϕ (c (y',s')) * neckWeight c ψ (c (y,s))) •
        cylKernel4Minus WY WM h oY c c.symm t (c (y',s')) (c (y,s)) (formVec4 WM H (c (y,s)))) := by
  have hl := (hasSum_cylKernel4Minus_pairing WY WM (hχ := hχ) hc hχV hH hwS hwV
    hψ hψ0 hψε ht ht1 hpS hpV hχ1 hpS' hs hs' (formVec4 WM B (c (y',s')))).mul_left
      (neckWeight c ϕ (c (y',s')))
  have hr := (hasSum_cylKernel4Minus_pairing WY WM (hχ := hχ) hc hχV hB hwS hwV
    hϕ hϕ0 hϕε ht ht1 hpS' hpV' hχ1' hpS hs' hs (formVec4 WM H (c (y,s)))).mul_left
      (neckWeight c ψ (c (y,s)))
  have heq := hl.unique (HasSum.congr_fun hr fun i => by
    rw [neckWeight_apply_of_mem c ψ hpS, neckWeight_apply_of_mem c ϕ hpS',
      apsHeatKernelAdj_symm (evenSigEigenvalue h oY i) t (-s') (-s)]
    ring)
  simp only [map_smul, smul_eq_mul] at heq ⊢
  nlinarith [heq]
end IndexTheory.Collar
