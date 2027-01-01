import IndexTheory.Geometry.CollarCylinderH4Weighted
import IndexTheory.Geometry.CollarCylinderH4Minus

/-!
Recovered from QSP’s existing `work/della/claude1015/OM` proofs.

# The weighted weak heat identity for the collar piece of the `Ω⁻` parametrix

The `Ω⁻` copy of `CollarCylinderH4Weighted`: the first-variable weak heat identity for the
weighted, projected `Ω⁻` cylinder column `(Ψ(x) Φ(x′)) • K̃⁻_τ(x, x′) ∘ Pr`, for the neck of the
reversed boundary orientation and the adjoint mode-wise test conditions.
-/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

namespace Collar

section CylColumnH4WeightedMinus

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EM) M} {o : ManifoldOrientation 𝓘(ℝ, EM) M 4}
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [T2Space M] [SigmaCompactSpace M]

/-- **The x-side heat identity for a weighted, projected `Ω⁻` cylinder column, at every column
point.** For `(Ψ(x) Φ(x′)) • K̃⁻_τ(x, x′) ∘ Pr` (cut-off `ψ` in the first variable, any weight `ϕ`
supported in `[-ε, R/2]` in the second, any fibre map `Pr`), with the neck of `−o_Y` and the adjoint
mode-wise conditions on the test form:
`d/dτ ∫_K ⟨φ, Q_τ(·, x′) b⟩ = −∫_K ⟨D²φ, Q_t(·, x′) b⟩ − Φ(x′) ∫_K ⟨φ, (ψ″ K̃⁻_t + 2ψ′ ∂_u K̃⁻_t)(·, x′) Pr b⟩`. -/
theorem hasDerivAt_setInt_cylColumnMinus_weighted (hc : IsometricNeckOn c h oY.opposite g o V)
    (hχV : tsupport χ ⊆ V) (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V)
    (hWs : (W : Set (Y × ℝ)) ⊆ c.source) {U : Set (Y × ℝ)} (hU : IsOpen U)
    (hUS : U ⊆ c.source) (hχU : ∀ p ∈ U, χ p = 1) {R ε : ℝ} (hR : 0 < R)
    (hAU : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ U) (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {K : Set M} (hK : IsCompact K) (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1)
    {ϕ : ℝ → ℝ} (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    {φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4} (hφ : φ ∈ (signatureComplex4 g o).plus)
    (hAPS : ∀ ξ lam, IsBEigen h oY ξ lam →
      (0 ≤ lam → pair4 h ξ (normals4 0
        ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY.opposite)).dirac
          (collarPullT c χ hχ φ))) = 0) ∧
      (lam < 0 → pair4 h (slices4 0 (collarPullT c χ hχ φ)) ξ = 0))
    {x' : M} (hx'K : x' ∈ K) (Pr : Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n)
    (b : Whitney.FormFibre4 WM.n) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun τ => ∫ x in K, fibrePair4 WM g φ x
        (((neckWeight c ψ x * neckWeight c ϕ x') •
          (cylKernel4Minus WY WM h oY c c.symm τ x x').comp Pr) b)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g)
      (∫ x in K, (-fibrePair4 WM g ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac φ)) x
          (((neckWeight c ψ x * neckWeight c ϕ x') •
            (cylKernel4Minus WY WM h oY c c.symm t x x').comp Pr) b) -
        neckWeight c ϕ x' * fibrePair4 WM g φ x (neckWeight c (deriv (deriv ψ)) x •
            cylKernel4Minus WY WM h oY c c.symm t x x' (Pr b) +
          neckWeight c (fun u => 2 * deriv ψ u) x • cylKernel4MinusDu WY WM h oY c c.symm t x x' (Pr b)))
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) t := by
  have hre : ∀ (τ : ℝ) (x : M), (((neckWeight c ψ x * neckWeight c ϕ x') •
      (cylKernel4Minus WY WM h oY c c.symm τ x x').comp Pr) b) =
      neckWeight c ψ x • cylKernel4Minus WY WM h oY c c.symm τ x x' (neckWeight c ϕ x' • Pr b) := by
    intro τ x
    rw [smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_smul]
  simp_rw [hre]
  by_cases hw : neckWeight c ϕ x' = 0
  · simp only [hw, zero_smul, map_zero, smul_zero, neg_zero, zero_mul, sub_zero,
      MeasureTheory.integral_zero]
    exact hasDerivAt_const t (0 : ℝ)
  obtain ⟨y', u', hu', hx'⟩ := exists_cylPoint_of_neckWeight_ne_zero hKs hϕ0 hϕε hx'K hw
  have H := hasDerivAt_setIntegral_cylColumnMinus WY WM hc hχV W hWV hWs hU hUS hχU hR hAU hAW hwS hwV
    hK hAK hKs hψ hψ0 hψε hψ1 hφ hAPS hu' hx' (neckWeight c ϕ x' • Pr b) ht ht1
  refine H.congr_deriv ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_smul, smul_eq_mul, map_add]
  ring

end CylColumnH4WeightedMinus

end Collar

end IndexTheory
