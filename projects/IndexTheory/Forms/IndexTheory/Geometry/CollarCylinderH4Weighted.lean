import IndexTheory.Geometry.CollarCylinderH4

/-!
# The weighted weak heat identity for the collar piece

The first-variable weak heat identity for the collar piece of the APS parametrix with a weight in
each variable and an arbitrary fibre map on the right, in the shape used by the glued parametrix
and by its transpose.
-/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

namespace Collar

section CylColumnH4Weighted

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

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [FiniteDimensional ℝ EM]
  [IsManifold 𝓘(ℝ, EM) ∞ M] in
/-- Where a neck weight with support in `[-ε, R/2]` is nonzero on `K`, the point is a cylinder
point `c(y, -u)` with `u ≥ 0` (the window lemma `hKs` excludes `s ∈ (0, ε]`). -/
theorem exists_cylPoint_of_neckWeight_ne_zero {R ε : ℝ} {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ϕ : ℝ → ℝ} (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    {x' : M} (hx'K : x' ∈ K) (hw : neckWeight c ϕ x' ≠ 0) :
    ∃ y' u', 0 ≤ u' ∧ c.symm x' = (y', -u') := by
  have ht : x' ∈ c.target := by
    by_contra hn
    exact hw (by simp only [neckWeight, hn, ↓reduceIte])
  have hw' : ϕ (-(c.symm x').2) ≠ 0 := by
    simpa only [neckWeight, ht, ↓reduceIte] using hw
  have hp : c.symm x' ∈ c.source := c.toPartialEquiv.map_target ht
  have hcp : c (c.symm x') = x' := c.toPartialEquiv.right_inv ht
  have h1 : -R / 2 ≤ (c.symm x').2 := by
    by_contra hn
    exact hw' (hϕ0 _ (by linarith))
  have h2 : (c.symm x').2 ≤ ε := by
    by_contra hn
    exact hw' (hϕε _ (by linarith))
  have h3 := hKs _ hp (by rw [hcp]; exact hx'K) h1 h2
  exact ⟨(c.symm x').1, -(c.symm x').2, by linarith, by simp⟩

variable [T2Space M] [SigmaCompactSpace M]

/-- **The x-side heat identity for a weighted, projected cylinder column, at every column point.**
For the collar part `(Ψ(x) Φ(x')) • K̃_τ(x, x') ∘ Pr` of the parametrix (cut-off `ψ` in the first
variable, any weight `ϕ` supported in `[-ε, R/2]` in the second, any fibre map `Pr`):
`d/dτ ∫_K ⟨φ, Q_τ(·, x′) b⟩ = −∫_K ⟨D²φ, Q_t(·, x′) b⟩ − Φ(x′) ∫_K ⟨φ, (ψ″ K̃_t + 2ψ′ ∂_u K̃_t)(·, x′) Pr b⟩`.
For `x′` outside the window both sides vanish; inside, this is `hasDerivAt_setIntegral_cylColumn`
with `b := Φ(x′) • Pr b`. With `ψ` and `ϕ` swapped and `Pr = ιP⁺ρ` at the second point this is the
x-side identity of the transposed collar kernel. -/
theorem hasDerivAt_setIntegral_cylColumn_weighted (hc : IsometricNeckOn c h oY g o V)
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
      (0 ≤ lam → pair4 h (slices4 0 (collarPullT c χ hχ φ)) ξ = 0) ∧
      (lam < 0 → pair4 h ξ (normals4 0
        ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
          (collarPullT c χ hχ φ))) = 0))
    {x' : M} (hx'K : x' ∈ K) (Pr : Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n)
    (b : Whitney.FormFibre4 WM.n) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun τ => ∫ x in K, fibrePair4 WM g φ x
        (((neckWeight c ψ x * neckWeight c ϕ x') •
          (cylKernel4 WY WM h oY c c.symm τ x x').comp Pr) b)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g)
      (∫ x in K, (-fibrePair4 WM g ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac φ)) x
          (((neckWeight c ψ x * neckWeight c ϕ x') •
            (cylKernel4 WY WM h oY c c.symm t x x').comp Pr) b) -
        neckWeight c ϕ x' * fibrePair4 WM g φ x (neckWeight c (deriv (deriv ψ)) x •
            cylKernel4 WY WM h oY c c.symm t x x' (Pr b) +
          neckWeight c (fun u => 2 * deriv ψ u) x • cylKernel4Du WY WM h oY c c.symm t x x' (Pr b)))
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) t := by
  have hre : ∀ (τ : ℝ) (x : M), (((neckWeight c ψ x * neckWeight c ϕ x') •
      (cylKernel4 WY WM h oY c c.symm τ x x').comp Pr) b) =
      neckWeight c ψ x • cylKernel4 WY WM h oY c c.symm τ x x' (neckWeight c ϕ x' • Pr b) := by
    intro τ x
    rw [smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_smul]
  simp_rw [hre]
  by_cases hw : neckWeight c ϕ x' = 0
  · simp only [hw, zero_smul, map_zero, smul_zero, neg_zero, zero_mul, sub_zero,
      MeasureTheory.integral_zero]
    exact hasDerivAt_const t (0 : ℝ)
  obtain ⟨y', u', hu', hx'⟩ := exists_cylPoint_of_neckWeight_ne_zero hKs hϕ0 hϕε hx'K hw
  have H := hasDerivAt_setIntegral_cylColumn WY WM hc hχV W hWV hWs hU hUS hχU hR hAU hAW hwS hwV
    hK hAK hKs hψ hψ0 hψε hψ1 hφ hAPS hu' hx' (neckWeight c ϕ x' • Pr b) ht ht1
  refine H.congr_deriv ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_smul, smul_eq_mul, map_add]
  ring

end CylColumnH4Weighted

end Collar

end IndexTheory
