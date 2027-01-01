import IndexTheory.Geometry.CollarCylinderH4WeightedMinus
import IndexTheory.Geometry.CollarOrientationFlip
import IndexTheory.Geometry.CollarAPSCore
import IndexTheory.Geometry.CollarColumnAPSAdj

/-! # Weak heat equation on the actual negative APS domain -/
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

/-- The negative weighted collar heat kernel satisfies the weak heat equation
for the original ambient orientation and its actual complementary APS domain. -/
theorem hasDerivAt_setIntegral_cylColumnMinus_of_apsDomain (hc : IsometricNeckOn c h oY g o V)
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
      DifferentialForm 𝓘(ℝ, EM) M 4} (hφ : φ ∈ (signatureComplex4 g o).minus)
    (hAPS : φ ∈ apsSquaredDomain h oY c χ hχ (Iio 0))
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
  have hp : φ ∈ (signatureComplex4 g o.opposite).plus := by
    rwa [signatureComplex4_plus_opposite]
  have ha := (mem_apsSquaredDomain h oY c χ hχ (Iio 0) φ).mp hAPS
  have H := hasDerivAt_setInt_cylColumnMinus_weighted WY WM hc.opposite hχV W hWV hWs
    hU hUS hχU hR hAU hAW hwS hwV hK hAK hKs hψ hψ0 hψε hψ1 hϕ0 hϕε hp
    (fun ξ lam hξ => ⟨fun hlam => by
      rw [timeFirstOrientation_opposite, signatureComplex4_dirac_opposite]
      exact (ha ξ lam hξ).2 (not_lt.mpr hlam), (ha ξ lam hξ).1⟩) hx'K Pr b ht ht1
  simpa only [signatureComplex4_dirac_opposite] using H

end CylColumnH4WeightedMinus
end Collar
end IndexTheory
