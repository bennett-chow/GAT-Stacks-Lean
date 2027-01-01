import IndexTheory.Geometry.CollarDeltaLimitValueMinus
import IndexTheory.Geometry.CollarDeltaLimitValuePlus
import IndexTheory.Geometry.WhitneyChiralRealization

/-! # Initial values of projected APS collar columns -/
noncomputable section
open Set MeasureTheory Bundle Manifold DifferentialGeometry TopologicalSpace Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators
namespace IndexTheory.Collar
section DeltaValue

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data Euclidean4 M)
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M} {o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4}
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Euclidean4) (Y × ℝ) M ∞}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The minus projected collar kernel has the actual APS initial value. -/
theorem tendsto_setIntegral_cylColumnMinus_proj (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V)
    (hWs : (W : Set (Y × ℝ)) ⊆ c.source) {R ε : ℝ} (hR : 0 < R)
    (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W) (hχA : ∀ p ∈ (univ : Set Y) ×ˢ Ioc (-R) 0, χ p = 1)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {K : Set M} (hK : IsCompact K) (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0)
    {φ : DifferentialForm 𝓘(ℝ, Euclidean4) M 0 × DifferentialForm 𝓘(ℝ, Euclidean4) M 1 ×
      DifferentialForm 𝓘(ℝ, Euclidean4) M 2 × DifferentialForm 𝓘(ℝ, Euclidean4) M 3 ×
      DifferentialForm 𝓘(ℝ, Euclidean4) M 4} (hφ : φ ∈ (signatureComplex4 g o).minus)
    {y' : Y} {u' : ℝ} (hu' : 0 ≤ u') {x' : M} (hx' : c.symm x' = (y', -u'))
    (hxT : x' ∈ c.target) (hpV : ((y', -u') : Y × ℝ) ∈ V) (hχ1 : χ (y', -u') = 1)
    (b : Whitney.FormFibre4 WM.n)
    (hAPS : φ ∈ apsSquaredDomain h oY c χ hχ (Iio 0)) :
    Tendsto (fun r => ∫ x in K, fibrePair4 WM g φ x
        (neckWeight c ψ x • cylKernel4Minus WY WM h oY c c.symm r x x' (A4Geom.projMinusW WM g o x' b))
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g) (𝓝[>] 0)
      (𝓝 (ψ u' * fibrePair4 WM g φ x' b)) := by
  obtain ⟨B, hB, hBx⟩ := exists_formVec4_projMinusW WM g o b
  have hlim := tendsto_setIntegral_cylColumnMinus_formVec4 WY WM hc hχV W hWV hWs hR
    hAW hχA hwS hwV hK hAK hKs hψ hψ0 hψε hφ hB hu' hx' hxT hpV hχ1 hAPS
  rw [hBx, fibrePair4_projMinusW WM g o hφ] at hlim
  exact hlim

/-- The plus projected collar kernel has the actual APS initial value. -/
theorem tendsto_setIntegral_cylColumnPlus_proj (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V)
    (hWs : (W : Set (Y × ℝ)) ⊆ c.source) {R ε : ℝ} (hR : 0 < R)
    (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W) (hχA : ∀ p ∈ (univ : Set Y) ×ˢ Ioc (-R) 0, χ p = 1)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {K : Set M} (hK : IsCompact K) (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0)
    {φ : DifferentialForm 𝓘(ℝ, Euclidean4) M 0 × DifferentialForm 𝓘(ℝ, Euclidean4) M 1 ×
      DifferentialForm 𝓘(ℝ, Euclidean4) M 2 × DifferentialForm 𝓘(ℝ, Euclidean4) M 3 ×
      DifferentialForm 𝓘(ℝ, Euclidean4) M 4} (hφ : φ ∈ (signatureComplex4 g o).plus)
    {y' : Y} {u' : ℝ} (hu' : 0 ≤ u') {x' : M} (hx' : c.symm x' = (y', -u'))
    (hxT : x' ∈ c.target) (hpV : ((y', -u') : Y × ℝ) ∈ V) (hχ1 : χ (y', -u') = 1)
    (b : Whitney.FormFibre4 WM.n)
    (hAPS : φ ∈ apsSquaredDomain h oY c χ hχ (Ici 0)) :
    Tendsto (fun r => ∫ x in K, fibrePair4 WM g φ x
        (neckWeight c ψ x • cylKernel4 WY WM h oY c c.symm r x x' (A4Geom.projPlusW WM g o x' b))
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g) (𝓝[>] 0)
      (𝓝 (ψ u' * fibrePair4 WM g φ x' b)) := by
  obtain ⟨B, hB, hBx⟩ := exists_formVec4_projPlusW WM g o b
  have hlim := tendsto_setIntegral_cylColumn_formVec4 WY WM hc hχV W hWV hWs hR
    hAW hχA hwS hwV hK hAK hKs hψ hψ0 hψε hφ hB hu' hx' hxT hpV hχ1 hAPS
  rw [hBx, fibrePair4_projPlusW WM g o hφ] at hlim
  exact hlim
end DeltaValue
end IndexTheory.Collar
