import IndexTheory.Geometry.CollarDeltaLimitCore
import IndexTheory.Geometry.CollarCoefficientReconstruction

/-! # Initial values of actual positive APS collar columns -/
noncomputable section
open Set MeasureTheory Bundle Manifold DifferentialGeometry TopologicalSpace Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators
namespace IndexTheory.Collar
section DeltaValue

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EM) M} {o : ManifoldOrientation 𝓘(ℝ, EM) M 4}
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The positive collar heat column converges to the actual fibre pairing on the
squared APS domain. Boundary cut conditions and the spectral-sum value are derived. -/
theorem tendsto_setIntegral_cylColumn_formVec4 (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V)
    (hWs : (W : Set (Y × ℝ)) ⊆ c.source) {R ε : ℝ} (hR : 0 < R)
    (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W) (hχA : ∀ p ∈ (univ : Set Y) ×ˢ Ioc (-R) 0, χ p = 1)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {K : Set M} (hK : IsCompact K) (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0)
    {φ B : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4} (hφ : φ ∈ (signatureComplex4 g o).plus)
    (hB : B ∈ (signatureComplex4 g o).plus)
    {y' : Y} {u' : ℝ} (hu' : 0 ≤ u') {x' : M} (hx' : c.symm x' = (y', -u'))
    (hxT : x' ∈ c.target) (hpV : ((y', -u') : Y × ℝ) ∈ V) (hχ1 : χ (y', -u') = 1)
    (hAPS : φ ∈ apsSquaredDomain h oY c χ hχ (Ici 0)) :
    Tendsto (fun r => ∫ x in K, fibrePair4 WM g φ x
        (neckWeight c ψ x • cylKernel4 WY WM h oY c c.symm r x x' (formVec4 WM B x'))
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) (𝓝[>] 0)
      (𝓝 (ψ u' * fibrePair4 WM g φ x' (formVec4 WM B x'))) := by
  have hAPSc : ∀ i, 0 ≤ evenSigEigenvalue h oY i → u' = 0 →
      collarCoef h oY (collarPullT c χ hχ φ) (evenModeTuple (evenSigForm h oY i)) 0 = 0 ∧
      collarCoef h oY (collarPullT c χ hχ φ)
        (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))) 0 = 0 := by
    intro i hi _
    exact ⟨collarCoef_eq_zero_of_mem_apsSquaredDomain h oY oY hc hχV hφ hAPS _ _
      (isBEigen_evenModeTuple h oY ((evenSigEigenvalue_spec h oY).2.1 i)) hi,
      collarCoef_eq_zero_of_mem_apsSquaredDomain h oY oY hc hχV hφ hAPS _ _
        (isBEigen_oddModeTuple h oY ((evenSigEigenvalue_spec h oY).2.1 i)) hi⟩
  have hlim := tendsto_setIntegral_cylColumn_of_plus WY WM hc hχV W hWV hWs hR
    hAW hχA hwS hwV hK hAK hKs hψ hψ0 hψε hφ hu' hx' (formVec4 WM B x') hAPSc
  have hpS : ((y',-u') : Y × ℝ) ∈ c.source := by
    rw [← hx']
    exact c.toPartialEquiv.map_target hxT
  have hcx : c (y',-u') = x' := by
    rw [← hx']
    exact c.toPartialEquiv.right_inv hxT
  have hs := hasSum_collarCoef_formVec4 h oY oY WY WM (hχ := hχ) hc hχV hφ hB hpS hpV hχ1
  rw [hcx] at hs
  convert hlim using 1
  congr 1
  rw [← (hs.mul_left (ψ u')).tsum_eq]
  apply tsum_congr
  intro i
  ring
end DeltaValue
end IndexTheory.Collar
