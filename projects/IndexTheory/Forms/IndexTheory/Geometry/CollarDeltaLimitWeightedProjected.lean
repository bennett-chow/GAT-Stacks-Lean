import IndexTheory.Geometry.CollarDeltaLimitProjected

/-! # Weighted projected collar initial limits on the whole compact domain -/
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


/-- At every point of the compact domain, the weighted projected minus collar piece
has initial value equal to its source cutoff times the actual fibre pairing. -/
theorem tendsto_setIntegral_weighted_cylColumnMinus_proj (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V)
    (hWs : (W : Set (Y × ℝ)) ⊆ c.source) {R ε : ℝ} (hR : 0 < R)
    (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W) (hχA : ∀ p ∈ (univ : Set Y) ×ˢ Ioc (-R) 0, χ p = 1)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {K : Set M} (hK : IsCompact K) (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    (hψϕ : ∀ u, ϕ u ≠ 0 → ψ u = 1)
    {φ : DifferentialForm 𝓘(ℝ, Euclidean4) M 0 × DifferentialForm 𝓘(ℝ, Euclidean4) M 1 ×
      DifferentialForm 𝓘(ℝ, Euclidean4) M 2 × DifferentialForm 𝓘(ℝ, Euclidean4) M 3 ×
      DifferentialForm 𝓘(ℝ, Euclidean4) M 4} (hφ : φ ∈ (signatureComplex4 g o).minus)
    (hAPS : φ ∈ apsSquaredDomain h oY c χ hχ (Iio 0))
    {x' : M} (hxK : x' ∈ K) (b : Whitney.FormFibre4 WM.n) :
    Tendsto (fun r => ∫ x in K, fibrePair4 WM g φ x
        (((neckWeight c ψ x * neckWeight c ϕ x') •
          (cylKernel4Minus WY WM h oY c c.symm r x x').comp (A4Geom.projMinusW WM g o x')) b)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g) (𝓝[>] 0)
      (𝓝 (neckWeight c ϕ x' * fibrePair4 WM g φ x' b)) := by
  by_cases hw : neckWeight c ϕ x' = 0
  · simp only [hw,mul_zero,zero_smul,_root_.zero_apply,map_zero,integral_zero,zero_mul]
    exact tendsto_const_nhds
  have ht : x' ∈ c.target := by
    by_contra hn
    exact hw (by simp only [neckWeight,hn,↓reduceIte])
  have hw' : ϕ (-(c.symm x').2) ≠ 0 := by
    simpa only [neckWeight,ht,↓reduceIte] using hw
  have hp : c.symm x' ∈ c.source := c.toPartialEquiv.map_target ht
  have he : c (c.symm x') = x' := c.toPartialEquiv.right_inv ht
  have h1 : -R / 2 ≤ (c.symm x').2 := by
    by_contra hn
    exact hw' (hϕ0 _ (by linarith))
  have h2 : (c.symm x').2 ≤ ε := by
    by_contra hn
    exact hw' (hϕε _ (by linarith))
  have h3 := hKs _ hp (by rw [he]; exact hxK) h1 h2
  have hσ : c.symm x' = ((c.symm x').1, -(-(c.symm x').2)) := by simp
  have hlim := tendsto_setIntegral_cylColumnMinus_proj WY WM hc hχV W hWV hWs hR
    hAW hχA hwS hwV hK hAK hKs hψ hψ0 hψε hφ (neg_nonneg.mpr h3) hσ ht
    (by simpa only [neg_neg,Prod.mk.eta] using hwV ⟨mem_univ _,h1,h2⟩)
    (by simpa only [neg_neg,Prod.mk.eta] using hχA _ ⟨mem_univ _,by linarith,h3⟩) b hAPS
  rw [hψϕ _ hw',one_mul] at hlim
  convert hlim.const_mul (neckWeight c ϕ x') using 1
  funext r
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [smul_apply,ContinuousLinearMap.comp_apply,map_smul,smul_eq_mul]
  ring

/-- At every point of the compact domain, the weighted projected plus collar piece
has initial value equal to its source cutoff times the actual fibre pairing. -/
theorem tendsto_setIntegral_weighted_cylColumnPlus_proj (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V)
    (hWs : (W : Set (Y × ℝ)) ⊆ c.source) {R ε : ℝ} (hR : 0 < R)
    (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W) (hχA : ∀ p ∈ (univ : Set Y) ×ˢ Ioc (-R) 0, χ p = 1)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {K : Set M} (hK : IsCompact K) (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    (hψϕ : ∀ u, ϕ u ≠ 0 → ψ u = 1)
    {φ : DifferentialForm 𝓘(ℝ, Euclidean4) M 0 × DifferentialForm 𝓘(ℝ, Euclidean4) M 1 ×
      DifferentialForm 𝓘(ℝ, Euclidean4) M 2 × DifferentialForm 𝓘(ℝ, Euclidean4) M 3 ×
      DifferentialForm 𝓘(ℝ, Euclidean4) M 4} (hφ : φ ∈ (signatureComplex4 g o).plus)
    (hAPS : φ ∈ apsSquaredDomain h oY c χ hχ (Ici 0))
    {x' : M} (hxK : x' ∈ K) (b : Whitney.FormFibre4 WM.n) :
    Tendsto (fun r => ∫ x in K, fibrePair4 WM g φ x
        (((neckWeight c ψ x * neckWeight c ϕ x') •
          (cylKernel4 WY WM h oY c c.symm r x x').comp (A4Geom.projPlusW WM g o x')) b)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g) (𝓝[>] 0)
      (𝓝 (neckWeight c ϕ x' * fibrePair4 WM g φ x' b)) := by
  by_cases hw : neckWeight c ϕ x' = 0
  · simp only [hw,mul_zero,zero_smul,_root_.zero_apply,map_zero,integral_zero,zero_mul]
    exact tendsto_const_nhds
  have ht : x' ∈ c.target := by
    by_contra hn
    exact hw (by simp only [neckWeight,hn,↓reduceIte])
  have hw' : ϕ (-(c.symm x').2) ≠ 0 := by
    simpa only [neckWeight,ht,↓reduceIte] using hw
  have hp : c.symm x' ∈ c.source := c.toPartialEquiv.map_target ht
  have he : c (c.symm x') = x' := c.toPartialEquiv.right_inv ht
  have h1 : -R / 2 ≤ (c.symm x').2 := by
    by_contra hn
    exact hw' (hϕ0 _ (by linarith))
  have h2 : (c.symm x').2 ≤ ε := by
    by_contra hn
    exact hw' (hϕε _ (by linarith))
  have h3 := hKs _ hp (by rw [he]; exact hxK) h1 h2
  have hσ : c.symm x' = ((c.symm x').1, -(-(c.symm x').2)) := by simp
  have hlim := tendsto_setIntegral_cylColumnPlus_proj WY WM hc hχV W hWV hWs hR
    hAW hχA hwS hwV hK hAK hKs hψ hψ0 hψε hφ (neg_nonneg.mpr h3) hσ ht
    (by simpa only [neg_neg,Prod.mk.eta] using hwV ⟨mem_univ _,h1,h2⟩)
    (by simpa only [neg_neg,Prod.mk.eta] using hχA _ ⟨mem_univ _,by linarith,h3⟩) b hAPS
  rw [hψϕ _ hw',one_mul] at hlim
  convert hlim.const_mul (neckWeight c ϕ x') using 1
  funext r
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [smul_apply,ContinuousLinearMap.comp_apply,map_smul,smul_eq_mul]
  ring

end DeltaValue
end IndexTheory.Collar
