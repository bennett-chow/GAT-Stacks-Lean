import IndexTheory.Geometry.CollarDeltaLimitWeightedProjected
import IndexTheory.Geometry.CollarHeatKernels
import IndexTheory.Geometry.WhitneyKernelPairing

/-! # Weighted projected collar initial limits on the whole compact domain -/
noncomputable section
open Set MeasureTheory Bundle Manifold DifferentialGeometry TopologicalSpace Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators BoundedContinuousFunction
namespace IndexTheory.Collar
section ActualInitial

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


local notation "volM" => riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g

/-- The actual plus APS graph tests have the required weighted initial
limit against the projected collar parametrix. -/
theorem tendsto_colPair_collarKernelPlus (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V)
    (hWs : (W : Set (Y × ℝ)) ⊆ c.source) {R ε : ℝ} (hR : 0 < R)
    (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W) (hχA : ∀ p ∈ (univ : Set Y) ×ˢ Ioc (-R) 0, χ p = 1)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    (K : Set M) [CompactSpace K] (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    (hψϕ : ∀ u, ϕ u ≠ 0 → ψ u = 1)
    {p : (K →ᵇ Whitney.FormFibre4 WM.n) × (K →ᵇ Whitney.FormFibre4 WM.n)}
    (hp : p ∈ apsPlusCore WM K g o h oY c χ hχ) (y : K) (b : Whitney.FormFibre4 WM.n) :
    Tendsto (fun r => Volterra.colPair (Measure.comap (Subtype.val : K → M) volM)
      (fun x : K => augPair WM g x)
      (B08.collarKernel WM c (cylKernel4 WY WM h oY c c.symm)
        (A4Geom.projPlusW WM g o) ψ ϕ K) p.1 r y b) (𝓝[>] 0)
      (𝓝 (neckWeight c ϕ y * augPair WM g y b (p.1 y))) := by
  obtain ⟨Φ, ⟨hΦ,hAPS⟩, rfl⟩ := hp
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have H := tendsto_setIntegral_weighted_cylColumnPlus_proj WY WM hc hχV W hWV hWs
    hR hAW hχA hwS hwV hK hAK hKs hψ hψ0 hψε hϕ0 hϕε hψϕ hΦ hAPS y.property b
  let Q := fun r (x z : M) => (neckWeight c ψ x * neckWeight c ϕ z) •
    (cylKernel4 WY WM h oY c c.symm r x z).comp (A4Geom.projPlusW WM g o z)
  change Tendsto (fun r => Volterra.colPair _ _
    (fun r (x z : K) => Q r x z) (WM.formRestriction4 K Φ) r y b)
    (𝓝[>] 0) (𝓝 (neckWeight c ϕ y * augPair WM g y b (formVec4 WM Φ y)))
  simp_rw [colPair_formRestriction4, augPair_formVec4]
  exact H

/-- The actual minus APS graph tests have the required weighted initial
limit against the projected collar parametrix. -/
theorem tendsto_colPair_collarKernelMinus (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V)
    (hWs : (W : Set (Y × ℝ)) ⊆ c.source) {R ε : ℝ} (hR : 0 < R)
    (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W) (hχA : ∀ p ∈ (univ : Set Y) ×ˢ Ioc (-R) 0, χ p = 1)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    (K : Set M) [CompactSpace K] (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    (hψϕ : ∀ u, ϕ u ≠ 0 → ψ u = 1)
    {p : (K →ᵇ Whitney.FormFibre4 WM.n) × (K →ᵇ Whitney.FormFibre4 WM.n)}
    (hp : p ∈ apsMinusCore WM K g o h oY c χ hχ) (y : K) (b : Whitney.FormFibre4 WM.n) :
    Tendsto (fun r => Volterra.colPair (Measure.comap (Subtype.val : K → M) volM)
      (fun x : K => augPair WM g x)
      (B08.collarKernel WM c (cylKernel4Minus WY WM h oY c c.symm)
        (A4Geom.projMinusW WM g o) ψ ϕ K) p.1 r y b) (𝓝[>] 0)
      (𝓝 (neckWeight c ϕ y * augPair WM g y b (p.1 y))) := by
  obtain ⟨Φ, ⟨hΦ,hAPS⟩, rfl⟩ := hp
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have H := tendsto_setIntegral_weighted_cylColumnMinus_proj WY WM hc hχV W hWV hWs
    hR hAW hχA hwS hwV hK hAK hKs hψ hψ0 hψε hϕ0 hϕε hψϕ hΦ hAPS y.property b
  let Q := fun r (x z : M) => (neckWeight c ψ x * neckWeight c ϕ z) •
    (cylKernel4Minus WY WM h oY c c.symm r x z).comp (A4Geom.projMinusW WM g o z)
  change Tendsto (fun r => Volterra.colPair _ _
    (fun r (x z : K) => Q r x z) (WM.formRestriction4 K Φ) r y b)
    (𝓝[>] 0) (𝓝 (neckWeight c ϕ y * augPair WM g y b (formVec4 WM Φ y)))
  simp_rw [colPair_formRestriction4, augPair_formVec4]
  exact H

end ActualInitial
end IndexTheory.Collar
