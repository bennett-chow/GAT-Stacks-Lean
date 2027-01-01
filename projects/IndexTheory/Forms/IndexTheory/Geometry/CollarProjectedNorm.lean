import IndexTheory.Geometry.CollarProjectedSymmetry
import IndexTheory.Analysis.PairingAdjointNorm

/-! # Transposed norm comparison for projected collar kernels -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory.Collar
open SpectralEta
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data Euclidean4 M)
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M} {o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4}
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Euclidean4) (Y × ℝ) M ∞}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}
private local instance (n k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).finiteDimensional_of_finite
private local instance (n : ℕ) : FiniteDimensional ℝ (Whitney.FormFibre4 n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)))

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M] in
private theorem weighted_point_in_window {R ε : ℝ} {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ : ℝ → ℝ} (hψ0 : ∀ u, R / 2 < u → ψ u = 0) (hψε : ∀ u, u < -ε → ψ u = 0)
    {x : M} (hx : x ∈ K) (hw : neckWeight c ψ x ≠ 0) :
    c.symm x ∈ c.source ∧ c (c.symm x) = x ∧
      -R / 2 ≤ (c.symm x).2 ∧ (c.symm x).2 ≤ ε ∧ (c.symm x).2 ≤ 0 := by
  have ht : x ∈ c.target := by
    by_contra hn
    exact hw (by simp only [neckWeight, hn, ↓reduceIte])
  have hw' : ψ (-(c.symm x).2) ≠ 0 := by
    simpa only [neckWeight, ht, ↓reduceIte] using hw
  have hp := c.toPartialEquiv.map_target ht
  have hcp : c (c.symm x) = x := c.toPartialEquiv.right_inv ht
  have h1 : -R / 2 ≤ (c.symm x).2 := by
    by_contra hn
    exact hw' (hψ0 _ (by linarith))
  have h2 : (c.symm x).2 ≤ ε := by
    by_contra hn
    exact hw' (hψε _ (by linarith))
  exact ⟨hp, hcp, h1, h2, hKs _ hp (by rw [hcp]; exact hx) h1 h2⟩

include hχ in
/-- On a compact domain, the weighted projected plus collar kernel and its
transposed-cutoff kernel have uniformly comparable norms. -/
theorem exists_norm_weighted_cylKernel4_proj_le_swap
    (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    (hχ1 : ∀ p ∈ (univ : Set Y) ×ˢ Icc (-R / 2) 0, χ p = 1)
    {K : Set M} (hK : IsCompact K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hϕ : ContDiff ℝ ∞ ϕ)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x ∈ K, ∀ y ∈ K,
      ‖(neckWeight c ψ x * neckWeight c ϕ y) •
        (cylKernel4 WY WM h oY c c.symm t x y).comp (A4Geom.projPlusW WM g o y)‖ ≤
      C * ‖(neckWeight c ϕ y * neckWeight c ψ x) •
        (cylKernel4 WY WM h oY c c.symm t y x).comp (A4Geom.projPlusW WM g o x)‖ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨C, hC, hbound⟩ := (posPairing_augPair WM g
    (continuous_subtype_val : Continuous (fun x : K => (x : M)))).exists_norm_le_of_dual
  refine ⟨C, hC, fun t ht ht1 x hx y hy => ?_⟩
  apply hbound ⟨x,hx⟩ ⟨y,hy⟩
  intro a b
  change augPair WM g x a ((neckWeight c ψ x * neckWeight c ϕ y) •
      cylKernel4 WY WM h oY c c.symm t x y (A4Geom.projPlusW WM g o y b)) =
    augPair WM g y ((neckWeight c ϕ y * neckWeight c ψ x) •
      cylKernel4 WY WM h oY c c.symm t y x (A4Geom.projPlusW WM g o x a)) b
  by_cases hψx : neckWeight c ψ x = 0
  · simp only [hψx, zero_mul, mul_zero, zero_smul, map_zero, _root_.zero_apply]
  by_cases hϕy : neckWeight c ϕ y = 0
  · simp only [hϕy, zero_mul, mul_zero, zero_smul, map_zero, _root_.zero_apply]
  obtain ⟨hxS,hcx,hxR,hxε,hx0⟩ := weighted_point_in_window hKs hψ0 hψε hx hψx
  obtain ⟨hyS,hcy,hyR,hyε,hy0⟩ := weighted_point_in_window hKs hϕ0 hϕε hy hϕy
  have hs := augPair_cylKernel4_proj_symm WY WM (hχ := hχ) hc hχV hwS hwV
    hψ hψ0 hψε hϕ hϕ0 hϕε ht ht1 hxS (hwV ⟨mem_univ _,hxR,hxε⟩)
    (hχ1 _ ⟨mem_univ _,hxR,hx0⟩) hyS (hwV ⟨mem_univ _,hyR,hyε⟩)
    (hχ1 _ ⟨mem_univ _,hyR,hy0⟩) hx0 hy0 a b
  simp only [Prod.mk.eta] at hs
  erw [hcx, hcy] at hs
  exact hs.trans (augPair_symm WM g y b _)

include hχ in
/-- On a compact domain, the weighted projected minus collar kernel and its
transposed-cutoff kernel have uniformly comparable norms. -/
theorem exists_norm_weighted_cylKernel4Minus_proj_le_swap
    (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    (hχ1 : ∀ p ∈ (univ : Set Y) ×ˢ Icc (-R / 2) 0, χ p = 1)
    {K : Set M} (hK : IsCompact K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hϕ : ContDiff ℝ ∞ ϕ)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x ∈ K, ∀ y ∈ K,
      ‖(neckWeight c ψ x * neckWeight c ϕ y) •
        (cylKernel4Minus WY WM h oY c c.symm t x y).comp (A4Geom.projMinusW WM g o y)‖ ≤
      C * ‖(neckWeight c ϕ y * neckWeight c ψ x) •
        (cylKernel4Minus WY WM h oY c c.symm t y x).comp (A4Geom.projMinusW WM g o x)‖ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨C, hC, hbound⟩ := (posPairing_augPair WM g
    (continuous_subtype_val : Continuous (fun x : K => (x : M)))).exists_norm_le_of_dual
  refine ⟨C, hC, fun t ht ht1 x hx y hy => ?_⟩
  apply hbound ⟨x,hx⟩ ⟨y,hy⟩
  intro a b
  change augPair WM g x a ((neckWeight c ψ x * neckWeight c ϕ y) •
      cylKernel4Minus WY WM h oY c c.symm t x y (A4Geom.projMinusW WM g o y b)) =
    augPair WM g y ((neckWeight c ϕ y * neckWeight c ψ x) •
      cylKernel4Minus WY WM h oY c c.symm t y x (A4Geom.projMinusW WM g o x a)) b
  by_cases hψx : neckWeight c ψ x = 0
  · simp only [hψx, zero_mul, mul_zero, zero_smul, map_zero, _root_.zero_apply]
  by_cases hϕy : neckWeight c ϕ y = 0
  · simp only [hϕy, zero_mul, mul_zero, zero_smul, map_zero, _root_.zero_apply]
  obtain ⟨hxS,hcx,hxR,hxε,hx0⟩ := weighted_point_in_window hKs hψ0 hψε hx hψx
  obtain ⟨hyS,hcy,hyR,hyε,hy0⟩ := weighted_point_in_window hKs hϕ0 hϕε hy hϕy
  have hs := augPair_cylKernel4Minus_proj_symm WY WM (hχ := hχ) hc hχV hwS hwV
    hψ hψ0 hψε hϕ hϕ0 hϕε ht ht1 hxS (hwV ⟨mem_univ _,hxR,hxε⟩)
    (hχ1 _ ⟨mem_univ _,hxR,hx0⟩) hyS (hwV ⟨mem_univ _,hyR,hyε⟩)
    (hχ1 _ ⟨mem_univ _,hyR,hy0⟩) hx0 hy0 a b
  simp only [Prod.mk.eta] at hs
  erw [hcx, hcy] at hs
  exact hs.trans (augPair_symm WM g y b _)

end IndexTheory.Collar
