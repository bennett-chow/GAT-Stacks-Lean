import IndexTheory.Geometry.CollarProjectedSymmetry
import IndexTheory.Geometry.CollarWeightedContinuity

/-! # Weighted collar transposition on the entire compact domain -/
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

include hχ in
/-- The weighted projected plus collar kernel and the kernel with transposed
cutoffs are adjoints for the actual Whitney pairing at every pair of domain points. -/
theorem augPair_weighted_cylKernel4_proj_symm
    (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    (hχ1 : ∀ p ∈ (univ : Set Y) ×ˢ Icc (-R / 2) 0, χ p = 1)
    {K : Set M} (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hϕ : ContDiff ℝ ∞ ϕ)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {x y : M} (hx : x ∈ K) (hy : y ∈ K)
    (a b : Whitney.FormFibre4 WM.n) :
    augPair WM g x a (((neckWeight c ψ x * neckWeight c ϕ y) •
      (cylKernel4 WY WM h oY c c.symm t x y).comp (A4Geom.projPlusW WM g o y)) b) =
    augPair WM g y (((neckWeight c ϕ y * neckWeight c ψ x) •
      (cylKernel4 WY WM h oY c c.symm t y x).comp (A4Geom.projPlusW WM g o x)) a) b := by
  by_cases hψx : neckWeight c ψ x = 0
  · simp only [hψx,zero_mul,mul_zero,zero_smul,_root_.zero_apply,map_zero]
  by_cases hϕy : neckWeight c ϕ y = 0
  · simp only [hϕy,zero_mul,mul_zero,zero_smul,_root_.zero_apply,map_zero]
  have hxw : x ∈ c '' ((univ : Set Y) ×ˢ Icc (-R / 2) ε) :=
    Classical.byContradiction fun hn => hψx (neckWeight_eq_zero_of_not_mem c hψ0 hψε hn)
  have hyw : y ∈ c '' ((univ : Set Y) ×ˢ Icc (-R / 2) ε) :=
    Classical.byContradiction fun hn => hϕy (neckWeight_eq_zero_of_not_mem c hϕ0 hϕε hn)
  obtain ⟨p,hp,rfl⟩ := hxw
  obtain ⟨q,hq,rfl⟩ := hyw
  have hp0 := hKs p (hwS hp) hx hp.2.1 hp.2.2
  have hq0 := hKs q (hwS hq) hy hq.2.1 hq.2.2
  have hs := augPair_cylKernel4_proj_symm WY WM (hχ := hχ) hc hχV hwS hwV
    hψ hψ0 hψε hϕ hϕ0 hϕε ht ht1 (hwS hp) (hwV hp)
    (hχ1 p ⟨hp.1,hp.2.1,hp0⟩) (hwS hq) (hwV hq) (hχ1 q ⟨hq.1,hq.2.1,hq0⟩) hp0 hq0 a b
  simp only [Prod.mk.eta] at hs
  exact hs.trans (augPair_symm WM g (c q) b _)

include hχ in
/-- The weighted projected minus collar kernel and the kernel with transposed
cutoffs are adjoints for the actual Whitney pairing at every pair of domain points. -/
theorem augPair_weighted_cylKernel4Minus_proj_symm
    (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    (hχ1 : ∀ p ∈ (univ : Set Y) ×ˢ Icc (-R / 2) 0, χ p = 1)
    {K : Set M} (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hϕ : ContDiff ℝ ∞ ϕ)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {x y : M} (hx : x ∈ K) (hy : y ∈ K)
    (a b : Whitney.FormFibre4 WM.n) :
    augPair WM g x a (((neckWeight c ψ x * neckWeight c ϕ y) •
      (cylKernel4Minus WY WM h oY c c.symm t x y).comp (A4Geom.projMinusW WM g o y)) b) =
    augPair WM g y (((neckWeight c ϕ y * neckWeight c ψ x) •
      (cylKernel4Minus WY WM h oY c c.symm t y x).comp (A4Geom.projMinusW WM g o x)) a) b := by
  by_cases hψx : neckWeight c ψ x = 0
  · simp only [hψx,zero_mul,mul_zero,zero_smul,_root_.zero_apply,map_zero]
  by_cases hϕy : neckWeight c ϕ y = 0
  · simp only [hϕy,zero_mul,mul_zero,zero_smul,_root_.zero_apply,map_zero]
  have hxw : x ∈ c '' ((univ : Set Y) ×ˢ Icc (-R / 2) ε) :=
    Classical.byContradiction fun hn => hψx (neckWeight_eq_zero_of_not_mem c hψ0 hψε hn)
  have hyw : y ∈ c '' ((univ : Set Y) ×ˢ Icc (-R / 2) ε) :=
    Classical.byContradiction fun hn => hϕy (neckWeight_eq_zero_of_not_mem c hϕ0 hϕε hn)
  obtain ⟨p,hp,rfl⟩ := hxw
  obtain ⟨q,hq,rfl⟩ := hyw
  have hp0 := hKs p (hwS hp) hx hp.2.1 hp.2.2
  have hq0 := hKs q (hwS hq) hy hq.2.1 hq.2.2
  have hs := augPair_cylKernel4Minus_proj_symm WY WM (hχ := hχ) hc hχV hwS hwV
    hψ hψ0 hψε hϕ hϕ0 hϕε ht ht1 (hwS hp) (hwV hp)
    (hχ1 p ⟨hp.1,hp.2.1,hp0⟩) (hwS hq) (hwV hq) (hχ1 q ⟨hq.1,hq.2.1,hq0⟩) hp0 hq0 a b
  simp only [Prod.mk.eta] at hs
  exact hs.trans (augPair_symm WM g (c q) b _)

end IndexTheory.Collar
