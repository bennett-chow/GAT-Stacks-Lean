import IndexTheory.Geometry.CollarKernelPairingSymmetry
import IndexTheory.Geometry.CollarColumnRealization
import IndexTheory.Geometry.WhitneyChiralRealization
import IndexTheory.Geometry.WhitneyAugmentedPairing

/-! # Paired symmetry of projected collar kernels -/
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
local notation "FormsM" => DifferentialForm 𝓘(ℝ, Euclidean4) M 0 × DifferentialForm 𝓘(ℝ, Euclidean4) M 1 ×
  DifferentialForm 𝓘(ℝ, Euclidean4) M 2 × DifferentialForm 𝓘(ℝ, Euclidean4) M 3 × DifferentialForm 𝓘(ℝ, Euclidean4) M 4

omit [T2Space M] in
private theorem augPair_test_plus {Γ H : FormsM}
    (hΓ : Γ ∈ (signatureComplex4 g o).plus) (x : M) (a : Whitney.FormFibre4 WM.n)
    (hH : formVec4 WM H x = A4Geom.projPlusW WM g o x a) :
    augPair WM g x a (formVec4 WM Γ x) = fibrePair4 WM g H x (formVec4 WM Γ x) := by
  calc augPair WM g x a (formVec4 WM Γ x) = fibrePair4 WM g Γ x a := augPair_formVec4 WM g x a Γ
    _ = fibrePair4 WM g Γ x (A4Geom.projPlusW WM g o x a) := (fibrePair4_projPlusW WM g o hΓ x a).symm
    _ = augPair WM g x (A4Geom.projPlusW WM g o x a) (formVec4 WM Γ x) :=
      (augPair_formVec4 WM g x _ Γ).symm
    _ = augPair WM g x (formVec4 WM Γ x) (formVec4 WM H x) := by
      rw [← hH, augPair_symm]
    _ = fibrePair4 WM g H x (formVec4 WM Γ x) := augPair_formVec4 WM g x _ H

include hχ in
/-- The projected plus collar kernel is symmetric for the actual positive Whitney pairing. -/
theorem augPair_cylKernel4_proj_symm (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V)
    {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hϕ : ContDiff ℝ ∞ ϕ)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {y y' : Y} {s s' : ℝ} (hpS : ((y,s) : Y × ℝ) ∈ c.source)
    (hpV : ((y,s) : Y × ℝ) ∈ V) (hχ1 : χ (y,s) = 1)
    (hpS' : ((y',s') : Y × ℝ) ∈ c.source) (hpV' : ((y',s') : Y × ℝ) ∈ V)
    (hχ1' : χ (y',s') = 1) (hs : s ≤ 0) (hs' : s' ≤ 0)
    (a b : Whitney.FormFibre4 WM.n) :
    augPair WM g (c (y,s)) a
      ((neckWeight c ψ (c (y,s)) * neckWeight c ϕ (c (y',s'))) •
        cylKernel4 WY WM h oY c c.symm t (c (y,s)) (c (y',s')) (A4Geom.projPlusW WM g o (c (y',s')) b)) =
    augPair WM g (c (y',s')) b
      ((neckWeight c ϕ (c (y',s')) * neckWeight c ψ (c (y,s))) •
        cylKernel4 WY WM h oY c c.symm t (c (y',s')) (c (y,s)) (A4Geom.projPlusW WM g o (c (y,s)) a)) := by
  obtain ⟨H, hH, hHx⟩ := exists_formVec4_projPlusW WM g o a
  obtain ⟨B, hB, hBx⟩ := exists_formVec4_projPlusW WM g o b
  have hKs : ∀ {y : Y} {s : ℝ}, ((y,s) : Y × ℝ) ∈ c.source → s ≤ 0 →
      ∀ p ∈ c.source, c p ∈ ({c (y,s)} : Set M) → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0 := by
    intro y s hpS hs p hp hpK _ _
    have he : p = (y,s) := c.toPartialEquiv.injOn hp hpS (mem_singleton_iff.mp hpK)
    simpa only [he] using hs
  have heL : c.symm (c (y',s')) = (y',-(-s')) := by
    rw [neg_neg]
    exact c.toPartialEquiv.left_inv hpS'
  have heR : c.symm (c (y,s)) = (y,-(-s)) := by
    rw [neg_neg]
    exact c.toPartialEquiv.left_inv hpS
  obtain ⟨Γ, hΓ, hΓx⟩ := exists_formVec4_cylColumn WY WM hc hwS hwV
    (hKs hpS hs) hψ hψ0 hψε ht ht1 (neg_nonneg.mpr hs') heL
    (A4Geom.projPlusW WM g o (c (y',s')) b)
  obtain ⟨Δ, hΔ, hΔy⟩ := exists_formVec4_cylColumn WY WM hc hwS hwV
    (hKs hpS' hs') hϕ hϕ0 hϕε ht ht1 (neg_nonneg.mpr hs) heR
    (A4Geom.projPlusW WM g o (c (y,s)) a)
  have hL := augPair_test_plus WM hΓ (c (y,s)) a (hHx _)
  have hR := augPair_test_plus WM hΔ (c (y',s')) b (hBx _)
  rw [hΓx _ (mem_singleton _)] at hL
  rw [hΔy _ (mem_singleton _)] at hR
  have hsym := fibrePair4_cylKernel4_symm WY WM (hχ := hχ) hc hχV hH hB hwS hwV
    hψ hψ0 hψε hϕ hϕ0 hϕε ht ht1 hpS hpV hχ1 hpS' hpV' hχ1' hs hs'
  rw [hHx, hBx] at hsym
  simp only [map_smul, smul_eq_mul] at hL hR hsym ⊢
  nlinarith [congrArg (fun z : ℝ => neckWeight c ϕ (c (y',s')) * z) hL,
    congrArg (fun z : ℝ => neckWeight c ψ (c (y,s)) * z) hR]

omit [T2Space M] in
private theorem augPair_test_minus {Γ H : FormsM}
    (hΓ : Γ ∈ (signatureComplex4 g o).minus) (x : M) (a : Whitney.FormFibre4 WM.n)
    (hH : formVec4 WM H x = A4Geom.projMinusW WM g o x a) :
    augPair WM g x a (formVec4 WM Γ x) = fibrePair4 WM g H x (formVec4 WM Γ x) := by
  calc augPair WM g x a (formVec4 WM Γ x) = fibrePair4 WM g Γ x a := augPair_formVec4 WM g x a Γ
    _ = fibrePair4 WM g Γ x (A4Geom.projMinusW WM g o x a) := (fibrePair4_projMinusW WM g o hΓ x a).symm
    _ = augPair WM g x (A4Geom.projMinusW WM g o x a) (formVec4 WM Γ x) :=
      (augPair_formVec4 WM g x _ Γ).symm
    _ = augPair WM g x (formVec4 WM Γ x) (formVec4 WM H x) := by
      rw [← hH, augPair_symm]
    _ = fibrePair4 WM g H x (formVec4 WM Γ x) := augPair_formVec4 WM g x _ H

include hχ in
/-- The projected minus collar kernel is symmetric for the actual positive Whitney pairing. -/
theorem augPair_cylKernel4Minus_proj_symm (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V)
    {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hϕ : ContDiff ℝ ∞ ϕ)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {y y' : Y} {s s' : ℝ} (hpS : ((y,s) : Y × ℝ) ∈ c.source)
    (hpV : ((y,s) : Y × ℝ) ∈ V) (hχ1 : χ (y,s) = 1)
    (hpS' : ((y',s') : Y × ℝ) ∈ c.source) (hpV' : ((y',s') : Y × ℝ) ∈ V)
    (hχ1' : χ (y',s') = 1) (hs : s ≤ 0) (hs' : s' ≤ 0)
    (a b : Whitney.FormFibre4 WM.n) :
    augPair WM g (c (y,s)) a
      ((neckWeight c ψ (c (y,s)) * neckWeight c ϕ (c (y',s'))) •
        cylKernel4Minus WY WM h oY c c.symm t (c (y,s)) (c (y',s')) (A4Geom.projMinusW WM g o (c (y',s')) b)) =
    augPair WM g (c (y',s')) b
      ((neckWeight c ϕ (c (y',s')) * neckWeight c ψ (c (y,s))) •
        cylKernel4Minus WY WM h oY c c.symm t (c (y',s')) (c (y,s)) (A4Geom.projMinusW WM g o (c (y,s)) a)) := by
  obtain ⟨H, hH, hHx⟩ := exists_formVec4_projMinusW WM g o a
  obtain ⟨B, hB, hBx⟩ := exists_formVec4_projMinusW WM g o b
  have hKs : ∀ {y : Y} {s : ℝ}, ((y,s) : Y × ℝ) ∈ c.source → s ≤ 0 →
      ∀ p ∈ c.source, c p ∈ ({c (y,s)} : Set M) → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0 := by
    intro y s hpS hs p hp hpK _ _
    have he : p = (y,s) := c.toPartialEquiv.injOn hp hpS (mem_singleton_iff.mp hpK)
    simpa only [he] using hs
  have heL : c.symm (c (y',s')) = (y',-(-s')) := by
    rw [neg_neg]
    exact c.toPartialEquiv.left_inv hpS'
  have heR : c.symm (c (y,s)) = (y,-(-s)) := by
    rw [neg_neg]
    exact c.toPartialEquiv.left_inv hpS
  obtain ⟨Γ, hΓ, hΓx⟩ := exists_formVec4_cylColumnMinus WY WM hc hwS hwV
    (hKs hpS hs) hψ hψ0 hψε ht ht1 (neg_nonneg.mpr hs') heL
    (A4Geom.projMinusW WM g o (c (y',s')) b)
  obtain ⟨Δ, hΔ, hΔy⟩ := exists_formVec4_cylColumnMinus WY WM hc hwS hwV
    (hKs hpS' hs') hϕ hϕ0 hϕε ht ht1 (neg_nonneg.mpr hs) heR
    (A4Geom.projMinusW WM g o (c (y,s)) a)
  have hL := augPair_test_minus WM hΓ (c (y,s)) a (hHx _)
  have hR := augPair_test_minus WM hΔ (c (y',s')) b (hBx _)
  rw [hΓx _ (mem_singleton _)] at hL
  rw [hΔy _ (mem_singleton _)] at hR
  have hsym := fibrePair4_cylKernel4Minus_symm WY WM (hχ := hχ) hc hχV hH hB hwS hwV
    hψ hψ0 hψε hϕ hϕ0 hϕε ht ht1 hpS hpV hχ1 hpS' hpV' hχ1' hs hs'
  rw [hHx, hBx] at hsym
  simp only [map_smul, smul_eq_mul] at hL hR hsym ⊢
  nlinarith [congrArg (fun z : ℝ => neckWeight c ϕ (c (y',s')) * z) hL,
    congrArg (fun z : ℝ => neckWeight c ψ (c (y,s)) * z) hR]
end IndexTheory.Collar
