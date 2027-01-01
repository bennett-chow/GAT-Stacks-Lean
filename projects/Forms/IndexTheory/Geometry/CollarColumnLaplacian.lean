import IndexTheory.Geometry.CollarColumnHeat
import IndexTheory.Geometry.CollarColumnHeatMinus
import IndexTheory.Geometry.CollarKernelTimeContinuity
import IndexTheory.Geometry.CollarKernelTimeMinus
import IndexTheory.Geometry.CollarCylinderH4Weighted

/-! # Actual squared Dirac values of collar heat columns -/
noncomputable section
open Set MeasureTheory Bundle Manifold DifferentialGeometry TopologicalSpace Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

namespace Collar

section ColumnStrongHeat

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EM) M} {o : ManifoldOrientation 𝓘(ℝ, EM) M 4}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}

variable (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)

include hχ in
/-- The actual squared Dirac column is the negative time derivative minus the cutoff commutator. -/
theorem formVec4_dirac_dirac_cylColumn_eq (hc : IsometricNeckOn c h oY g o V)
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
    {y' : Y} {u' : ℝ} (hu' : 0 ≤ u') {x' : M} (hx' : c.symm x' = (y', -u'))
    (b : Whitney.FormFibre4 WM.n) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) {x : M} (hx : x ∈ K) :
    formVec4 WM ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac (neckPushT c
        (modeSeriesPlus h oY (modeData_cylEven WY h oY hψ ht u' y'
            (extrEven WY WM c (y', -u') b)) +
          modeSeriesPlus h oY (modeData_cylOdd WY h oY hψ ht u' y'
            (extrOdd WY WM c (y', -u') b)))))) x =
      -(neckWeight c ψ x • cylKernel4Dt WY WM h oY c c.symm t x x' b) -
        (neckWeight c (deriv (deriv ψ)) x • cylKernel4 WY WM h oY c c.symm t x x' b +
          neckWeight c (fun u => 2 * deriv ψ u) x • cylKernel4Du WY WM h oY c c.symm t x x' b) := by
  have hd : HasDerivAt (fun τ => neckWeight c ψ x • cylKernel4 WY WM h oY c c.symm τ x x' b)
      (neckWeight c ψ x • cylKernel4Dt WY WM h oY c c.symm t x x' b) t := by
    by_cases hz : neckWeight c ψ x = 0
    · simpa only [hz,zero_smul] using hasDerivAt_const t (0 : Whitney.FormFibre4 WM.n)
    obtain ⟨y,u,hu,he⟩ := exists_cylPoint_of_neckWeight_ne_zero hKs hψ0 hψε hx hz
    have hx0 : (c.symm x).2 ≤ 0 := by rw [he]; simpa using neg_nonpos.mpr hu
    have hx'0 : (c.symm x').2 ≤ 0 := by rw [hx']; simpa using neg_nonpos.mpr hu'
    have hk := (hasDerivAt_cylKernel4_time WY WM h oY c c.symm ht ht1 x x' hx0 hx'0).clm_apply
      (hasDerivAt_const t b)
    simp only [map_zero,add_zero] at hk
    exact hk.const_smul (neckWeight c ψ x)
  have hs := hasDerivAt_formVec4_cylColumn_strong WY WM (hχ := hχ) hc hχV W hWV hWs
    hU hUS hχU hR hAU hAW hwS hwV hK hAK hKs hψ hψ0 hψε hψ1 hu' hx' b ht ht1 hx
  have hd' := hd.congr_of_eventuallyEq (f₁ := fun τ => if hτ : 0 < τ then
      formVec4 WM (neckPushT c
        (modeSeriesPlus h oY (modeData_cylEven WY h oY hψ hτ u' y'
            (extrEven WY WM c (y', -u') b)) +
          modeSeriesPlus h oY (modeData_cylOdd WY h oY hψ hτ u' y'
            (extrOdd WY WM c (y', -u') b)))) x else 0) (by
    filter_upwards [Ioo_mem_nhds ht ht1] with τ hτ
    simp only [hτ.1,↓reduceDIte]
    exact formVec4_cylColumn WY WM h oY g o c hc hwS hwV hKs hψ hψ0 hψε
      hτ.1 hτ.2.le hu' hx' b hx)
  have he := hs.unique hd'
  calc _ = -(-formVec4 WM ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac (neckPushT c
        (modeSeriesPlus h oY (modeData_cylEven WY h oY hψ ht u' y'
            (extrEven WY WM c (y', -u') b)) +
          modeSeriesPlus h oY (modeData_cylOdd WY h oY hψ ht u' y'
            (extrOdd WY WM c (y', -u') b)))))) x -
        (neckWeight c (deriv (deriv ψ)) x • cylKernel4 WY WM h oY c c.symm t x x' b +
          neckWeight c (fun u => 2 * deriv ψ u) x • cylKernel4Du WY WM h oY c c.symm t x x' b)) -
        (neckWeight c (deriv (deriv ψ)) x • cylKernel4 WY WM h oY c c.symm t x x' b +
          neckWeight c (fun u => 2 * deriv ψ u) x • cylKernel4Du WY WM h oY c c.symm t x x' b) := by abel
    _ = _ := by rw [he]

include hχ in
/-- The actual squared Dirac column is the negative time derivative minus the cutoff commutator. -/
theorem formVec4_dirac_dirac_cylColumnMinus_eq (hc : IsometricNeckOn c h oY g o V)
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
    {y' : Y} {u' : ℝ} (hu' : 0 ≤ u') {x' : M} (hx' : c.symm x' = (y', -u'))
    (b : Whitney.FormFibre4 WM.n) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) {x : M} (hx : x ∈ K) :
    formVec4 WM ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac (neckPushT c
        (modeSeriesPlus h oY.opposite (modeData_cylEvenAdj WY h oY hψ ht u' y'
            (extrEven WY WM c (y', -u') b)) +
          modeSeriesPlus h oY.opposite (modeData_cylOddAdj WY h oY hψ ht u' y'
            (extrOdd WY WM c (y', -u') b)))))) x =
      -(neckWeight c ψ x • cylKernel4MinusDt WY WM h oY c c.symm t x x' b) -
        (neckWeight c (deriv (deriv ψ)) x • cylKernel4Minus WY WM h oY c c.symm t x x' b +
          neckWeight c (fun u => 2 * deriv ψ u) x • cylKernel4MinusDu WY WM h oY c c.symm t x x' b) := by
  have hd : HasDerivAt (fun τ => neckWeight c ψ x • cylKernel4Minus WY WM h oY c c.symm τ x x' b)
      (neckWeight c ψ x • cylKernel4MinusDt WY WM h oY c c.symm t x x' b) t := by
    by_cases hz : neckWeight c ψ x = 0
    · simpa only [hz,zero_smul] using hasDerivAt_const t (0 : Whitney.FormFibre4 WM.n)
    obtain ⟨y,u,hu,he⟩ := exists_cylPoint_of_neckWeight_ne_zero hKs hψ0 hψε hx hz
    have hx0 : (c.symm x).2 ≤ 0 := by rw [he]; simpa using neg_nonpos.mpr hu
    have hx'0 : (c.symm x').2 ≤ 0 := by rw [hx']; simpa using neg_nonpos.mpr hu'
    have hk := (hasDerivAt_cylKernel4Minus_time WY WM h oY c c.symm ht ht1 x x' hx0 hx'0).clm_apply
      (hasDerivAt_const t b)
    simp only [map_zero,add_zero] at hk
    exact hk.const_smul (neckWeight c ψ x)
  have hs := hasDerivAt_formVec4_cylColumnMinus_strong WY WM (hχ := hχ) hc hχV W hWV hWs
    hU hUS hχU hR hAU hAW hwS hwV hK hAK hKs hψ hψ0 hψε hψ1 hu' hx' b ht ht1 hx
  have hd' := hd.congr_of_eventuallyEq (f₁ := fun τ => if hτ : 0 < τ then
      formVec4 WM (neckPushT c
        (modeSeriesPlus h oY.opposite (modeData_cylEvenAdj WY h oY hψ hτ u' y'
            (extrEven WY WM c (y', -u') b)) +
          modeSeriesPlus h oY.opposite (modeData_cylOddAdj WY h oY hψ hτ u' y'
            (extrOdd WY WM c (y', -u') b)))) x else 0) (by
    filter_upwards [Ioo_mem_nhds ht ht1] with τ hτ
    simp only [hτ.1,↓reduceDIte]
    exact formVec4_cylColumnMinus WY WM h oY g o.opposite c hc.opposite hwS hwV hKs hψ hψ0 hψε
      hτ.1 hτ.2.le hu' hx' b hx)
  have he := hs.unique hd'
  calc _ = -(-formVec4 WM ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac (neckPushT c
        (modeSeriesPlus h oY.opposite (modeData_cylEvenAdj WY h oY hψ ht u' y'
            (extrEven WY WM c (y', -u') b)) +
          modeSeriesPlus h oY.opposite (modeData_cylOddAdj WY h oY hψ ht u' y'
            (extrOdd WY WM c (y', -u') b)))))) x -
        (neckWeight c (deriv (deriv ψ)) x • cylKernel4Minus WY WM h oY c c.symm t x x' b +
          neckWeight c (fun u => 2 * deriv ψ u) x • cylKernel4MinusDu WY WM h oY c c.symm t x x' b)) -
        (neckWeight c (deriv (deriv ψ)) x • cylKernel4Minus WY WM h oY c c.symm t x x' b +
          neckWeight c (fun u => 2 * deriv ψ u) x • cylKernel4MinusDu WY WM h oY c c.symm t x x' b) := by abel
    _ = _ := by rw [he]

end ColumnStrongHeat
end Collar
end IndexTheory
