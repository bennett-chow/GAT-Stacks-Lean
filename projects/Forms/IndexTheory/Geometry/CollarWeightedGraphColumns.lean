import IndexTheory.Geometry.ProductCollarA4Split
import IndexTheory.Geometry.CollarColumnLaplacian
import IndexTheory.Geometry.CollarColumnAPSCores
import IndexTheory.Geometry.CollarCommutatorD2Column
import IndexTheory.Geometry.CollarAdjCommutatorD2Column

/-! # Weighted projected collar columns in the actual APS graph cores -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry MeasureTheory Filter TopologicalSpace
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory.Collar
open SpectralEta
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data Euclidean4 M)
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M} {o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4}
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Euclidean4) (Y × ℝ) M ∞}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}

open ModeSeries
local notation "FormsM" => DifferentialForm 𝓘(ℝ, Euclidean4) M 0 × DifferentialForm 𝓘(ℝ, Euclidean4) M 1 ×
  DifferentialForm 𝓘(ℝ, Euclidean4) M 2 × DifferentialForm 𝓘(ℝ, Euclidean4) M 3 ×
  DifferentialForm 𝓘(ℝ, Euclidean4) M 4
omit [T2Space M] [SigmaCompactSpace M] in
private theorem formVec4_zero (x : M) : formVec4 WM (0 : FormsM) x = 0 := by
  simp only [formVec4, Prod.fst_zero, Prod.snd_zero,
    DifferentialForm.zero_apply]
  rfl

include hχ in
/-- Every weighted projected plus heat column is represented by a smooth form in the
actual squared APS graph, with its squared Dirac value identified pointwise. -/
theorem exists_weighted_cylColumnPlus_graph
    (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V) (hWs : (W : Set (Y × ℝ)) ⊆ c.source)
    {U : Set (Y × ℝ)} (hU : IsOpen U) (hUS : U ⊆ c.source) (hχU : ∀ p ∈ U, χ p = 1)
    {R ε : ℝ} (hR : 0 < R) (hAU : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ U)
    (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    (K : Set M) [CompactSpace K] (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) {x' : M} (hxK : x' ∈ K)
    (b : Whitney.FormFibre4 WM.n) :
    ∃ Φ : FormsM, squaredSignatureGraph WM K g o Φ ∈ apsPlusCore WM K g o h oY c χ hχ ∧
      ∀ x ∈ K,
        formVec4 WM Φ x = (neckWeight c ψ x * neckWeight c ϕ x') •
          cylKernel4 WY WM h oY c c.symm t x x' (A4Geom.projPlusW WM g o x' b) ∧
        formVec4 WM ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac Φ)) x =
          -((neckWeight c ψ x * neckWeight c ϕ x') •
            cylKernel4Dt WY WM h oY c c.symm t x x' (A4Geom.projPlusW WM g o x' b)) -
          ((neckWeight c (deriv (deriv ψ)) x * neckWeight c ϕ x') •
            cylKernel4 WY WM h oY c c.symm t x x' (A4Geom.projPlusW WM g o x' b) +
          (neckWeight c (fun u => 2 * deriv ψ u) x * neckWeight c ϕ x') •
            cylKernel4Du WY WM h oY c c.symm t x x' (A4Geom.projPlusW WM g o x' b)) := by
  by_cases hw : neckWeight c ϕ x' = 0
  · refine ⟨0,by rw [map_zero]; exact (apsPlusCore WM K g o h oY c χ hχ).zero_mem,?_⟩
    intro x hx
    simp only [hw,mul_zero,zero_smul,map_zero,formVec4_zero,zero_add,neg_zero,sub_zero]
    trivial
  obtain ⟨y',u',hu',hx'⟩ := exists_cylPoint_of_neckWeight_ne_zero hKs hϕ0 hϕε hxK hw
  let b' := neckWeight c ϕ x' • A4Geom.projPlusW WM g o x' b
  let Φ := neckPushT c (modeSeriesPlus h oY (modeData_cylEven WY h oY hψ ht u' y'
      (extrEven WY WM c (y',-u') b')) + modeSeriesPlus h oY (modeData_cylOdd WY h oY hψ ht u' y'
      (extrOdd WY WM c (y',-u') b')))
  refine ⟨Φ,?_,?_⟩
  · exact squaredSignatureGraph_cylColumn_mem_apsPlusCore WY WM K hc hχV hU hχU hR hAU
      hwS hwV hψ hψ0 hψε hψ1 ht u' y' _ _
  intro x hx
  constructor
  · have hv := formVec4_cylColumn WY WM h oY g o c hc hwS hwV hKs
      hψ hψ0 hψε ht ht1.le hu' hx' b' hx
    change formVec4 WM Φ x = _ at hv
    rw [hv]
    simp only [b',map_smul,smul_smul]
  · have hv := formVec4_dirac_dirac_cylColumn_eq WY WM (hχ := hχ) hc hχV W hWV hWs
      hU hUS hχU hR hAU hAW hwS hwV (isCompact_iff_compactSpace.mpr inferInstance) hAK hKs
      hψ hψ0 hψε hψ1 hu' hx' b' ht ht1 hx
    change formVec4 WM ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac Φ)) x = _ at hv
    rw [hv]
    simp only [b',map_smul,smul_smul]

include hχ in
/-- Every weighted projected minus heat column is represented by a smooth form in the
actual squared APS graph, with its squared Dirac value identified pointwise. -/
theorem exists_weighted_cylColumnMinus_graph
    (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V) (hWs : (W : Set (Y × ℝ)) ⊆ c.source)
    {U : Set (Y × ℝ)} (hU : IsOpen U) (hUS : U ⊆ c.source) (hχU : ∀ p ∈ U, χ p = 1)
    {R ε : ℝ} (hR : 0 < R) (hAU : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ U)
    (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    (K : Set M) [CompactSpace K] (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) {x' : M} (hxK : x' ∈ K)
    (b : Whitney.FormFibre4 WM.n) :
    ∃ Φ : FormsM, squaredSignatureGraph WM K g o Φ ∈ apsMinusCore WM K g o h oY c χ hχ ∧
      ∀ x ∈ K,
        formVec4 WM Φ x = (neckWeight c ψ x * neckWeight c ϕ x') •
          cylKernel4Minus WY WM h oY c c.symm t x x' (A4Geom.projMinusW WM g o x' b) ∧
        formVec4 WM ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac Φ)) x =
          -((neckWeight c ψ x * neckWeight c ϕ x') •
            cylKernel4MinusDt WY WM h oY c c.symm t x x' (A4Geom.projMinusW WM g o x' b)) -
          ((neckWeight c (deriv (deriv ψ)) x * neckWeight c ϕ x') •
            cylKernel4Minus WY WM h oY c c.symm t x x' (A4Geom.projMinusW WM g o x' b) +
          (neckWeight c (fun u => 2 * deriv ψ u) x * neckWeight c ϕ x') •
            cylKernel4MinusDu WY WM h oY c c.symm t x x' (A4Geom.projMinusW WM g o x' b)) := by
  by_cases hw : neckWeight c ϕ x' = 0
  · refine ⟨0,by rw [map_zero]; exact (apsMinusCore WM K g o h oY c χ hχ).zero_mem,?_⟩
    intro x hx
    simp only [hw,mul_zero,zero_smul,map_zero,formVec4_zero,zero_add,neg_zero,sub_zero]
    trivial
  obtain ⟨y',u',hu',hx'⟩ := exists_cylPoint_of_neckWeight_ne_zero hKs hϕ0 hϕε hxK hw
  let b' := neckWeight c ϕ x' • A4Geom.projMinusW WM g o x' b
  let Φ := neckPushT c (modeSeriesPlus h oY.opposite (modeData_cylEvenAdj WY h oY hψ ht u' y'
      (extrEven WY WM c (y',-u') b')) + modeSeriesPlus h oY.opposite (modeData_cylOddAdj WY h oY hψ ht u' y'
      (extrOdd WY WM c (y',-u') b')))
  refine ⟨Φ,?_,?_⟩
  · exact squaredSignatureGraph_cylAdjColumn_mem_apsMinusCore WY WM K hc hχV hU hχU hR hAU
      hwS hwV hψ hψ0 hψε hψ1 ht u' y' _ _
  intro x hx
  constructor
  · have hv := formVec4_cylColumnMinus WY WM h oY g o.opposite c hc.opposite hwS hwV hKs
      hψ hψ0 hψε ht ht1.le hu' hx' b' hx
    change formVec4 WM Φ x = _ at hv
    rw [hv]
    simp only [b',map_smul,smul_smul]
  · have hv := formVec4_dirac_dirac_cylColumnMinus_eq WY WM (hχ := hχ) hc hχV W hWV hWs
      hU hUS hχU hR hAU hAW hwS hwV (isCompact_iff_compactSpace.mpr inferInstance) hAK hKs
      hψ hψ0 hψε hψ1 hu' hx' b' ht ht1 hx
    change formVec4 WM ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac Φ)) x = _ at hv
    rw [hv]
    simp only [b',map_smul,smul_smul]

end IndexTheory.Collar
