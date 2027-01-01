import IndexTheory.Geometry.CollarModePairing
import IndexTheory.Geometry.CollarCylinderH4Minus
import IndexTheory.Geometry.CollarOrientationFlip
import IndexTheory.Analysis.APSKernelIntertwine

/-! # Paired spectral expansion of the actual collar kernels -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory.Collar
open SpectralEta
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EM) M} {o : ManifoldOrientation 𝓘(ℝ, EM) M 4}
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}
local notation "FormsM" => DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
  DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 × DifferentialForm 𝓘(ℝ, EM) M 4

include hχ

/-- A weighted positive collar column has its pointwise paired spectral expansion. -/
theorem hasSum_cylKernel4_pairing (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) {H : FormsM} (hH : H ∈ (signatureComplex4 g o).plus)
    {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {y y' : Y} {s s' : ℝ} (hpS : ((y,s) : Y × ℝ) ∈ c.source)
    (hpV : ((y,s) : Y × ℝ) ∈ V) (hχ1 : χ (y,s) = 1)
    (hpS' : ((y',s') : Y × ℝ) ∈ c.source) (hs : s ≤ 0) (hs' : s' ≤ 0)
    (b : Whitney.FormFibre4 WM.n) :
    HasSum (fun i => 2 * ψ (-s) * apsHeatKernel (evenSigEigenvalue h oY i) t (-s) (-s') *
      (WY.pairCovec h (evenSigForm h oY i) y
          (extrEven WY WM c (y,s) (formVec4 WM H (c (y,s)))) *
        WY.pairCovec h (evenSigForm h oY i) y' (extrEven WY WM c (y',s') b) +
       WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y
          (extrOdd WY WM c (y,s) (formVec4 WM H (c (y,s)))) *
        WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' (extrOdd WY WM c (y',s') b)))
      (fibrePair4 WM g H (c (y,s)) (neckWeight c ψ (c (y,s)) •
        cylKernel4 WY WM h oY c c.symm t (c (y,s)) (c (y',s')) b)) := by
  have hKs : ∀ p ∈ c.source, c p ∈ ({c (y,s)} : Set M) →
      -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0 := by
    intro p hp hpK _ _
    have he : p = (y,s) := c.toPartialEquiv.injOn hp hpS (mem_singleton_iff.mp hpK)
    simpa only [he] using hs
  have hp' : c.symm (c (y',s')) = (y',-(-s')) := by
    rw [neg_neg]
    exact c.toPartialEquiv.left_inv hpS'
  have hz := hasSum_cylColumn WY WM h oY g o c hc hwS hwV hKs H
    hψ hψ0 hψε ht ht1 (neg_nonneg.mpr hs') hp' b (mem_singleton _)
  convert hz using 1
  funext i
  have he := tupleNeckSupportedIn_modeForm h oY hwS hwV
    (contDiff_modeProfile hψ (evenSigEigenvalue h oY i) (-s') t)
    (fun s hs => modeProfile_eq_zero_off hψ0 hψε (evenSigEigenvalue h oY i) (-s') t hs)
    (evenModeTuple (evenSigForm h oY i))
  have ho := tupleNeckSupportedIn_modeForm h oY hwS hwV
    (contDiff_modeProfile hψ (evenSigEigenvalue h oY i) (-s') t)
    (fun s hs => modeProfile_eq_zero_off hψ0 hψε (evenSigEigenvalue h oY i) (-s') t hs)
    (oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
  rw [tupleInnerAt_neckPushT_evenMode WY WM (hχ := hχ) hc hχV hH _ _ _ he hpS hpV hχ1,
    tupleInnerAt_neckPushT_oddMode WY WM (hχ := hχ) hc hχV hH _ _ _ ho hpS hpV hχ1]
  simp only [modeProfile, neg_neg]
  ring

/-- A weighted negative collar column has its pointwise paired spectral expansion. -/
theorem hasSum_cylKernel4Minus_pairing (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) {H : FormsM} (hH : H ∈ (signatureComplex4 g o).minus)
    {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {y y' : Y} {s s' : ℝ} (hpS : ((y,s) : Y × ℝ) ∈ c.source)
    (hpV : ((y,s) : Y × ℝ) ∈ V) (hχ1 : χ (y,s) = 1)
    (hpS' : ((y',s') : Y × ℝ) ∈ c.source) (hs : s ≤ 0) (hs' : s' ≤ 0)
    (b : Whitney.FormFibre4 WM.n) :
    HasSum (fun i => 2 * ψ (-s) * apsHeatKernelAdj (evenSigEigenvalue h oY i) t (-s) (-s') *
      (WY.pairCovec h (evenSigForm h oY i) y
          (extrEven WY WM c (y,s) (formVec4 WM H (c (y,s)))) *
        WY.pairCovec h (evenSigForm h oY i) y' (extrEven WY WM c (y',s') b) +
       WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y
          (extrOdd WY WM c (y,s) (formVec4 WM H (c (y,s)))) *
        WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' (extrOdd WY WM c (y',s') b)))
      (fibrePair4 WM g H (c (y,s)) (neckWeight c ψ (c (y,s)) •
        cylKernel4Minus WY WM h oY c c.symm t (c (y,s)) (c (y',s')) b)) := by
  have hH' : H ∈ (signatureComplex4 g o.opposite).plus := by
    rwa [signatureComplex4_plus_opposite]
  have hKs : ∀ p ∈ c.source, c p ∈ ({c (y,s)} : Set M) →
      -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0 := by
    intro p hp hpK _ _
    have he : p = (y,s) := c.toPartialEquiv.injOn hp hpS (mem_singleton_iff.mp hpK)
    simpa only [he] using hs
  have hp' : c.symm (c (y',s')) = (y',-(-s')) := by
    rw [neg_neg]
    exact c.toPartialEquiv.left_inv hpS'
  have hz := hasSum_cylColumnMinus WY WM h oY g o.opposite c hc.opposite hwS hwV hKs H
    hψ hψ0 hψε ht ht1 (neg_nonneg.mpr hs') hp' b (mem_singleton _)
  convert hz using 1
  funext i
  have he := tupleNeckSupportedIn_modeForm h oY.opposite hwS hwV
    (contDiff_adjProfile hψ (evenSigEigenvalue h oY i) (-s') t)
    (fun s hs => adjProfile_eq_zero_off hψ0 hψε (evenSigEigenvalue h oY i) (-s') t hs)
    (evenModeTuple (evenSigForm h oY i))
  have ho := tupleNeckSupportedIn_modeForm h oY.opposite hwS hwV
    (contDiff_adjProfile hψ (evenSigEigenvalue h oY i) (-s') t)
    (fun s hs => adjProfile_eq_zero_off hψ0 hψε (evenSigEigenvalue h oY i) (-s') t hs)
    (oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
  rw [tupleInnerAt_neckPushT_evenMode WY WM (hχ := hχ) hc.opposite hχV hH' _ _ _ he hpS hpV hχ1,
    tupleInnerAt_neckPushT_oddMode WY WM (hχ := hχ) hc.opposite hχV hH' _ _ _ ho hpS hpV hχ1]
  simp only [adjProfile, neg_neg]
  ring
end IndexTheory.Collar
