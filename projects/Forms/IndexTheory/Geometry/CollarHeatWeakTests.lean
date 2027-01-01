import IndexTheory.Geometry.CollarHeatKernels
import IndexTheory.Geometry.CollarWeakHeatMinus
import IndexTheory.Geometry.WhitneyKernelPairing
import IndexTheory.Geometry.CollarProjectedContinuity
import IndexTheory.Geometry.CollarWeightedOperatorContinuity

/-! # Actual APS core tests for the weighted collar heat equation -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BoundedContinuousFunction
namespace IndexTheory.Collar
open SpectralEta
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data Euclidean4 M)
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M} {o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4}
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Euclidean4) (Y × ℝ) M ∞}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem continuousOn_kernel_slice {X F : Type*} [TopologicalSpace X]
    [TopologicalSpace F] {f : ℝ → X → X → F} {S : Set X} {I : Set ℝ}
    (hf : ContinuousOn (fun z : ℝ × X × X => f z.1 z.2.1 z.2.2) (I ×ˢ (S ×ˢ S)))
    {t : ℝ} (ht : t ∈ I) {y : X} (hy : y ∈ S) : ContinuousOn (f t · y) S :=
  hf.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
    fun _ hx => ⟨ht, hx, hy⟩

variable [T2Space M] [SigmaCompactSpace M]


local notation "volM" => riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g
/-- Every actual plus APS graph test satisfies the weak collar heat equation
with its genuine cutoff residual and squared Dirac graph component. -/
theorem hasDerivAt_colPair_collarKernelPlus (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V)
    (hWs : (W : Set (Y × ℝ)) ⊆ c.source) {U : Set (Y × ℝ)} (hU : IsOpen U)
    (hUS : U ⊆ c.source) (hχU : ∀ p ∈ U, χ p = 1) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hAU : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ U) (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    (K : Set M) [CompactSpace K] (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1)
    {ϕ : ℝ → ℝ} (hϕ : Continuous ϕ) (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    {p : (K →ᵇ Whitney.FormFibre4 WM.n) × (K →ᵇ Whitney.FormFibre4 WM.n)}
    (hp : p ∈ apsPlusCore WM K g o h oY c χ hχ)
    (y : K) (b : Whitney.FormFibre4 WM.n) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun r => Volterra.colPair (Measure.comap (Subtype.val : K → M) volM)
      (fun x : K => augPair WM g x) (B08.collarKernel WM c (cylKernel4 WY WM h oY c c.symm) (A4Geom.projPlusW WM g o) ψ ϕ K) p.1 r y b)
      (Volterra.colPair (Measure.comap (Subtype.val : K → M) volM)
        (fun x : K => augPair WM g x) (B08.collarResidual WM c (cylKernel4 WY WM h oY c c.symm) (cylKernel4Du WY WM h oY c c.symm) (A4Geom.projPlusW WM g o) ψ ϕ K) p.1 t y b -
      Volterra.colPair (Measure.comap (Subtype.val : K → M) volM)
        (fun x : K => augPair WM g x) (B08.collarKernel WM c (cylKernel4 WY WM h oY c c.symm) (A4Geom.projPlusW WM g o) ψ ϕ K) p.2 t y b) t := by
  obtain ⟨Φ, ⟨hΦ, hAPS⟩, rfl⟩ := hp
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let Q := fun r (x z : M) => (neckWeight c ψ x * neckWeight c ϕ z) •
    (cylKernel4 WY WM h oY c c.symm r x z).comp (A4Geom.projPlusW WM g o z)
  let Rq := fun r (x z : M) => -((neckWeight c (deriv (deriv ψ)) x * neckWeight c ϕ z) •
    (cylKernel4 WY WM h oY c c.symm r x z).comp (A4Geom.projPlusW WM g o z) +
    (neckWeight c (fun u => 2 * deriv ψ u) x * neckWeight c ϕ z) •
    (cylKernel4Du WY WM h oY c c.symm r x z).comp (A4Geom.projPlusW WM g o z))
  let D := (signatureComplex4 g o).dirac
  change HasDerivAt (fun r => Volterra.colPair _ _ (fun r (x z : K) => Q r x z)
    (WM.formRestriction4 K Φ) r y b)
    (Volterra.colPair _ _ (fun r (x z : K) => Rq r x z) (WM.formRestriction4 K Φ) t y b -
      Volterra.colPair _ _ (fun r (x z : K) => Q r x z) (WM.formRestriction4 K (D (D Φ))) t y b) t
  simp_rw [colPair_formRestriction4]
  have hqc := continuousOn_weighted_cylKernel4_proj WY WM (h := h) (oY := oY) (g := g) (o := o)
    hε hwS hKs hψ.continuous hψ0 hψε hϕ hϕ0 hϕε ht ht1.le
  have hrc := continuousOn_weighted_cylResidual_proj WY WM
    (h := h) (oY := oY) (g := g) (o := o) hε hwS hKs hψ hψ0 hψε hϕ hϕ0 hϕε
  change ContinuousOn (fun w : ℝ × M × M => Q w.1 w.2.1 w.2.2)
    (Icc t 1 ×ˢ (K ×ˢ K)) at hqc
  change ContinuousOn (fun w : ℝ × M × M => Rq w.1 w.2.1 w.2.2)
    (Ioo 0 1 ×ˢ (K ×ˢ K)) at hrc
  have hQx := continuousOn_kernel_slice hqc ⟨le_rfl,ht1.le⟩ y.property
  have hRx := continuousOn_kernel_slice hrc ⟨ht,ht1⟩ y.property
  have : IsFiniteMeasureOnCompacts volM := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hqi := ((continuous_fibrePair4 WM g (D (D Φ))).continuousOn.clm_apply
    (hQx.clm_apply (continuousOn_const (c := b)))).integrableOn_compact (μ := volM) hK
  have hri := ((continuous_fibrePair4 WM g Φ).continuousOn.clm_apply
    (hRx.clm_apply (continuousOn_const (c := b)))).integrableOn_compact (μ := volM) hK
  have ha := (mem_apsSquaredDomain h oY c χ hχ (Ici 0) Φ).mp hAPS
  have H := hasDerivAt_setIntegral_cylColumn_weighted WY WM hc hχV W hWV hWs hU hUS hχU
    hR hAU hAW hwS hwV hK hAK hKs hψ hψ0 hψε hψ1 hϕ0 hϕε hΦ
    (fun ξ lam hξ => ⟨(ha ξ lam hξ).1, fun hlam => (ha ξ lam hξ).2 (not_le.mpr hlam)⟩)
    y.property (A4Geom.projPlusW WM g o y) b ht ht1
  refine H.congr_deriv ?_
  rw [← integral_sub hri hqi]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [Rq, Q, D, _root_.neg_apply, _root_.add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, map_neg, map_add, map_smul, smul_eq_mul]
  ring

/-- Every actual minus APS graph test satisfies the weak collar heat equation
with its genuine cutoff residual and squared Dirac graph component. -/
theorem hasDerivAt_colPair_collarKernelMinus (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V)
    (hWs : (W : Set (Y × ℝ)) ⊆ c.source) {U : Set (Y × ℝ)} (hU : IsOpen U)
    (hUS : U ⊆ c.source) (hχU : ∀ p ∈ U, χ p = 1) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hAU : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ U) (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    (K : Set M) [CompactSpace K] (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1)
    {ϕ : ℝ → ℝ} (hϕ : Continuous ϕ) (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    {p : (K →ᵇ Whitney.FormFibre4 WM.n) × (K →ᵇ Whitney.FormFibre4 WM.n)}
    (hp : p ∈ apsMinusCore WM K g o h oY c χ hχ)
    (y : K) (b : Whitney.FormFibre4 WM.n) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun r => Volterra.colPair (Measure.comap (Subtype.val : K → M) volM)
      (fun x : K => augPair WM g x) (B08.collarKernel WM c (cylKernel4Minus WY WM h oY c c.symm) (A4Geom.projMinusW WM g o) ψ ϕ K) p.1 r y b)
      (Volterra.colPair (Measure.comap (Subtype.val : K → M) volM)
        (fun x : K => augPair WM g x) (B08.collarResidual WM c (cylKernel4Minus WY WM h oY c c.symm) (cylKernel4MinusDu WY WM h oY c c.symm) (A4Geom.projMinusW WM g o) ψ ϕ K) p.1 t y b -
      Volterra.colPair (Measure.comap (Subtype.val : K → M) volM)
        (fun x : K => augPair WM g x) (B08.collarKernel WM c (cylKernel4Minus WY WM h oY c c.symm) (A4Geom.projMinusW WM g o) ψ ϕ K) p.2 t y b) t := by
  obtain ⟨Φ, ⟨hΦ, hAPS⟩, rfl⟩ := hp
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let Q := fun r (x z : M) => (neckWeight c ψ x * neckWeight c ϕ z) •
    (cylKernel4Minus WY WM h oY c c.symm r x z).comp (A4Geom.projMinusW WM g o z)
  let Rq := fun r (x z : M) => -((neckWeight c (deriv (deriv ψ)) x * neckWeight c ϕ z) •
    (cylKernel4Minus WY WM h oY c c.symm r x z).comp (A4Geom.projMinusW WM g o z) +
    (neckWeight c (fun u => 2 * deriv ψ u) x * neckWeight c ϕ z) •
    (cylKernel4MinusDu WY WM h oY c c.symm r x z).comp (A4Geom.projMinusW WM g o z))
  let D := (signatureComplex4 g o).dirac
  change HasDerivAt (fun r => Volterra.colPair _ _ (fun r (x z : K) => Q r x z)
    (WM.formRestriction4 K Φ) r y b)
    (Volterra.colPair _ _ (fun r (x z : K) => Rq r x z) (WM.formRestriction4 K Φ) t y b -
      Volterra.colPair _ _ (fun r (x z : K) => Q r x z) (WM.formRestriction4 K (D (D Φ))) t y b) t
  simp_rw [colPair_formRestriction4]
  have hqc := continuousOn_weighted_cylKernel4Minus_proj WY WM (h := h) (oY := oY) (g := g) (o := o)
    hε hwS hKs hψ.continuous hψ0 hψε hϕ hϕ0 hϕε ht ht1.le
  have hrc := continuousOn_weighted_cylResidualMinus_proj WY WM
    (h := h) (oY := oY) (g := g) (o := o) hε hwS hKs hψ hψ0 hψε hϕ hϕ0 hϕε
  change ContinuousOn (fun w : ℝ × M × M => Q w.1 w.2.1 w.2.2)
    (Icc t 1 ×ˢ (K ×ˢ K)) at hqc
  change ContinuousOn (fun w : ℝ × M × M => Rq w.1 w.2.1 w.2.2)
    (Ioo 0 1 ×ˢ (K ×ˢ K)) at hrc
  have hQx := continuousOn_kernel_slice hqc ⟨le_rfl,ht1.le⟩ y.property
  have hRx := continuousOn_kernel_slice hrc ⟨ht,ht1⟩ y.property
  have : IsFiniteMeasureOnCompacts volM := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hqi := ((continuous_fibrePair4 WM g (D (D Φ))).continuousOn.clm_apply
    (hQx.clm_apply (continuousOn_const (c := b)))).integrableOn_compact (μ := volM) hK
  have hri := ((continuous_fibrePair4 WM g Φ).continuousOn.clm_apply
    (hRx.clm_apply (continuousOn_const (c := b)))).integrableOn_compact (μ := volM) hK
  have H := hasDerivAt_setIntegral_cylColumnMinus_of_apsDomain WY WM hc hχV W hWV hWs hU hUS hχU
    hR hAU hAW hwS hwV hK hAK hKs hψ hψ0 hψε hψ1 hϕ0 hϕε hΦ hAPS
    y.property (A4Geom.projMinusW WM g o y) b ht ht1
  refine H.congr_deriv ?_
  rw [← integral_sub hri hqi]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [Rq, Q, D, _root_.neg_apply, _root_.add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, map_neg, map_add, map_smul, smul_eq_mul]
  ring

end IndexTheory.Collar
