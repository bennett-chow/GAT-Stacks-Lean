import IndexTheory.Analysis.HeatPieceTimeExtension
import IndexTheory.Geometry.CollarHeatWeakTests
import IndexTheory.Geometry.CollarHeatInitial
import IndexTheory.Geometry.CollarHeatKernelDerivative
import IndexTheory.Geometry.CollarHeatResidualBound
import IndexTheory.Geometry.CollarSquaredResidualBound
import IndexTheory.Geometry.CollarWeightedGraphColumns
import IndexTheory.Geometry.CollarWeightedResidualGraph
import IndexTheory.Geometry.CollarWeightedSymmetry
import IndexTheory.Geometry.CollarProjectedL1
import IndexTheory.Geometry.CollarResidualContinuity

/-! # The actual collar summands of the squared APS heat parametrix -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BoundedContinuousFunction
namespace IndexTheory.Collar
open SpectralEta

private theorem restrict_kernel_continuousOn {X F : Type*} [TopologicalSpace X]
    [TopologicalSpace F] {K : Set X} {I : Set ℝ} {Q : ℝ × X × X → F}
    (hQ : ContinuousOn Q (I ×ˢ (K ×ˢ K))) :
    ContinuousOn (fun z : ℝ × K × K => Q (z.1,z.2.1,z.2.2)) (I ×ˢ univ) :=
  hQ.comp (continuous_fst.prodMk
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))).continuousOn
    fun z hz => ⟨hz.1,z.2.1.property,z.2.2.property⟩

private theorem collar_continuousOn_Ioo {X F : Type*} [TopologicalSpace X]
    [TopologicalSpace F] {f : ℝ × X → F} {S : Set X}
    (hf : ∀ t₀, 0 < t₀ → t₀ ≤ 1 → ContinuousOn f (Icc t₀ 1 ×ˢ S)) :
    ContinuousOn f (Ioo 0 1 ×ˢ S) := by
  intro z hz
  have ht : z.1 / 2 ≤ 1 := by linarith [hz.1.1,hz.1.2]
  have hc := hf (z.1 / 2) (half_pos hz.1.1) ht z
    ⟨⟨by linarith [hz.1.1],hz.1.2.le⟩,hz.2⟩
  apply hc.mono_of_mem_nhdsWithin
  have hO : {w : ℝ × X | z.1 / 2 < w.1} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds
      (show z.1 / 2 < z.1 by linarith [hz.1.1])
  filter_upwards [nhdsWithin_le_nhds hO,self_mem_nhdsWithin] with w hw hws
  exact ⟨⟨hw.le,hws.1.2.le⟩,hws.2⟩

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
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "volM" => riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g

/-- The actual positive collar kernel, with the common zero/cap time extension,
supplies a complete collar `InteriorPiece` on the actual squared APS core. -/
theorem exists_collarPlusPiece
    (hc : IsometricNeckOn c h oY g o V) (hV : IsOpen V) (hVS : V ⊆ c.source)
    (hχV : tsupport χ ⊆ V) {U : Set (Y × ℝ)} (hU : IsOpen U)
    (hUS : U ⊆ c.source) (hχU : ∀ p ∈ U, χ p = 1)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hAU : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ U)
    (hAV : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ V)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    (K : Set M) [CompactSpace K]
    (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hϕ : ContDiff ℝ ∞ ϕ)
    (hψ0 : ∀ u, R / 2 < u → ψ u = 0) (hψε : ∀ u, u < -ε → ψ u = 0)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1) (hϕ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ϕ u = 1)
    (hψB : ∀ u, |ψ u| ≤ 1) (hϕB : ∀ u, |ϕ u| ≤ 1)
    (hψϕ : ∀ u, ϕ u ≠ 0 → ψ u = 1)
    {B δ a c₀ : ℝ} (hB : ∀ j ∈ Finset.Icc 1 4, ∀ x, |deriv^[j] ψ x| ≤ B)
    (hδ : 0 < δ) (hac : δ ≤ a - c₀)
    (hψa : ∀ u, 0 ≤ u → u < a → ∀ j ∈ Finset.Icc 1 4, deriv^[j] ψ u = 0)
    (hϕc : ∀ u, c₀ < u → ϕ u = 0)
    {T cap : ℝ} (hTc : T < cap) (hcap : 0 < cap) (hcap1 : cap < 1)
    (N : K → Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n)
    (hNS : ∀ p ∈ apsPlusCore WM K g o h oY c χ hχ, ∀ x, N x (p.1 x) = 0)
    (Zt : Set K)
    (hψZ : ∀ z ∈ Zt, neckWeight c (deriv ψ) z = 0 ∧ neckWeight c (deriv (deriv ψ)) z = 0)
    (hϕZ : ∀ z : K, z ∉ Zt → neckWeight c (deriv ϕ) z = 0 ∧ neckWeight c (deriv (deriv ϕ)) z = 0) :
    ∃ A : ℝ, 0 ≤ A ∧ Nonempty (LeviHeat.InteriorPiece
      (Measure.comap (Subtype.val : K → M) volM) (fun x : K => augPair WM g x)
      (apsPlusCore WM K g o h oY c χ hχ) T A 1 (3 / 4)
      (heatTimeExtend cap (B08.collarKernel WM c (cylKernel4 WY WM h oY c c.symm)
        (A4Geom.projPlusW WM g o) ψ ϕ K)) (fun x : K => neckWeight c ϕ x) N Zt) := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hχA : ∀ p ∈ (univ : Set Y) ×ˢ Ioc (-R) 0, χ p = 1 := fun p hp => hχU p (hAU hp)
  have hχ1 : ∀ p ∈ (univ : Set Y) ×ˢ Icc (-R / 2) 0, χ p = 1 := by
    intro p hp
    exact hχA p ⟨hp.1,by linarith [hp.2.1],hp.2.2⟩
  let Q := B08.collarKernel WM c (cylKernel4 WY WM h oY c c.symm) (A4Geom.projPlusW WM g o) ψ ϕ K
  let Qd := B08.collarKernel WM c (cylKernel4Dt WY WM h oY c c.symm) (A4Geom.projPlusW WM g o) ψ ϕ K
  let Rq := B08.collarResidual WM c (cylKernel4 WY WM h oY c c.symm) (cylKernel4Du WY WM h oY c c.symm)
    (A4Geom.projPlusW WM g o) ψ ϕ K
  let QL := fun t x y => -Qd t x y + Rq t x y
  let RL := fun t x y => -(B08.collarKernel WM c (cylCommutatorD2Kernel4 WY WM h oY c c.symm ψ)
    (A4Geom.projPlusW WM g o) (fun _ => 1) ϕ K t x y)
  let QT := B08.collarKernel WM c (cylKernel4 WY WM h oY c c.symm) (A4Geom.projPlusW WM g o) ϕ ψ K
  let RT := B08.collarResidual WM c (cylKernel4 WY WM h oY c c.symm) (cylKernel4Du WY WM h oY c c.symm)
    (A4Geom.projPlusW WM g o) ϕ ψ K
  have hqc : ContinuousOn (fun z : ℝ × K × K => Q z.1 z.2.1 z.2.2) (Ioo 0 1 ×ˢ univ) := by
    have H := fun t₀ ht₀ ht₀1 => continuousOn_weighted_cylKernel4_proj WY WM
      (h := h) (oY := oY) (g := g) (o := o) (t₀ := t₀)
      hε hwS hKs hψ.continuous hψ0 hψε hϕ.continuous hϕ0 hϕε ht₀ ht₀1
    exact restrict_kernel_continuousOn (collar_continuousOn_Ioo H)
  have hqtc : ContinuousOn (fun z : ℝ × K × K => QT z.1 z.2.1 z.2.2) (Ioo 0 1 ×ˢ univ) := by
    have H := fun t₀ ht₀ ht₀1 => continuousOn_weighted_cylKernel4_proj WY WM
      (h := h) (oY := oY) (g := g) (o := o) (t₀ := t₀)
      hε hwS hKs hϕ.continuous hϕ0 hϕε hψ.continuous hψ0 hψε ht₀ ht₀1
    exact restrict_kernel_continuousOn (collar_continuousOn_Ioo H)
  have hrc : ContinuousOn (fun z : ℝ × K × K => Rq z.1 z.2.1 z.2.2) (Ioo 0 1 ×ˢ univ) :=
    restrict_kernel_continuousOn (continuousOn_weighted_cylResidual_proj WY WM (h := h) (oY := oY) (g := g) (o := o)
      hε hwS hKs hψ hψ0 hψε hϕ.continuous hϕ0 hϕε)
  have hrtc : ContinuousOn (fun z : ℝ × K × K => RT z.1 z.2.1 z.2.2) (Ioo 0 1 ×ˢ univ) :=
    restrict_kernel_continuousOn (continuousOn_weighted_cylResidual_proj WY WM (h := h) (oY := oY) (g := g) (o := o)
      hε hwS hKs hϕ hϕ0 hϕε hψ.continuous hψ0 hψε)
  have hqlc : ContinuousOn (fun z : ℝ × K × K => QL z.1 z.2.1 z.2.2) (Ioo 0 1 ×ˢ univ) :=
    restrict_kernel_continuousOn (continuousOn_weighted_cylLaplacian_proj WY WM (h := h) (oY := oY) (g := g) (o := o)
      hε hwS hKs hψ hψ0 hψε hϕ.continuous hϕ0 hϕε)
  have hrlc : ContinuousOn (fun z : ℝ × K × K => RL z.1 z.2.1 z.2.2) (Ioo 0 1 ×ˢ univ) := by
    have H := continuousOn_weighted_cylCommutatorD2Kernel4 WY WM h oY c hψ hε hB hψ0 hψε hϕ.continuous hϕ0 hϕε hwS hKs
    have hp : Continuous (fun z : ℝ × M × M => A4Geom.projPlusW WM g o z.2.2) :=
      (A4Geom.continuous_projPlusW WM g o).comp (continuous_snd.comp continuous_snd)
    have H' := (H.clm_comp hp.continuousOn).neg
    simpa only [RL,B08.collarKernel,Pi.neg_apply,ContinuousLinearMap.smul_comp] using
      restrict_kernel_continuousOn H'
  obtain ⟨AR,hAR,hRb⟩ := exists_norm_collarResidualPlus_le_mul_time WY WM (h := h) (oY := oY) (g := g) (o := o)
    hwS K hKs hψ hψ0 hψε hϕ.continuous hϕ0 hϕε hδ hac
    (fun u hu hua => ⟨hψa u hu hua 1 (by decide),hψa u hu hua 2 (by decide)⟩) hϕc
  obtain ⟨AQ,hAQ,hQb⟩ := exists_integral_weighted_cylKernel4_proj_le_three_quarters WY WM (hχ := hχ)
    hc hV hVS hχV hε hwS hwV hχ1 hK hKs hψ hψ0 hψε hψB hϕ hϕ0 hϕε hϕB
  have hT1 : T < 1 := hTc.trans hcap1
  have hsmall := uniform_small_collarSquaredResidualPlus WY WM (h := h) (oY := oY) (g := g) (o := o)
    hwS K hKs hψ hψ0 hψε hϕ.continuous hϕ0 hϕε hB hδ hac hψa hϕc
  refine ⟨max AR AQ,hAR.trans (le_max_left _ _),⟨?_⟩⟩
  refine LeviHeat.InteriorPiece.of_smallTime _ _ _ hTc hcap hcap1
    Q QL Rq RL QT RT _ N Zt hqc hqlc hrc hrlc hqtc hrtc ?_ hsmall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hNS ?_ ?_
  · intro t ht x y
    simpa only [Real.rpow_one] using (hRb t ht.1 (ht.2.trans hT1.le) x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left AR AQ) ht.1.le)
  · intro t ht x
    dsimp only [Q,B08.collarKernel]
    rw [integral_subtype_comap (μ := volM) hK.isClosed.measurableSet
      (fun y : M => ‖(neckWeight c ψ x * neckWeight c ϕ y) •
        (cylKernel4 WY WM h oY c c.symm t x y).comp (A4Geom.projPlusW WM g o y)‖)]
    exact ((hQb t ht.1 (ht.2.trans hT1.le) x x.property).1).trans
      (mul_le_mul_of_nonneg_right (le_max_right AR AQ) (Real.rpow_nonneg ht.1.le _))
  · intro t ht z
    dsimp only [Q,B08.collarKernel]
    rw [integral_subtype_comap (μ := volM) hK.isClosed.measurableSet
      (fun y : M => ‖(neckWeight c ψ y * neckWeight c ϕ z) •
        (cylKernel4 WY WM h oY c c.symm t y z).comp (A4Geom.projPlusW WM g o z)‖)]
    exact ((hQb t ht.1 (ht.2.trans hT1.le) z z.property).2).trans
      (mul_le_mul_of_nonneg_right (le_max_right AR AQ) (Real.rpow_nonneg ht.1.le _))
  · intro t ht x y
    have H := hasDerivAt_collarKernelPlus WY WM h oY c K hKs hψ0 hψε hϕ0 hϕε
      (A4Geom.projPlusW WM g o) ht.1 (ht.2.trans hT1) x y
    refine H.congr_deriv ?_
    dsimp only [QL]
    abel
  · intro t ht z b
    obtain ⟨Φ,hΦ,H⟩ := exists_weighted_cylColumnPlus_graph WY WM hc hχV ⟨V,hV⟩
      (Subset.refl _) hVS hU hUS hχU hR hAU hAV hwS hwV K hAK hKs hψ hψ0 hψε hψ1
      hϕ0 hϕε ht.1 ht.2 z.property b
    refine ⟨squaredSignatureGraph WM K g o Φ,hΦ,fun x => ?_⟩
    constructor
    · exact (H x x.property).1
    · change formVec4 WM ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac Φ)) x = _
      simpa only [QL,Qd,Rq,B08.collarKernel,B08.collarResidual,
        _root_.neg_apply,_root_.add_apply,smul_apply,ContinuousLinearMap.comp_apply,sub_eq_add_neg] using
        (H x x.property).2
  · intro t ht z b
    obtain ⟨Φ,hΦ,H⟩ := exists_weighted_cylResidualPlus_graph WY WM hc hχV ⟨V,hV⟩
      (Subset.refl _) hVS hU hUS hχU hR hAU hAV hwS hwV K hAK hKs hψ hψ0 hψε hψ1
      hϕ0 hϕε hB ht.1 ht.2.le z.property b
    refine ⟨squaredSignatureGraph WM K g o Φ,hΦ,fun x => ?_⟩
    constructor
    · change formVec4 WM Φ x = _
      simpa only [Rq,B08.collarResidual,_root_.neg_apply,_root_.add_apply,
        smul_apply,ContinuousLinearMap.comp_apply] using (H x x.property).1
    · exact (H x x.property).2
  · intro p hp y b t ht
    exact hasDerivAt_colPair_collarKernelPlus WY WM hc hχV ⟨V,hV⟩ (Subset.refl _) hVS
      hU hUS hχU hR hε hAU hAV hwS hwV K hAK hKs hψ hψ0 hψε hψ1 hϕ.continuous
      hϕ0 hϕε hp y b ht.1 (ht.2.trans hT1)
  · intro p hp y b
    exact tendsto_colPair_collarKernelPlus WY WM hc hχV ⟨V,hV⟩ (Subset.refl _) hVS
      hR hAV hχA hwS hwV K hAK hKs hψ hψ0 hψε hϕ0 hϕε hψϕ hp y b
  · intro p hp y b t ht
    exact hasDerivAt_colPair_collarKernelPlus WY WM hc hχV ⟨V,hV⟩ (Subset.refl _) hVS
      hU hUS hχU hR hε hAU hAV hwS hwV K hAK hKs hϕ hϕ0 hϕε hϕ1 hψ.continuous
      hψ0 hψε hp y b ht.1 (ht.2.trans hT1)
  · intro t ht x z a b
    exact augPair_weighted_cylKernel4_proj_symm WY WM (hχ := hχ) hc hχV hwS hwV hχ1 hKs
      hψ hψ0 hψε hϕ hϕ0 hϕε ht.1 ht.2.le x.property z.property a b
  · intro t ht z hz y
    have hz1 : neckWeight c (fun u => 2 * deriv ψ u) z = 0 := by
      have H : neckWeight c (fun u => 2 * deriv ψ u) z = 2 * neckWeight c (deriv ψ) z := by
        unfold neckWeight
        split_ifs <;> simp only [mul_zero]
      rw [H,(hψZ z hz).1,mul_zero]
    simp only [Rq,B08.collarResidual,(hψZ z hz).2,hz1,zero_mul,zero_smul,zero_add,neg_zero]
  · intro t ht z hz x
    have hz1 : neckWeight c (fun u => 2 * deriv ϕ u) z = 0 := by
      have H : neckWeight c (fun u => 2 * deriv ϕ u) z = 2 * neckWeight c (deriv ϕ) z := by
        unfold neckWeight
        split_ifs <;> simp only [mul_zero]
      rw [H,(hϕZ z hz).1,mul_zero]
    simp only [RT,B08.collarResidual,(hϕZ z hz).2,hz1,zero_mul,zero_smul,zero_add,neg_zero]

/-- The actual negative collar kernel, with the common zero/cap time extension,
supplies a complete collar `InteriorPiece` on the actual squared APS core. -/
theorem exists_collarMinusPiece
    (hc : IsometricNeckOn c h oY g o V) (hV : IsOpen V) (hVS : V ⊆ c.source)
    (hχV : tsupport χ ⊆ V) {U : Set (Y × ℝ)} (hU : IsOpen U)
    (hUS : U ⊆ c.source) (hχU : ∀ p ∈ U, χ p = 1)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hAU : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ U)
    (hAV : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ V)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    (K : Set M) [CompactSpace K]
    (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hϕ : ContDiff ℝ ∞ ϕ)
    (hψ0 : ∀ u, R / 2 < u → ψ u = 0) (hψε : ∀ u, u < -ε → ψ u = 0)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1) (hϕ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ϕ u = 1)
    (hψB : ∀ u, |ψ u| ≤ 1) (hϕB : ∀ u, |ϕ u| ≤ 1)
    (hψϕ : ∀ u, ϕ u ≠ 0 → ψ u = 1)
    {B δ a c₀ : ℝ} (hB : ∀ j ∈ Finset.Icc 1 4, ∀ x, |deriv^[j] ψ x| ≤ B)
    (hδ : 0 < δ) (hac : δ ≤ a - c₀)
    (hψa : ∀ u, 0 ≤ u → u < a → ∀ j ∈ Finset.Icc 1 4, deriv^[j] ψ u = 0)
    (hϕc : ∀ u, c₀ < u → ϕ u = 0)
    {T cap : ℝ} (hTc : T < cap) (hcap : 0 < cap) (hcap1 : cap < 1)
    (N : K → Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n)
    (hNS : ∀ p ∈ apsMinusCore WM K g o h oY c χ hχ, ∀ x, N x (p.1 x) = 0)
    (Zt : Set K)
    (hψZ : ∀ z ∈ Zt, neckWeight c (deriv ψ) z = 0 ∧ neckWeight c (deriv (deriv ψ)) z = 0)
    (hϕZ : ∀ z : K, z ∉ Zt → neckWeight c (deriv ϕ) z = 0 ∧ neckWeight c (deriv (deriv ϕ)) z = 0) :
    ∃ A : ℝ, 0 ≤ A ∧ Nonempty (LeviHeat.InteriorPiece
      (Measure.comap (Subtype.val : K → M) volM) (fun x : K => augPair WM g x)
      (apsMinusCore WM K g o h oY c χ hχ) T A 1 (3 / 4)
      (heatTimeExtend cap (B08.collarKernel WM c (cylKernel4Minus WY WM h oY c c.symm)
        (A4Geom.projMinusW WM g o) ψ ϕ K)) (fun x : K => neckWeight c ϕ x) N Zt) := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hχA : ∀ p ∈ (univ : Set Y) ×ˢ Ioc (-R) 0, χ p = 1 := fun p hp => hχU p (hAU hp)
  have hχ1 : ∀ p ∈ (univ : Set Y) ×ˢ Icc (-R / 2) 0, χ p = 1 := by
    intro p hp
    exact hχA p ⟨hp.1,by linarith [hp.2.1],hp.2.2⟩
  let Q := B08.collarKernel WM c (cylKernel4Minus WY WM h oY c c.symm) (A4Geom.projMinusW WM g o) ψ ϕ K
  let Qd := B08.collarKernel WM c (cylKernel4MinusDt WY WM h oY c c.symm) (A4Geom.projMinusW WM g o) ψ ϕ K
  let Rq := B08.collarResidual WM c (cylKernel4Minus WY WM h oY c c.symm) (cylKernel4MinusDu WY WM h oY c c.symm)
    (A4Geom.projMinusW WM g o) ψ ϕ K
  let QL := fun t x y => -Qd t x y + Rq t x y
  let RL := fun t x y => -(B08.collarKernel WM c (cylAdjCommutatorD2Kernel4 WY WM h oY c c.symm ψ)
    (A4Geom.projMinusW WM g o) (fun _ => 1) ϕ K t x y)
  let QT := B08.collarKernel WM c (cylKernel4Minus WY WM h oY c c.symm) (A4Geom.projMinusW WM g o) ϕ ψ K
  let RT := B08.collarResidual WM c (cylKernel4Minus WY WM h oY c c.symm) (cylKernel4MinusDu WY WM h oY c c.symm)
    (A4Geom.projMinusW WM g o) ϕ ψ K
  have hqc : ContinuousOn (fun z : ℝ × K × K => Q z.1 z.2.1 z.2.2) (Ioo 0 1 ×ˢ univ) := by
    have H := fun t₀ ht₀ ht₀1 => continuousOn_weighted_cylKernel4Minus_proj WY WM
      (h := h) (oY := oY) (g := g) (o := o) (t₀ := t₀)
      hε hwS hKs hψ.continuous hψ0 hψε hϕ.continuous hϕ0 hϕε ht₀ ht₀1
    exact restrict_kernel_continuousOn (collar_continuousOn_Ioo H)
  have hqtc : ContinuousOn (fun z : ℝ × K × K => QT z.1 z.2.1 z.2.2) (Ioo 0 1 ×ˢ univ) := by
    have H := fun t₀ ht₀ ht₀1 => continuousOn_weighted_cylKernel4Minus_proj WY WM
      (h := h) (oY := oY) (g := g) (o := o) (t₀ := t₀)
      hε hwS hKs hϕ.continuous hϕ0 hϕε hψ.continuous hψ0 hψε ht₀ ht₀1
    exact restrict_kernel_continuousOn (collar_continuousOn_Ioo H)
  have hrc : ContinuousOn (fun z : ℝ × K × K => Rq z.1 z.2.1 z.2.2) (Ioo 0 1 ×ˢ univ) :=
    restrict_kernel_continuousOn (continuousOn_weighted_cylResidualMinus_proj WY WM (h := h) (oY := oY) (g := g) (o := o)
      hε hwS hKs hψ hψ0 hψε hϕ.continuous hϕ0 hϕε)
  have hrtc : ContinuousOn (fun z : ℝ × K × K => RT z.1 z.2.1 z.2.2) (Ioo 0 1 ×ˢ univ) :=
    restrict_kernel_continuousOn (continuousOn_weighted_cylResidualMinus_proj WY WM (h := h) (oY := oY) (g := g) (o := o)
      hε hwS hKs hϕ hϕ0 hϕε hψ.continuous hψ0 hψε)
  have hqlc : ContinuousOn (fun z : ℝ × K × K => QL z.1 z.2.1 z.2.2) (Ioo 0 1 ×ˢ univ) :=
    restrict_kernel_continuousOn (continuousOn_weighted_cylLaplacianMinus_proj WY WM (h := h) (oY := oY) (g := g) (o := o)
      hε hwS hKs hψ hψ0 hψε hϕ.continuous hϕ0 hϕε)
  have hrlc : ContinuousOn (fun z : ℝ × K × K => RL z.1 z.2.1 z.2.2) (Ioo 0 1 ×ˢ univ) := by
    have H := continuousOn_weighted_cylAdjCommutatorD2Kernel4 WY WM h oY c hψ hε hB hψ0 hψε hϕ.continuous hϕ0 hϕε hwS hKs
    have hp : Continuous (fun z : ℝ × M × M => A4Geom.projMinusW WM g o z.2.2) :=
      (A4Geom.continuous_projMinusW WM g o).comp (continuous_snd.comp continuous_snd)
    have H' := (H.clm_comp hp.continuousOn).neg
    simpa only [RL,B08.collarKernel,Pi.neg_apply,ContinuousLinearMap.smul_comp] using
      restrict_kernel_continuousOn H'
  obtain ⟨AR,hAR,hRb⟩ := exists_norm_collarResidualMinus_le_mul_time WY WM (h := h) (oY := oY) (g := g) (o := o)
    hwS K hKs hψ hψ0 hψε hϕ.continuous hϕ0 hϕε hδ hac
    (fun u hu hua => ⟨hψa u hu hua 1 (by decide),hψa u hu hua 2 (by decide)⟩) hϕc
  obtain ⟨AQ,hAQ,hQb⟩ := exists_integral_weighted_cylKernel4Minus_proj_le_three_quarters WY WM (hχ := hχ)
    hc hV hVS hχV hε hwS hwV hχ1 hK hKs hψ hψ0 hψε hψB hϕ hϕ0 hϕε hϕB
  have hT1 : T < 1 := hTc.trans hcap1
  have hsmall := uniform_small_collarSquaredResidualMinus WY WM (h := h) (oY := oY) (g := g) (o := o)
    hwS K hKs hψ hψ0 hψε hϕ.continuous hϕ0 hϕε hB hδ hac hψa hϕc
  refine ⟨max AR AQ,hAR.trans (le_max_left _ _),⟨?_⟩⟩
  refine LeviHeat.InteriorPiece.of_smallTime _ _ _ hTc hcap hcap1
    Q QL Rq RL QT RT _ N Zt hqc hqlc hrc hrlc hqtc hrtc ?_ hsmall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hNS ?_ ?_
  · intro t ht x y
    simpa only [Real.rpow_one] using (hRb t ht.1 (ht.2.trans hT1.le) x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left AR AQ) ht.1.le)
  · intro t ht x
    dsimp only [Q,B08.collarKernel]
    rw [integral_subtype_comap (μ := volM) hK.isClosed.measurableSet
      (fun y : M => ‖(neckWeight c ψ x * neckWeight c ϕ y) •
        (cylKernel4Minus WY WM h oY c c.symm t x y).comp (A4Geom.projMinusW WM g o y)‖)]
    exact ((hQb t ht.1 (ht.2.trans hT1.le) x x.property).1).trans
      (mul_le_mul_of_nonneg_right (le_max_right AR AQ) (Real.rpow_nonneg ht.1.le _))
  · intro t ht z
    dsimp only [Q,B08.collarKernel]
    rw [integral_subtype_comap (μ := volM) hK.isClosed.measurableSet
      (fun y : M => ‖(neckWeight c ψ y * neckWeight c ϕ z) •
        (cylKernel4Minus WY WM h oY c c.symm t y z).comp (A4Geom.projMinusW WM g o z)‖)]
    exact ((hQb t ht.1 (ht.2.trans hT1.le) z z.property).2).trans
      (mul_le_mul_of_nonneg_right (le_max_right AR AQ) (Real.rpow_nonneg ht.1.le _))
  · intro t ht x y
    have H := hasDerivAt_collarKernelMinus WY WM h oY c K hKs hψ0 hψε hϕ0 hϕε
      (A4Geom.projMinusW WM g o) ht.1 (ht.2.trans hT1) x y
    refine H.congr_deriv ?_
    dsimp only [QL]
    abel
  · intro t ht z b
    obtain ⟨Φ,hΦ,H⟩ := exists_weighted_cylColumnMinus_graph WY WM hc hχV ⟨V,hV⟩
      (Subset.refl _) hVS hU hUS hχU hR hAU hAV hwS hwV K hAK hKs hψ hψ0 hψε hψ1
      hϕ0 hϕε ht.1 ht.2 z.property b
    refine ⟨squaredSignatureGraph WM K g o Φ,hΦ,fun x => ?_⟩
    constructor
    · exact (H x x.property).1
    · change formVec4 WM ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac Φ)) x = _
      simpa only [QL,Qd,Rq,B08.collarKernel,B08.collarResidual,
        _root_.neg_apply,_root_.add_apply,smul_apply,ContinuousLinearMap.comp_apply,sub_eq_add_neg] using
        (H x x.property).2
  · intro t ht z b
    obtain ⟨Φ,hΦ,H⟩ := exists_weighted_cylResidualMinus_graph WY WM hc hχV ⟨V,hV⟩
      (Subset.refl _) hVS hU hUS hχU hR hAU hAV hwS hwV K hAK hKs hψ hψ0 hψε hψ1
      hϕ0 hϕε hB ht.1 ht.2.le z.property b
    refine ⟨squaredSignatureGraph WM K g o Φ,hΦ,fun x => ?_⟩
    constructor
    · change formVec4 WM Φ x = _
      simpa only [Rq,B08.collarResidual,_root_.neg_apply,_root_.add_apply,
        smul_apply,ContinuousLinearMap.comp_apply] using (H x x.property).1
    · exact (H x x.property).2
  · intro p hp y b t ht
    exact hasDerivAt_colPair_collarKernelMinus WY WM hc hχV ⟨V,hV⟩ (Subset.refl _) hVS
      hU hUS hχU hR hε hAU hAV hwS hwV K hAK hKs hψ hψ0 hψε hψ1 hϕ.continuous
      hϕ0 hϕε hp y b ht.1 (ht.2.trans hT1)
  · intro p hp y b
    exact tendsto_colPair_collarKernelMinus WY WM hc hχV ⟨V,hV⟩ (Subset.refl _) hVS
      hR hAV hχA hwS hwV K hAK hKs hψ hψ0 hψε hϕ0 hϕε hψϕ hp y b
  · intro p hp y b t ht
    exact hasDerivAt_colPair_collarKernelMinus WY WM hc hχV ⟨V,hV⟩ (Subset.refl _) hVS
      hU hUS hχU hR hε hAU hAV hwS hwV K hAK hKs hϕ hϕ0 hϕε hϕ1 hψ.continuous
      hψ0 hψε hp y b ht.1 (ht.2.trans hT1)
  · intro t ht x z a b
    exact augPair_weighted_cylKernel4Minus_proj_symm WY WM (hχ := hχ) hc hχV hwS hwV hχ1 hKs
      hψ hψ0 hψε hϕ hϕ0 hϕε ht.1 ht.2.le x.property z.property a b
  · intro t ht z hz y
    have hz1 : neckWeight c (fun u => 2 * deriv ψ u) z = 0 := by
      have H : neckWeight c (fun u => 2 * deriv ψ u) z = 2 * neckWeight c (deriv ψ) z := by
        unfold neckWeight
        split_ifs <;> simp only [mul_zero]
      rw [H,(hψZ z hz).1,mul_zero]
    simp only [Rq,B08.collarResidual,(hψZ z hz).2,hz1,zero_mul,zero_smul,zero_add,neg_zero]
  · intro t ht z hz x
    have hz1 : neckWeight c (fun u => 2 * deriv ϕ u) z = 0 := by
      have H : neckWeight c (fun u => 2 * deriv ϕ u) z = 2 * neckWeight c (deriv ϕ) z := by
        unfold neckWeight
        split_ifs <;> simp only [mul_zero]
      rw [H,(hϕZ z hz).1,mul_zero]
    simp only [RT,B08.collarResidual,(hϕZ z hz).2,hz1,zero_mul,zero_smul,zero_add,neg_zero]

end IndexTheory.Collar
