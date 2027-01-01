import IndexTheory.Geometry.ProductNeckHeatSide
import IndexTheory.Geometry.ProductCollarA4Bounded
import IndexTheory.Analysis.TwoFormHeatJointContinuity
import IndexTheory.Geometry.CollarProjectedTrace
import IndexTheory.Geometry.CollarHeatPiece
import IndexTheory.Geometry.ProductNeckInteriorCutoffs
import IndexTheory.Geometry.ProductNeckInteriorWeightSmooth
import IndexTheory.Geometry.CollarNeckCutoffDerivatives
import IndexTheory.Geometry.APSCoreSeparation
import IndexTheory.Geometry.HeatSidePieces

/-! # Product-neck heat sides with one shared partition and actual APS cores -/
noncomputable section
open Set Filter Topology MeasureTheory Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BoundedContinuousFunction
namespace IndexTheory.A4Geom
open Collar
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
  [T2Space (TangentBundle (𝓡 4) M)]
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold (𝓡 4) M] [CompleteSpace M]
private abbrev neckA4TangentContinuity :=
  IsContinuousRiemannianBundle Euclidean4 (fun x : M => TangentSpace (𝓡 4) x)
variable [neckA4TangentContinuity (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (W : Whitney.Data Euclidean4 M) (g : SmoothRiemannianMetric (𝓡 4) M)
  (o : ManifoldOrientation (𝓡 4) M 4)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) (Y × ℝ) M ∞)
  (χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯) (hχ : tsupport χ ⊆ c.source)
  (K : Set M) [CompactSpace K]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "volM" => riemannianVolumeMeasure (I := 𝓡 4) (M := M) g

private local instance neckA4FinDegree (k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin W.n)))).finiteDimensional_of_finite
private local instance neckA4FinFull : FiniteDimensional ℝ (Whitney.FormFibre4 W.n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 3]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 4]→L[ℝ] ℝ)))
private local instance : IsFiniteMeasure (Measure.comap (Subtype.val : K → M) volM) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let := IsFiniteMeasureOnCompacts.comap' volM
    (continuous_subtype_val : Continuous (Subtype.val : K → M))
    (MeasurableEmbedding.subtype_coe hK.isClosed.measurableSet)
  infer_instance

omit [T2Space (TangentBundle (𝓡 4) M)]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold (𝓡 4) M] [CompleteSpace M]
  [neckA4TangentContinuity (M := M)] in
private theorem integrableOn_trace_of_kernelRestriction (Q : ℝ → K → K → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n)
    (hQ : ContinuousOn (fun q : ℝ × K × K => Q q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    {t : ℝ} (ht : 0 < t)
    (F : M → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n)
    (he : ∀ x : K, Q t x x = F x) :
    IntegrableOn (fun x => LinearMap.trace ℝ _ (F x).toLinearMap) K volM := by
  have hK : IsClosed K := (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  rw [integrableOn_iff_comap_subtypeVal hK.measurableSet]
  apply Volterra.integrable_of_continuous
  have hdiag := hQ.comp_continuous
    (show Continuous (fun x : K => (t,x,x)) from continuous_const.prodMk (continuous_id.prodMk continuous_id))
    (fun x => ⟨ht,mem_univ _⟩)
  have H := (CollarLimit.trCLM (Whitney.FormFibre4 W.n)).continuous.comp hdiag
  convert H using 1
  funext x
  exact congrArg (fun A : Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n =>
    LinearMap.trace ℝ _ A.toLinearMap) (he x).symm

variable (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
  (hEnorm : IsMetricNorm g) {ε : ℝ} (hε : 0 < ε)
  (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
  (hside : ∀ y t, t ∈ Ioo (-ε) ε → (c (y,t) ∈ K ↔ t ≤ 0))
  (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
  (hc : IsometricNeckOn c h oY g o (univ ×ˢ Ioo (-ε) ε))
  (hχV : tsupport χ ⊆ univ ×ˢ Ioo (-ε) ε)
  (hχU : ∀ p ∈ univ ×ˢ Ioo (-(ε/4)) (ε/4), χ p = 1)
private def productNeckA4_decomposition
    (Hs : B08.HeatSide K (Measure.comap (Subtype.val : K → M) volM))
    (hiP : ∀ t ∈ Ioo (0 : ℝ) (1/4), IntegrableOn (fun x => LinearMap.trace ℝ _ (param W c (Collar.cylKernel4 WY W h oY c c.symm) (projPlusW W g o) (closedHodgeHeatKernels W g o) (neckChi (ε/2)) (neckChi ((ε/2)/4)) (K.indicator (fun z => 1-neckWeight c (neckChi ((ε/2)/16)) z)) (K.indicator (fun z => 1-neckWeight c (neckChi ((ε/2)/4)) z)) t x x).toLinearMap) K volM)
    (hiM : ∀ t ∈ Ioo (0 : ℝ) (1/4), IntegrableOn (fun x => LinearMap.trace ℝ _ (param W c (Collar.cylKernel4Minus WY W h oY c c.symm) (projMinusW W g o) (closedHodgeHeatKernels W g o) (neckChi (ε/2)) (neckChi ((ε/2)/4)) (K.indicator (fun z => 1-neckWeight c (neckChi ((ε/2)/16)) z)) (K.indicator (fun z => 1-neckWeight c (neckChi ((ε/2)/4)) z)) t x x).toLinearMap) K volM)
    (htr : ∀ t ∈ Ioo (0 : ℝ) (1/4), Hs.parametrixTraceDiff t =
      (∫ x in K, LinearMap.trace ℝ _ (param W c (Collar.cylKernel4 WY W h oY c c.symm) (projPlusW W g o) (closedHodgeHeatKernels W g o) (neckChi (ε/2)) (neckChi ((ε/2)/4)) (K.indicator (fun z => 1-neckWeight c (neckChi ((ε/2)/16)) z)) (K.indicator (fun z => 1-neckWeight c (neckChi ((ε/2)/4)) z)) t x x).toLinearMap ∂volM) -
      ∫ x in K, LinearMap.trace ℝ _ (param W c (Collar.cylKernel4Minus WY W h oY c c.symm) (projMinusW W g o) (closedHodgeHeatKernels W g o) (neckChi (ε/2)) (neckChi ((ε/2)/4)) (K.indicator (fun z => 1-neckWeight c (neckChi ((ε/2)/16)) z)) (K.indicator (fun z => 1-neckWeight c (neckChi ((ε/2)/4)) z)) t x x).toLinearMap ∂volM) :
    B08.A4Decomp Hs (∫ x in K, metricSignatureDensity4 g o x ∂volM) WY h oY := by
  classical
  have hK : IsClosed K := (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  let ψ := neckChi (ε/2)
  let φ := neckChi ((ε/2)/4)
  let ψ₂ := K.indicator (fun z => 1-neckWeight c (neckChi ((ε/2)/16)) z)
  let φ₂ := K.indicator (fun z => 1-neckWeight c (neckChi ((ε/2)/4)) z)
  let I := closedHodgeHeatKernels W g o
  let Kp := Collar.cylKernel4 WY W h oY c c.symm
  let Km := Collar.cylKernel4Minus WY W h oY c c.symm
  let Pp := projPlusW W g o
  let Pm := projMinusW W g o
  have hφc : Continuous φ₂ := (contMDiff_indicator_complement_neckChi c hK hε hsrc hside hfr
    (show 0 < (ε/2)/4 by positivity) (show ((ε/2)/4)/2 < ε by linarith)).continuous
  have hwS : (univ : Set Y) ×ˢ Icc (-(ε/4)/2) (ε/2) ⊆ c.source := by
    intro p hp
    exact hsrc ⟨mem_univ _,by linarith [hp.2.1],by linarith [hp.2.2]⟩
  have hwV : (univ : Set Y) ×ˢ Icc (-(ε/4)/2) (ε/2) ⊆ univ ×ˢ Ioo (-ε) ε := by
    intro p hp
    exact ⟨mem_univ _,by linarith [hp.2.1],by linarith [hp.2.2]⟩
  have hKs : ∀ p ∈ c.source, c p ∈ K → -(ε/4)/2 ≤ p.2 → p.2 ≤ ε/2 → p.2 ≤ 0 := by
    intro p _ hpK hlo hhi
    exact (hside p.1 p.2 ⟨by linarith,by linarith⟩).mp hpK
  have hψ0 : ∀ u, (ε/4)/2 < u → ψ u = 0 := by
    intro u hu
    exact neckChi_eq_zero_of_ge (half_pos hε) (by linarith)
  have hψε : ∀ u, u < -(ε/2) → ψ u = 0 := by
    intro u hu
    exact neckChi_eq_zero_of_le (half_pos hε) (by linarith)
  have hweight (p : Y × ℝ) (hp : p ∈ (univ ×ˢ Ioc (-ε) 0 : Set (Y × ℝ)))
      (hφp : φ (-p.2) ≠ 0) : neckWeight c ψ (c p) = 1 := by
    rw [neckWeight_apply_of_mem c ψ (hsrc ⟨mem_univ _,hp.2.1,hp.2.2.trans_lt hε⟩)]
    exact (neckChi_nested_transition (half_pos hε)).1 _ hφp
  refine B08.A4Decomp.ofProductCollarOnInterval Hs (T := 1/4) (by norm_num)
    WY W g o h oY c hε hsrc hK hside hc.iso Km Pp Pm
    (projPlusW_sub_projMinusW W g o) (ψ := ψ) (φ := φ) ?_ ?_ I ?_ 0 ?_
    ?_ (contDiff_neckChi _).continuous ?_ (δ := ((ε/2)/4)/8) (by positivity) ?_ ?_
    (ψ₂ := ψ₂) (φ₂ := φ₂) hφc ?_ ?_ ?_ ?_ ?_
  · intro t ht p hp hφp
    have hps : p ∈ c.source := hsrc ⟨mem_univ _,hp.2.1,hp.2.2.trans_lt hε⟩
    have hx : c.symm (c p) = (p.1,-(-p.2)) := by
      simp only [neg_neg,Prod.mk.eta]
      exact c.toPartialEquiv.left_inv hps
    have H := trace_weighted_cylKernel4_comp_projPlusW WY W hc hwS hwV hKs
      (contDiff_neckChi _) hψ0 hψε ht.1 (by linarith [ht.2])
      (neg_nonneg.mpr hp.2.2) hx ((hside p.1 p.2 ⟨hp.2.1,hp.2.2.trans_lt hε⟩).mpr hp.2.2)
    have hw : neckWeight c (neckChi (ε/2)) (c p) = 1 := hweight p hp hφp
    rw [hw,one_smul] at H
    exact H
  · intro t ht p hp hφp
    have hps : p ∈ c.source := hsrc ⟨mem_univ _,hp.2.1,hp.2.2.trans_lt hε⟩
    have hx : c.symm (c p) = (p.1,-(-p.2)) := by
      simp only [neg_neg,Prod.mk.eta]
      exact c.toPartialEquiv.left_inv hps
    have H := trace_weighted_cylKernel4Minus_comp_projMinusW WY W hc hwS hwV hKs
      (contDiff_neckChi _) hψ0 hψε ht.1 (by linarith [ht.2])
      (neg_nonneg.mpr hp.2.2) hx ((hside p.1 p.2 ⟨hp.2.1,hp.2.2.trans_lt hε⟩).mpr hp.2.2)
    have hw : neckWeight c (neckChi (ε/2)) (c p) = 1 := hweight p hp hφp
    rw [hw,one_smul] at H
    rw [H]
    obtain ⟨hS,hc',hT,hσ,hσc,hcT,hσS,hcσ⟩ := Collar.neckHypotheses_of_partialDiffeomorph c
    have Ht := Collar.trace_cylKernel4Minus WY W h oY c c.symm hS hc' hT hσ hσc hcT
      (x := c p) (hσS (c p) (hcT p hps)) (hcσ (c p) (hcT p hps)) t
    simpa only [Collar.cylPoint,hσc p hps] using Ht
  · apply (Analysis.continuousOn_transfer_twoFormHeatKernel g o W).congr
    intro q hq
    have ht : 0 < q.1 := hq.1
    dsimp only
    rw [dite_eq_left ht]
    congr 1
    funext x y
    exact closedHodgeHeatKernels_two W g o hq.1 x y
  · intro t ht x β
    dsimp only [I]
    rw [closedHodgeHeatKernels_two W g o ht.1]
    let α := (Analysis.twoFormHeatKernel g o t ht.1 x x) (W.ρ 2 x β)
    change (twoFormMetricData g x).inner (α-α) (α-α) ≤ (0*t*‖β‖)^2
    rw [sub_self]
    simp [Tensor0SBundle.MetricFiberData.inner_apply]
  · intro u
    by_cases hz : φ u = 0
    · rw [hz,mul_zero]
    · have hψ : ψ u = 1 := (neckChi_nested_transition (half_pos hε)).1 u hz
      rw [hψ,one_mul]
  · intro u
    rw [abs_of_nonneg (neckChi_mem _ _).1]
    exact (neckChi_mem _ _).2
  · intro u hu hule
    exact neckChi_eq_one (by positivity) (by linarith) hule
  · intro u hu
    have hb := tsupport_neckChi_subset (show 0 < (ε/2)/4 by positivity) (subset_tsupport φ hu)
    rw [abs_lt]
    exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
  · intro x hx
    by_cases hz : φ₂ x = 0
    · rw [hz,mul_zero]
    · have hψ₂ : ψ₂ x = 1 := indicator_complement_neckChi_eq_one_on_tsupport c hK
        (half_pos hε) (subset_tsupport φ₂ hz)
      rw [hψ₂,one_mul]
  · intro x hx
    exact neckWeight_add_indicator_complement c _ hx
  · exact hiP
  · exact hiM
  · exact htr


local notation "Hs" => productNeckHeatSide W g o h oY c χ hχ K WY hEnorm hε hsrc hside hfr hc hχV hχU

/-- The actual product-neck heat construction has the geometric local index
split, with the genuine closed two-form heat kernel and spectral collar density. -/
def productNeckHeatSide_a4 : B08.A4Decomp Hs
    (∫ x in K, metricSignatureDensity4 g o x ∂volM) WY h oY := by
  classical
  have hK : IsClosed K := (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  let ψ := neckChi (ε/2)
  let φ := neckChi ((ε/2)/4)
  let ψ₂ := K.indicator (fun z => 1-neckWeight c (neckChi ((ε/2)/16)) z)
  let φ₂ := K.indicator (fun z => 1-neckWeight c (neckChi ((ε/2)/4)) z)
  let I := closedHodgeHeatKernels W g o
  let Kp := Collar.cylKernel4 WY W h oY c c.symm
  let Km := Collar.cylKernel4Minus WY W h oY c c.symm
  let Pp := projPlusW W g o
  let Pm := projMinusW W g o
  have heP {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1/4)) (x y : K) :
      (Hs).Q₁ t x y = param W c Kp Pp I ψ φ ψ₂ φ₂ t x y :=
    productNeckHeatSide_kernel_plus W g o h oY c χ hχ K WY hEnorm hε hsrc hside hfr hc hχV hχU ht.1 ht.2 x y
  have heM {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1/4)) (x y : K) :
      (Hs).Q₂ t x y = param W c Km Pm I ψ φ ψ₂ φ₂ t x y :=
    productNeckHeatSide_kernel_minus W g o h oY c χ hχ K WY hEnorm hε hsrc hside hfr hc hχV hχU ht.1 ht.2 x y
  refine productNeckA4_decomposition W g o h oY c K WY hε hsrc hside hfr hc Hs ?_ ?_ ?_
  · intro t ht
    exact integrableOn_trace_of_kernelRestriction W g K (Hs).Q₁ (Hs).H₁.hQc ht.1 _ (fun x => heP ht x x)
  · intro t ht
    exact integrableOn_trace_of_kernelRestriction W g K (Hs).Q₂ (Hs).H₂.hQc ht.1 _ (fun x => heM ht x x)
  · intro t ht
    unfold B08.HeatSide.parametrixTraceDiff
    rw [← integral_subtype_comap hK.measurableSet,← integral_subtype_comap hK.measurableSet]
    congr 1
    · apply integral_congr_ae
      exact Eventually.of_forall (fun x => congrArg (fun A : Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n =>
        LinearMap.trace ℝ _ A.toLinearMap) (heP ht x x))
    · apply integral_congr_ae
      exact Eventually.of_forall (fun x => congrArg (fun A : Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n =>
        LinearMap.trace ℝ _ A.toLinearMap) (heM ht x x))

end IndexTheory.A4Geom
