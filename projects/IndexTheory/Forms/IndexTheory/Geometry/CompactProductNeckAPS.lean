import IndexTheory.Geometry.ProductNeckAPS
import IndexTheory.Geometry.ProductNeckHeatA4
import IndexTheory.Geometry.ProductNeckHeatIntertwined
import IndexTheory.Geometry.ProductNeckHeatIndexLink
import IndexTheory.Geometry.ProductNeckOrientationExtend
import IndexTheory.Geometry.NeckCutoffSupport
import IndexTheory.Topology.BoundarySignatureEmpty
import IndexTheory.Geometry.EtaEvenEmpty
import IndexTheory.Analysis.DeRhamSignatureFormula

/-! # Compact product-collar APS signature from the actual geometric heat kernels -/
noncomputable section
open Set Filter Topology MeasureTheory Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace IndexTheory.B08
open DeRham Collar A4Geom
section Cutoff
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
private def coreCutoff (ε : ℝ) : C^∞⟮(𝓡 3).prod 𝓘(ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun p => neckChi (2*ε) p.2, (contDiff_neckChi (2*ε)).contMDiff.comp contMDiff_snd⟩

private theorem coreCutoff_tsupport {ε : ℝ} (hε : 0 < ε) :
    tsupport (coreCutoff (Y := Y) ε) ⊆ univ ×ˢ Ioo (-ε) ε := by
  have hs : tsupport (coreCutoff (Y := Y) ε) ⊆ univ ×ˢ Icc (-(ε/2)) (ε/2) := by
    apply closure_minimal _ (isClosed_univ.prod isClosed_Icc)
    intro p hp
    have hb := tsupport_neckChi_subset (show 0 < 2*ε by positivity) (subset_tsupport _ hp)
    exact ⟨mem_univ _,by linarith [hb.1],by linarith [hb.2]⟩
  intro p hp
  obtain ⟨_,hlo,hhi⟩ := hs hp
  exact ⟨mem_univ _,by linarith,by linarith⟩

private theorem coreCutoff_eq_one {ε : ℝ} (hε : 0 < ε)
    (p : Y × ℝ) (hp : p ∈ univ ×ˢ Ioo (-(ε/4)) (ε/4)) :
    coreCutoff ε p = 1 := by
  exact neckChi_eq_one (show 0 < 2*ε by positivity)
    (by linarith [hp.2.1]) (by linarith [hp.2.2])

end Cutoff

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

/-- The compact APS signature theorem for a genuine product collar, with all analytic
heat, spectral and geometric-kernel inputs constructed from the metric and collar. -/
theorem productNeckAPS : ProductNeckAPS := by
  classical
  intro M _ _ _ _ _ K Y _ _ _ _ _ c ε hε hsrc hK hside hfr C hC g o h oY hor hiso _ _ _ _
  rcases isEmpty_or_nonempty Y with hY | hY
  · let := hY
    let : IsEmpty M := ⟨fun x => isEmptyElim (c.symm x).1⟩
    rw [boundarySignature_eq_zero_of_isEmpty,etaEvenReal_eq_zero_of_isEmpty]
    have hK0 : K = ∅ := by
      ext x
      exact isEmptyElim x
    simp [hK0]
  let := hY
  let : Nonempty M := ⟨c (Classical.arbitrary Y,0)⟩
  let : BorelSpace M := ⟨rfl⟩
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 4) M
  let : T2Space (TangentBundle (𝓡 4) M) := inferInstance
  let : RiemannianBundle (TangentSpace (𝓡 4) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : M → Type _) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x v w; rfl⟩⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric (𝓡 4) M
  let : CompleteSpace M := inferInstance
  have hEnorm : IsMetricNorm g := isMetricNorm_of_riemannianBundle g
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let := IsFiniteMeasureOnCompacts.comap'
    (riemannianVolumeMeasure (I := 𝓡 4) (M := M) g)
    (continuous_subtype_val : Continuous (Subtype.val : K → M))
    (MeasurableEmbedding.subtype_coe hK.measurableSet)
  let W := Classical.choice (Whitney.nonempty_data (EuclideanSpace ℝ (Fin 4)) M)
  let WY := Classical.choice (Whitney.nonempty_data (EuclideanSpace ℝ (Fin 3)) Y)
  let χ := coreCutoff (Y := Y) ε
  have hχV : tsupport χ ⊆ univ ×ˢ Ioo (-ε) ε := coreCutoff_tsupport hε
  have hχ : tsupport χ ⊆ c.source := hχV.trans hsrc
  have hχU : ∀ p ∈ univ ×ˢ Ioo (-(ε/4)) (ε/4), χ p = 1 := coreCutoff_eq_one hε
  have hc : IsometricNeckOn c h oY g o (univ ×ˢ Ioo (-ε) ε) := by
    refine ⟨hiso,?_⟩
    intro p hp hV
    exact NeckDouble.neck_orientation_extend hε hsrc h oY o hor p.1 p.2 hV.2
  let Hs := productNeckHeatSide W g o h oY c χ hχ K WY hEnorm
    hε hsrc hside hfr hc hχV hχU
  let Hs' := productNeckHeatSide W g o.opposite h oY.opposite c χ hχ K WY hEnorm
    hε hsrc hside hfr hc.opposite hχV hχU
  have ht : (1/16 : ℝ) ∈ Ioo 0 (1/8) := by norm_num
  have hτ : (1/16 : ℝ) ∈ Ioo 0 (Hs.T/2) := by
    change (1/16 : ℝ) ∈ Ioo 0 ((1/4)/2)
    norm_num
  have hτT : (1/16 : ℝ) ∈ Ioo 0 Hs.T := by
    change (1/16 : ℝ) ∈ Ioo 0 (1/4)
    norm_num
  have hτ' : (1/16 : ℝ) ∈ Ioo 0 (Hs'.T/2) := by
    change (1/16 : ℝ) ∈ Ioo 0 ((1/4)/2)
    norm_num
  have hτT' : (1/16 : ℝ) ∈ Ioo 0 Hs'.T := by
    change (1/16 : ℝ) ∈ Ioo 0 (1/4)
    norm_num
  have hint := productNeckHeatSide_intertwined W g o h oY c χ hχ K WY hEnorm
    hε hsrc hside hfr hc hχV hχU ht hτT
  have hint' := productNeckHeatSide_intertwined W g o.opposite h oY.opposite c χ hχ K WY hEnorm
    hε hsrc hside hfr hc.opposite hχV hχU ht hτT'
  let A := productNeckHeatSide_a4 W g o h oY c χ hχ K WY hEnorm
    hε hsrc hside hfr hc hχV hχU
  let A' := (productNeckHeatSide_a4 W g o.opposite h oY.opposite c χ hχ K WY hEnorm
    hε hsrc hside hfr hc.opposite hχV hχU).congrI
    (setIntegral_signatureDensity_opposite g o K)
  exact boundarySignature_productNeck c hε hsrc hK hside hfr C hC g o h oY hor hiso
    WY Hs Hs' hτ hτT hτ' hτT' hint hint' A A'
    (productNeckHeatSide_index_link W g o h oY c χ hχ K WY hEnorm
      hε hsrc hside hfr hc hχV hχU C hC ht hτT hτT')

end IndexTheory.B08
end
