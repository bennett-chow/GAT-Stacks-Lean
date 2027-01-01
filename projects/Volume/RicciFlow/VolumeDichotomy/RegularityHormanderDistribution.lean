/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityHormanderChartMeasure
import RicciFlow.VolumeDichotomy.RegularityHormanderTest
import RicciFlow.VolumeDichotomy.RegularityHormanderEuclidean
import RicciFlow.Analysis.Parabolic.RiemannianWeakOperator

/-! # Genuine fixed-volume distributional solutions in actual coordinates -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem regularityHormander_compact_product_integrable
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    (μ : Measure X) {U K : Set X} (hK : IsCompact K) (hKU : K ⊆ U)
    {u A : X → ℝ} (hu : LocallyIntegrableOn u U μ) (hA : ContinuousOn A K)
    (hz : ∀ z ∉ K, A z = 0) : Integrable (fun z => u z*A z) μ := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hA
  have hi := (hu.integrableOn_compact_subset hKU hK).mul_bdd
    (hA.aestronglyMeasurable hK.measurableSet) (ae_restrict_of_forall_mem hK.measurableSet hB)
  exact IntegrableOn.integrable_of_forall_notMem_eq_zero (s := K) hi
    (fun z h => by rw [hz z h,mul_zero])

/-- A native genuine distributional heat equation gives a genuine
Euclidean equation for the actual chart pullback. Both local integrability
and every coordinate compact test are transported; no solution derivatives
or continuity are inserted. -/
theorem DistributionalHeatEquationOn.regularityHormander_coordinate_equation
    {q : SmoothRiemannianMetric 𝓘(ℝ, E) M} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {u : ℝ → M → ℝ} {J : Set ℝ} {O : Set M}
    (hweak : DistributionalHeatEquationOn q G u J O) (hJ : IsOpen J)
    (hG : LocallySmoothOn G J) (α : M) {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩs : Ω ⊆ (extChartAt 𝓘(ℝ, E) α).target)
    (hΩO : MapsTo (extChartAt 𝓘(ℝ, E) α).symm Ω O) :
    RegularityHormanderEuclideanEquation
      (fun p => positiveSourceIshiiPrincipal G α p) (fun p => positiveSourceIshiiDrift G α p)
      (fun p => u p.1 ((extChartAt 𝓘(ℝ, E) α).symm p.2)) (J ×ˢ Ω) := by
  classical
  let e := extChartAt 𝓘(ℝ, E) α
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M q
  have : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite q
  have hloc := regularityHormander_chart_locallyIntegrableOn q α hJ hweak.1 hΩ hΩs hΩO
  refine ⟨hloc,?_⟩
  intro ψ hψ hψc hψs
  let φ := regularityHormanderNativeTest q α ψ
  obtain ⟨hφ,hφc,hφsupport,hφeq⟩ := regularityHormanderNativeTest_data q α hψ hψc
    (hψs.trans (prod_mono Subset.rfl hΩs))
  have hφs : tsupport (uncurry φ) ⊆ J ×ˢ O := by
    rintro p hp
    obtain ⟨z,hz,rfl⟩ := hφsupport hp
    exact ⟨(hψs hz).1,hΩO (hψs hz).2⟩
  have hφchart : tsupport (uncurry φ) ⊆ J ×ˢ e.source := by
    rintro p hp
    obtain ⟨z,hz,rfl⟩ := hφsupport hp
    exact ⟨(hψs hz).1,e.map_target (hΩs (hψs hz).2)⟩
  let W := fun t x => deriv (fun s => φ s x) t + regularityFixedVolumeAdjoint q (G t) (φ t) x
  let f := fun t x => u t x*W t x
  have hWzero {z : ℝ × M} (hz : z ∉ tsupport (uncurry φ)) : W z.1 z.2 = 0 := by
    have hh := regularity_heat_test_operators_zero_off_tsupport q G φ hz
    exact by dsimp only [W]; rw [hh.2.1,hh.2.2,zero_add]
  have hfs : tsupport (uncurry f) ⊆ tsupport (uncurry φ) := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    by_contra hn
    exact hz (by
      change u z.1 z.2 * W z.1 z.2 = 0
      rw [hWzero hn,mul_zero])
  have hfzero {z : ℝ × M} (hz : z ∉ J ×ˢ O) : f z.1 z.2 = 0 :=
    image_eq_zero_of_notMem_tsupport (f := uncurry f) (fun h => hz (hφs (hfs h)))
  have hcoef := regularity_heat_test_operators_continuousOn q G hJ hG hφ
  have hfi : Integrable (uncurry f) (volume.prod μ) :=
    regularityHormander_compact_product_integrable (volume.prod μ) hφc hφs hweak.1
      ((hcoef.1.add hcoef.2).mono (hφs.trans (prod_mono Subset.rfl (subset_univ _))))
      (fun z hz => hWzero hz)
  let F := fun p : ℝ × E => e.target.indicator
    (fun y => chartDensity q α (e.symm y)*f p.1 (e.symm y)) p.2
  have he (p : ℝ × E) : u p.1 (e.symm p.2)*positiveSourceIshiiCoordinateAdjoint G α ψ p = -F p := by
    by_cases hp : p ∈ J ×ˢ e.target
    · have hgerm : ψ =ᶠ[𝓝 p] fun z => chartDensityOnE q α z.2*φ z.1 (e.symm z.2) := by
        filter_upwards [(hJ.prod (isOpen_extChartAt_target α)).mem_nhds hp] with z hz
        exact (hφeq z.1 z.2 hz.2).symm
      rw [positiveSourceIshiiCoordinateAdjoint_congr G α hgerm,
        regularityHormander_fixed_density_chart_adjoint q G hJ hG hφ.contMDiffOn α hp]
      dsimp only [F,f,W,chartDensityOnE]
      rw [indicator_of_mem hp.2]
      ring
    · have hψout : p ∉ tsupport ψ := fun h => hp
        ⟨(hψs h).1,hΩs (hψs h).2⟩
      rw [positiveSourceIshiiCoordinateAdjoint_eq_zero G α hψout,mul_zero]
      by_cases hy : p.2 ∈ e.target
      · have ht : p.1 ∉ J := fun ht => hp ⟨ht,hy⟩
        have hzero : f p.1 (e.symm p.2) = 0 := hfzero (z := (p.1,e.symm p.2)) (fun h => ht h.1)
        simp only [F,indicator_of_mem hy,hzero,mul_zero,neg_zero]
      · simp only [F,indicator_of_notMem hy,neg_zero]
  have hψAdjInt : Integrable (fun p : ℝ × E =>
      u p.1 (e.symm p.2)*positiveSourceIshiiCoordinateAdjoint G α ψ p)
      (volume.prod (modelHaar (E := E))) := by
    by_cases hJempty : J = ∅
    · have hs : tsupport ψ = ∅ := by simpa only [hJempty,empty_prod,subset_empty_iff] using hψs
      apply (integrable_zero (ℝ × E) ℝ (volume.prod (modelHaar (E := E)))).congr
      filter_upwards [] with p
      rw [positiveSourceIshiiCoordinateAdjoint_eq_zero G α (by rw [hs]; exact notMem_empty _),
        mul_zero]
      rfl
    · obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr hJempty
      obtain ⟨hA,hβ⟩ := regularityHormander_chart_coefficients_smooth G hJ hG ht α
      have hi := (RicciFlow.Analysis.integral_parabolic_adjoint_of_compact_test
        (hJ.prod hΩ) hloc
        (fun i j => ((hA i j).mono (prod_mono Subset.rfl hΩs)).of_le (by simp))
        (fun k => ((hβ k).mono (prod_mono Subset.rfl hΩs)).of_le (by norm_num))
        (fun i => (0,chartModelBasis E i)) (fun j => (0,chartModelBasis E j)) (1,0) 0
        (hψ.of_le (by simp)) hψc hψs).1
      simpa only [positiveSourceIshiiCoordinateAdjoint,zero_mul,sub_zero] using hi
  have hFi : Integrable F (volume.prod (modelHaar (E := E))) :=
    hψAdjInt.neg.congr (ae_of_all _ fun p => by
      change -(u p.1 (e.symm p.2)*positiveSourceIshiiCoordinateAdjoint G α ψ p) = F p
      rw [he]
      exact neg_neg _)
  let K := Prod.snd '' tsupport (uncurry φ)
  have hK : IsCompact K := hφc.image continuous_snd
  have hKs : K ⊆ e.source := by rintro x ⟨z,hz,rfl⟩; exact (hφchart hz).2
  have hrows (t : ℝ) : HasCompactSupport (f t) ∧ tsupport (f t) ⊆ e.source := by
    have hs : tsupport (f t) ⊆ K := by
      intro x hx
      exact ⟨(t,x),hfs (tsupport_comp_subset_preimage (uncurry f)
        (continuous_const.prodMk continuous_id) hx),rfl⟩
    exact ⟨hK.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hKs⟩
  have hchange := RicciFlow.Analysis.integral_family_eq_chartDensity volume (fun _ => q) α f
    (fun t => (hrows t).1) (fun t => (hrows t).2) hFi
  have hnative := hweak.2 φ hφ hφc hφs
  change (∫ z in J ×ˢ O, f z.1 z.2 ∂volume.prod μ) = 0 at hnative
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hfzero hz)] at hnative
  change (∫ z, uncurry f z ∂volume.prod μ) = 0 at hnative
  rw [integral_prod (uncurry f) hfi] at hnative
  change (∫ t, ∫ x, f t x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M q) = 0 at hnative
  rw [hchange.2.2] at hnative
  change (∫ p, F p ∂volume.prod (modelHaar (E := E))) = 0 at hnative
  change (∫ p in J ×ˢ Ω, u p.1 (e.symm p.2)*positiveSourceIshiiCoordinateAdjoint G α ψ p
    ∂volume.prod (modelHaar (E := E))) = 0
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by
    rw [positiveSourceIshiiCoordinateAdjoint_eq_zero G α (fun h => hp (hψs h)),mul_zero]),
    integral_congr_ae (ae_of_all _ he),integral_neg,hnative,neg_zero]

end RicciFlow.VolumeDichotomy
