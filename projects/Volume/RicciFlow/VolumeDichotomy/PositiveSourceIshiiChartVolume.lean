/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceIshiiLocality
import RicciFlow.Analysis.Parabolic.RiemannianWeakOperator

/-! # Forced coordinate distributions against the actual evolving chart volume -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] in
private theorem positiveSourceIshii_chart_adjoint_extension
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {a b : ℝ} (hab : a < b)
    (hflow : IsRicciFlowOn G (Icc a b)) {ψ : ℝ → M → ℝ}
    (hψ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry ψ))
    (hψs : tsupport (uncurry ψ) ⊆ Ioo a b ×ˢ univ) (α : M)
    {φ : ℝ × E → ℝ} (hφs : tsupport φ ⊆ Ioo a b ×ˢ (extChartAt 𝓘(ℝ, E) α).target)
    (hφeq : ∀ t y, y ∈ (extChartAt 𝓘(ℝ, E) α).target →
      φ (t, y) = ψ t ((extChartAt 𝓘(ℝ, E) α).symm y)) (p : ℝ × E) :
    let ρ := fun q : ℝ × E => chartDensityOnE (G q.1) α q.2
    positiveSourceIshiiCoordinateAdjoint G α (fun q => ρ q*φ q) p =
      -(extChartAt 𝓘(ℝ, E) α).target.indicator (fun y =>
        chartDensity (G p.1) α ((extChartAt 𝓘(ℝ, E) α).symm y)*
          positiveSourceIshiiWeakOperator G ψ p.1 ((extChartAt 𝓘(ℝ, E) α).symm y)) p.2 := by
  intro ρ
  let Ω := Ioo a b ×ˢ (extChartAt 𝓘(ℝ, E) α).target
  have hΩ : IsOpen Ω := isOpen_Ioo.prod (isOpen_extChartAt_target α)
  by_cases hp : p ∈ Ω
  · have he : φ =ᶠ[𝓝 p] fun q => ψ q.1 ((extChartAt 𝓘(ℝ, E) α).symm q.2) := by
      filter_upwards [hΩ.mem_nhds hp] with q hq
      exact hφeq q.1 q.2 hq.2
    have heρ : (fun q => ρ q*φ q) =ᶠ[𝓝 p]
        (fun q => ρ q*ψ q.1 ((extChartAt 𝓘(ℝ, E) α).symm q.2)) := by
      filter_upwards [he] with q hq
      rw [hq]
    rw [positiveSourceIshiiCoordinateAdjoint_congr G α heρ,
      positiveSourceIshii_density_adjoint_eq hab hflow hψ.contMDiffOn α hp,indicator_of_mem hp.2]
    dsimp only [ρ,chartDensityOnE,positiveSourceIshiiWeakOperator]
    ring
  · have hs : tsupport (fun q => ρ q*φ q) ⊆ Ω := tsupport_mul_subset_right.trans hφs
    rw [positiveSourceIshiiCoordinateAdjoint_eq_zero G α (fun h => hp (hs h))]
    by_cases hy : p.2 ∈ (extChartAt 𝓘(ℝ, E) α).target
    · have hnt : p.1 ∉ Ioo a b := fun ht => hp ⟨ht,hy⟩
      have hn : (p.1,(extChartAt 𝓘(ℝ, E) α).symm p.2) ∉ tsupport (uncurry ψ) :=
        fun h => hnt (hψs h).1
      have hnW : (p.1,(extChartAt 𝓘(ℝ, E) α).symm p.2) ∉
          tsupport (uncurry (positiveSourceIshiiWeakOperator G ψ)) :=
        fun h => hn (positiveSourceIshiiWeakOperator_support G ψ h)
      have hzero := image_eq_zero_of_notMem_tsupport (f := uncurry
        (positiveSourceIshiiWeakOperator G ψ)) hnW
      change positiveSourceIshiiWeakOperator G ψ p.1
        ((extChartAt 𝓘(ℝ, E) α).symm p.2) = 0 at hzero
      rw [indicator_of_mem hy,hzero]
      ring
    · rw [indicator_of_notMem hy,neg_zero]

/-- On a chart-supported genuine test, Euclidean Ishii gives the actual
moving-volume weak form with independent continuous forcing. Product Fubini
derives and retains both spatial and time integrability for both terms. -/
theorem positiveSourceIshii_chart_weak_form
    (hIshii : EuclideanIshiiSupersolutionStatement (E := E))
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {a b : ℝ} (hab : a < b)
    (hflow : IsRicciFlowOn G (Icc a b)) {V B : ℝ → M → ℝ}
    (hV : ContinuousOn (uncurry V) (Ioo a b ×ˢ univ))
    (hB : ContinuousOn (uncurry B) (Ioo a b ×ˢ univ))
    (hvis : ViscosityHeatSupersolutionOn G V B (Ioo a b)) (α : M)
    {ψ : ℝ → M → ℝ} (hψ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry ψ))
    (hψc : HasCompactSupport (uncurry ψ))
    (hψs : tsupport (uncurry ψ) ⊆ Ioo a b ×ˢ (chartAt E α).source) (hψ0 : ∀ t x, 0 ≤ ψ t x) :
    (∀ᵐ t ∂volume, Integrable (fun x => V t x*positiveSourceIshiiWeakOperator G ψ t x)
      (riemannianVolumeMeasure 𝓘(ℝ, E) M (G t))) ∧
    Integrable (fun t => ∫ x, V t x*positiveSourceIshiiWeakOperator G ψ t x
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) volume ∧
    (∀ᵐ t ∂volume, Integrable (fun x => B t x*ψ t x) (riemannianVolumeMeasure 𝓘(ℝ, E) M (G t))) ∧
    Integrable (fun t => ∫ x, B t x*ψ t x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) volume ∧
    (∫ t, ∫ x, V t x*positiveSourceIshiiWeakOperator G ψ t x
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) +
      (∫ t, ∫ x, B t x*ψ t x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) ≤ 0 := by
  classical
  have hψext : tsupport (uncurry ψ) ⊆ Ioo a b ×ˢ (extChartAt 𝓘(ℝ, E) α).source := by
    simpa only [extChartAt_source] using hψs
  have hψtime := hψs.trans (prod_mono Subset.rfl (subset_univ _))
  obtain ⟨φ,hφ,hφc,hφs,hφeq⟩ :=
    RicciFlow.Geometry.Coordinates.exists_contDiff_compact_chart_representative α hψ hψc hψext
  let Ω := Ioo a b ×ˢ (extChartAt 𝓘(ℝ, E) α).target
  have hΩ : IsOpen Ω := isOpen_Ioo.prod (isOpen_extChartAt_target α)
  let ρ := fun q : ℝ × E => chartDensityOnE (G q.1) α q.2
  let weightedTest := fun q => ρ q*φ q
  have hG := (hflow.locallySmooth a ⟨le_rfl,hab.le⟩ b ⟨hab.le,le_rfl⟩ hab.le).metricFamilySmoothOn
    hab.le
  have hρ : ContDiffOn ℝ ∞ ρ Ω := chartDensityOnE_family_contDiffOn hG (fun _ ht => ht) α
  have hweightedTest : ContDiff ℝ ∞ weightedTest := (hρ.mul
    hφ.contDiffOn).contDiff_of_tsupport_subset hΩ
    (tsupport_mul_subset_right.trans hφs)
  have hweightedTestc : HasCompactSupport weightedTest := hφc.mul_left
  have hweightedTests : tsupport weightedTest ⊆ Ω := tsupport_mul_subset_right.trans hφs
  have hweightedTest0 (p : ℝ × E) : 0 ≤ weightedTest p := by
    by_cases hp : p ∈ Ω
    · have hr : 0 < ρ p := chartDensity_pos (G p.1) α
        (extChartAt_symm_mem_trivializationAt_baseSet α hp.2)
      have hf : 0 ≤ φ p := by rw [hφeq p.1 p.2 hp.2]; exact hψ0 _ _
      exact mul_nonneg hr.le hf
    · rw [image_eq_zero_of_notMem_tsupport (f := weightedTest) (fun h => hp (hweightedTests h))]
  have hcoord := positiveSourceIshii_chart_distribution hIshii hab hflow hV hB hvis α
    hweightedTest hweightedTestc hweightedTests hweightedTest0
  have hc : ContinuousOn (fun p : ℝ × E => (p.1,(extChartAt 𝓘(ℝ, E) α).symm p.2)) Ω :=
    continuousOn_fst.prodMk ((continuousOn_extChartAt_symm α).comp continuousOn_snd (fun _ hp =>
      hp.2))
  have hVloc := (hV.comp hc (fun _ hp => ⟨hp.1,mem_univ _⟩)).locallyIntegrableOn
    (μ := volume.prod (modelHaar (E := E))) hΩ.measurableSet
  have hBloc := (hB.comp hc (fun _ hp => ⟨hp.1,mem_univ _⟩)).locallyIntegrableOn
    (μ := volume.prod (modelHaar (E := E))) hΩ.measurableSet
  obtain ⟨hA,hβ⟩ := positiveSourceIshii_coefficients_smooth hab hflow α
  have hVi : Integrable (fun p => V p.1 ((extChartAt 𝓘(ℝ, E) α).symm p.2)*
      positiveSourceIshiiCoordinateAdjoint G α weightedTest p) (volume.prod (modelHaar (E := E)))
        := by
    have hi := (RicciFlow.Analysis.integral_parabolic_adjoint_of_compact_test hΩ hVloc
      (fun i j => (hA i j).of_le (by simp)) (fun k => (hβ k).of_le (by norm_num))
      (fun i => (0,chartModelBasis E i)) (fun j => (0,chartModelBasis E j)) (1,0) 0
      (hweightedTest.of_le (by simp)) hweightedTestc hweightedTests).1
    simpa only [positiveSourceIshiiCoordinateAdjoint,zero_mul,sub_zero,
      Function.comp_def, Function.uncurry] using hi
  have hBi : Integrable (fun p => B p.1 ((extChartAt 𝓘(ℝ, E) α).symm p.2)*weightedTest p)
      (volume.prod (modelHaar (E := E))) :=
    hBloc.integrable_smul_right_of_hasCompactSupport hweightedTest.continuous hweightedTestc
      hweightedTests
  let fV := fun t x => V t x*positiveSourceIshiiWeakOperator G ψ t x
  let fB := fun t x => B t x*ψ t x
  let K := Prod.snd '' tsupport (uncurry ψ)
  have hK : IsCompact K := hψc.image continuous_snd
  have hKs : K ⊆ (extChartAt 𝓘(ℝ, E) α).source := by
    rintro x ⟨p,hp,rfl⟩
    exact (hψext hp).2
  have hrows (f : ℝ → M → ℝ) (hf : tsupport (uncurry f) ⊆ tsupport (uncurry ψ)) :
      ∀ t, HasCompactSupport (f t) ∧ tsupport (f t) ⊆ (extChartAt 𝓘(ℝ, E) α).source := by
    intro t
    have hs : tsupport (f t) ⊆ K := by
      intro x hx
      have hp := tsupport_comp_subset_preimage (uncurry f) (continuous_const.prodMk
        continuous_id) hx
      exact ⟨(t,x),hf hp,rfl⟩
    exact ⟨hK.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hKs⟩
  have hrV := hrows fV (tsupport_mul_subset_right.trans (positiveSourceIshiiWeakOperator_support
    G ψ))
  have hrB := hrows fB tsupport_mul_subset_right
  let FV := fun p : ℝ × E => (extChartAt 𝓘(ℝ, E) α).target.indicator
    (fun y => chartDensity (G p.1) α ((extChartAt 𝓘(ℝ, E) α).symm y)*
      fV p.1 ((extChartAt 𝓘(ℝ, E) α).symm y)) p.2
  let FB := fun p : ℝ × E => (extChartAt 𝓘(ℝ, E) α).target.indicator
    (fun y => chartDensity (G p.1) α ((extChartAt 𝓘(ℝ, E) α).symm y)*
      fB p.1 ((extChartAt 𝓘(ℝ, E) α).symm y)) p.2
  have heV (p : ℝ × E) : V p.1 ((extChartAt 𝓘(ℝ, E) α).symm p.2)*
      positiveSourceIshiiCoordinateAdjoint G α weightedTest p = -FV p := by
    rw [positiveSourceIshii_chart_adjoint_extension hab hflow hψ hψtime α hφs hφeq]
    by_cases hy : p.2 ∈ (extChartAt 𝓘(ℝ, E) α).target
    · simp only [FV,indicator_of_mem hy,fV]; ring
    · simp only [FV,indicator_of_notMem hy,neg_zero,mul_zero]
  have heB (p : ℝ × E) : B p.1 ((extChartAt 𝓘(ℝ, E) α).symm p.2)*weightedTest p = FB p := by
    by_cases hy : p.2 ∈ (extChartAt 𝓘(ℝ, E) α).target
    · simp only [FB,indicator_of_mem hy,fB,weightedTest,ρ,chartDensityOnE,
        hφeq p.1 p.2 hy,Function.uncurry]; ring
    · have hz : φ p = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hφs h).2)
      simp only [FB,indicator_of_notMem hy,weightedTest,hz,mul_zero]
  have hFVi : Integrable FV (volume.prod (modelHaar (E := E))) :=
    hVi.neg.congr (ae_of_all _ fun p => by
      simp only [Pi.neg_apply]
      rw [heV, neg_neg])
  have hFBi : Integrable FB (volume.prod (modelHaar (E := E))) := hBi.congr (ae_of_all _ heB)
  have hv := RicciFlow.Analysis.integral_family_eq_chartDensity volume G α fV
    (fun t => (hrV t).1) (fun t => (hrV t).2) hFVi
  have hb := RicciFlow.Analysis.integral_family_eq_chartDensity volume G α fB
    (fun t => (hrB t).1) (fun t => (hrB t).2) hFBi
  refine ⟨hv.1,hv.2.1,hb.1,hb.2.1,?_⟩
  rw [hv.2.2,hb.2.2]
  rw [integral_sub hVi hBi,integral_congr_ae (ae_of_all _ heV),integral_neg,
    integral_congr_ae (ae_of_all _ heB)] at hcoord
  linarith

end RicciFlow.VolumeDichotomy
