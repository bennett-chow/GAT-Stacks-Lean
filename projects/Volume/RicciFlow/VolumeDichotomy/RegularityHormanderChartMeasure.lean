/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityHormanderFixedAdjoint
import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
import Mathlib.MeasureTheory.Measure.Prod

/-! # Local L¹ pullback through the actual fixed q-chart density -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def regularityHormanderChartInverseOn (α : M) (Ω : Set E) (y : E) : M := by
  classical
  exact if y ∈ Ω then (extChartAt 𝓘(ℝ, E) α).symm y else α

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] in
private theorem regularityHormanderChartInverseOn_measurable
    (α : M) {Ω : Set E} (hΩ : MeasurableSet Ω)
    (hs : Ω ⊆ (extChartAt 𝓘(ℝ, E) α).target) :
    Measurable (regularityHormanderChartInverseOn α Ω) := by
  classical
  convert ((continuousOn_extChartAt_symm α).mono hs).measurable_piecewise
    (continuousOn_const : ContinuousOn (fun _ : E => α) Ωᶜ) hΩ using 1
  funext y
  by_cases hy : y ∈ Ω <;> simp [regularityHormanderChartInverseOn,Set.piecewise,hy]

/-- The unweighted coordinate measure on a precompact chart part is
dominated by a finite multiple of the fixed q-volume on its actual inverse
image. The constant is derived from the positive smooth chart density. -/
private theorem regularityHormander_chart_inverse_domination
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M) {Ω : Set E}
    (hΩ : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ (extChartAt 𝓘(ℝ, E) α).target) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      ((modelHaar (E := E)).restrict Ω).map (regularityHormanderChartInverseOn α Ω) ≤
        c • (riemannianVolumeMeasure 𝓘(ℝ, E) M q).restrict
          ((extChartAt 𝓘(ℝ, E) α).symm '' closure Ω) := by
  let e := extChartAt 𝓘(ℝ, E) α
  let σ := chartDensityOnE q α
  let K := e.symm '' closure Ω
  have hK : IsCompact K := hΩc.image_of_continuousOn ((continuousOn_extChartAt_symm α).mono hΩs)
  have hKs : K ⊆ (chartAt E α).source := by
    rintro x ⟨y,hy,rfl⟩
    simpa only [e,extChartAt_source] using e.map_target (hΩs hy)
  obtain ⟨hσ,hσpos⟩ := regularityHormander_fixed_chart_density q α
  obtain ⟨B,hB⟩ := hΩc.bddAbove_image
    ((hσ.continuousOn.mono hΩs).inv₀ (fun y hy => (hσpos y (hΩs hy)).ne'))
  let C := max B 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right B 1)
  have hc0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  have hc : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : Ω ⊆ e.target := subset_closure.trans hΩs
  let d := fun y => ENNReal.ofReal (σ y)
  have hdom : (modelHaar (E := E)).restrict Ω ≤
      ENNReal.ofReal C • (((modelHaar (E := E)).restrict e.target).withDensity d) := by
    calc
      _ = ((modelHaar (E := E)).restrict e.target).withDensity (Ω.indicator (fun _ => 1)) := by
        rw [withDensity_indicator hΩ,withDensity_const,one_smul,
          Measure.restrict_restrict_of_subset hsub]
      _ ≤ ((modelHaar (E := E)).restrict e.target).withDensity (ENNReal.ofReal C • d) := by
        apply withDensity_mono
        filter_upwards [] with y
        by_cases hy : y ∈ Ω
        · rw [indicator_of_mem hy]
          have hb : (σ y)⁻¹ ≤ C := (hB ⟨y,subset_closure hy,rfl⟩).trans (le_max_left B 1)
          have hr : (1 : ℝ) ≤ C*σ y := (inv_le_iff_one_le_mul₀ (hσpos y (hsub hy))).mp hb
          have hh := ENNReal.ofReal_le_ofReal hr
          rw [ENNReal.ofReal_one,ENNReal.ofReal_mul hC.le] at hh
          exact hh
        · rw [indicator_of_notMem hy]
          exact zero_le
      _ = _ := withDensity_smul' _ _ hc
  have hm : AEMeasurable e.symm (((modelHaar (E := E)).restrict e.target).withDensity d) :=
    (aemeasurable_extChartAt_symm_restrict_target (I := 𝓘(ℝ, E)) α).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hmap := Measure.map_mono_of_aemeasurable hdom ((aemeasurable_smul_measure_iff hc0).2 hm)
  rw [Measure.map_smul _ hm] at hmap
  have heq : ((modelHaar (E := E)).restrict Ω).map (regularityHormanderChartInverseOn α Ω) =
      ((modelHaar (E := E)).restrict Ω).map e.symm := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem hΩ] with y hy
    exact ite_eq_left hy
  have hInv := regularityHormanderChartInverseOn_measurable α hΩ hsub
  have hae : ∀ᵐ x ∂(((modelHaar (E := E)).restrict Ω).map
      (regularityHormanderChartInverseOn α Ω)), x ∈ K := by
    apply (ae_map_iff hInv.aemeasurable hK.measurableSet).2
    filter_upwards [ae_restrict_mem hΩ] with y hy
    dsimp only [regularityHormanderChartInverseOn]
    rw [ite_eq_left hy]
    exact ⟨y,subset_closure hy,rfl⟩
  refine ⟨ENNReal.ofReal C,hc0,hc,?_⟩
  calc
    _ = (((modelHaar (E := E)).restrict Ω).map
        (regularityHormanderChartInverseOn α Ω)).restrict K :=
      (Measure.restrict_eq_self_of_ae_mem hae).symm
    _ ≤ (ENNReal.ofReal C • chartLocalMeasure q α).restrict K := by
      apply Measure.restrict_mono Subset.rfl
      rw [heq]
      exact hmap
    _ = _ := by
      rw [Measure.restrict_smul,
        ← riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict q α hK hKs]

/-- Genuine native local L¹ gives unweighted coordinate L¹ on every
precompact coordinate cylinder. No row derivatives or energy estimates enter. -/
theorem regularityHormander_chart_integrable_on_cylinder
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M) {u : ℝ → M → ℝ} {J T : Set ℝ} {O : Set M}
    (hu : LocallyIntegrableOn (uncurry u) (J ×ˢ O)
      ((volume : Measure ℝ).prod (riemannianVolumeMeasure 𝓘(ℝ, E) M q)))
    (hT : IsCompact T) (hTJ : T ⊆ J) {Ω : Set E} (hΩ : MeasurableSet Ω)
    (hΩc : IsCompact (closure Ω)) (hΩs : closure Ω ⊆ (extChartAt 𝓘(ℝ, E) α).target)
    (hΩO : MapsTo (extChartAt 𝓘(ℝ, E) α).symm (closure Ω) O) :
    IntegrableOn (fun p : ℝ × E => u p.1 ((extChartAt 𝓘(ℝ, E) α).symm p.2)) (T ×ˢ Ω)
      ((volume : Measure ℝ).prod (modelHaar (E := E))) := by
  let K := (extChartAt 𝓘(ℝ, E) α).symm '' closure Ω
  have hK : IsCompact K := hΩc.image_of_continuousOn ((continuousOn_extChartAt_symm α).mono hΩs)
  have hKO : K ⊆ O := by rintro x ⟨y,hy,rfl⟩; exact hΩO hy
  have hi := hu.integrableOn_compact_subset (prod_mono hTJ hKO) (hT.prod hK)
  let ν := riemannianVolumeMeasure 𝓘(ℝ, E) M q
  have : SigmaFinite ν := riemannianVolumeMeasure_sigmaFinite q
  have hip : Integrable (uncurry u) ((volume.restrict T).prod (ν.restrict K)) := by
    rw [Measure.prod_restrict]
    exact hi
  obtain ⟨c,hc0,hc,hdom⟩ := regularityHormander_chart_inverse_domination q α hΩ hΩc hΩs
  have hsub : Ω ⊆ (extChartAt 𝓘(ℝ, E) α).target := subset_closure.trans hΩs
  have hInv := regularityHormanderChartInverseOn_measurable α hΩ hsub
  let F := Prod.map (id : ℝ → ℝ) (regularityHormanderChartInverseOn α Ω)
  have hFm : Measurable F := measurable_id.prodMap hInv
  have hmap : ((volume.restrict T).prod ((modelHaar (E := E)).restrict Ω)).map F =
      (volume.restrict T).prod (((modelHaar (E := E)).restrict Ω).map
        (regularityHormanderChartInverseOn α Ω)) := by
    simpa only [Measure.map_id] using
      (Measure.map_prod_map (volume.restrict T) ((modelHaar (E := E)).restrict Ω)
        measurable_id hInv).symm
  have hprod : ((volume.restrict T).prod ((modelHaar (E := E)).restrict Ω)).map F ≤
      c • ((volume.restrict T).prod (ν.restrict K)) := by
    rw [hmap,← Measure.prod_smul_right]
    exact Measure.prod_mono le_rfl hdom
  have hp := ((hip.smul_measure hc).mono_measure hprod).comp_measurable hFm
  rw [Measure.prod_restrict] at hp
  apply hp.congr
  filter_upwards [ae_restrict_mem (hT.measurableSet.prod hΩ)] with p hp
  change u p.1 (regularityHormanderChartInverseOn α Ω p.2) = _
  dsimp only [regularityHormanderChartInverseOn]
  rw [ite_eq_left hp.2]

/-- Local integrability of the genuine weak field is preserved in every
actual chart, after removing the smooth positive fixed reference density.
This conclusion needs no continuity of the weak field. -/
theorem regularityHormander_chart_locallyIntegrableOn
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M) {u : ℝ → M → ℝ}
    {J : Set ℝ} {O : Set M} (hJ : IsOpen J)
    (hu : LocallyIntegrableOn (uncurry u) (J ×ˢ O)
      ((volume : Measure ℝ).prod (riemannianVolumeMeasure 𝓘(ℝ, E) M q)))
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩs : Ω ⊆ (extChartAt 𝓘(ℝ, E) α).target)
    (hΩO : MapsTo (extChartAt 𝓘(ℝ, E) α).symm Ω O) :
    LocallyIntegrableOn
      (fun p : ℝ × E => u p.1 ((extChartAt 𝓘(ℝ, E) α).symm p.2)) (J ×ˢ Ω)
      ((volume : Measure ℝ).prod (modelHaar (E := E))) := by
  intro p hp
  obtain ⟨T,hTp,hT,hTJ⟩ := exists_mem_nhds_isCompact_mapsTo
    (continuous_id : Continuous (id : ℝ → ℝ)) (hJ.mem_nhds hp.1)
  obtain ⟨K,hKp,hK,hKΩ⟩ := exists_mem_nhds_isCompact_mapsTo
    (continuous_id : Continuous (id : E → E)) (hΩ.mem_nhds hp.2)
  have hKΩs : K ⊆ Ω := hKΩ
  have hcl : closure (interior K) ⊆ K := closure_minimal interior_subset hK.isClosed
  have hIc : IsCompact (closure (interior K)) := hK.of_isClosed_subset isClosed_closure hcl
  have hy : interior K ∈ 𝓝 p.2 := isOpen_interior.mem_nhds
    (mem_interior_iff_mem_nhds.mpr hKp)
  refine ⟨T ×ˢ interior K,mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hTp hy),?_⟩
  exact regularityHormander_chart_integrable_on_cylinder q α hu hT hTJ
    isOpen_interior.measurableSet hIc (hcl.trans (hKΩs.trans hΩs))
    (hΩO.mono_left (hcl.trans hKΩs))

end RicciFlow.VolumeDichotomy
