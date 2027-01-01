/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatChartMass
import RicciFlow.VolumeDichotomy.RegularityChartL2Actual
import RicciFlow.VolumeDichotomy.RegularityWeakHeatEnergyCost

/-! # Local integrability on the physical manifold for every original heat test -/
noncomputable section
open Set Filter Function Metric MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.VolumeDichotomy
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

/-- Transfer integrability from the time-band subtype product to the
ordinary product measure restricted to the same rectangle. -/
theorem integrableOn_time_rectangle_of_subtype
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] {c d : ℝ} {K : Set X}
    {F : ℝ × X → ℝ}
    (hi : Integrable (fun z : Icc c d × X => F (z.1.val,z.2))
      ((volume : Measure (Icc c d)).prod (μ.restrict K))) :
    IntegrableOn F (Icc c d ×ˢ K) ((volume : Measure ℝ).prod μ) := by
  let : IsFiniteMeasure (volume : Measure (Icc c d)) := ⟨by
    rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top⟩
  have htime : MeasurePreserving (Subtype.val : Icc c d → ℝ) volume (volume.restrict (Icc c d)) :=
    measurePreserving_subtype_coe measurableSet_Icc
  have hmap := htime.prod (MeasurePreserving.id (μ.restrict K))
  rw [IntegrableOn,← Measure.prod_restrict]
  exact (hmap.integrable_comp_emb
    ((MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap MeasurableEmbedding.id)).mp hi

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- For each spatial point there is a compact neighborhood on which
the literal coordinate is integrable for the full physical time band
against the fixed Riemannian volume, including after squaring. -/
theorem SingleHeatCoordinateTest.exists_physical_integrable_neighborhood
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} (κ : M → Kernel ℝ M)
    (hmin : HasMinimalRescaledPoleKernels hn (fun p t => κ p t)) (p : M)
    {ε r c d : ℝ} {Y : ℝ → M → ℝ} (hY : SingleHeatCoordinateTest hn (fun t => κ p t) ε r Y)
    (hcd : c < d) (hband : Icc c d ⊆ Icc (-ε⁻¹) (-ε)) (x : M) :
    let q := (r^2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let u := fun t x => r⁻¹*Y (t/q) x
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (G 0)
    ∃ C : Set M, IsCompact C ∧ C ∈ 𝓝 x ∧
      IntegrableOn (uncurry u) (Icc c d ×ˢ C) (volume.prod μ) ∧
      IntegrableOn (fun z : ℝ × M => (u z.1 z.2)^2) (Icc c d ×ˢ C) (volume.prod μ) := by
  intro q G u μ
  obtain ⟨R,hR,hbuffer⟩ := exists_regularity_chart_buffer (E := E) x
  let α := toEuclidean (E := E) (extChartAt 𝓘(ℝ, E) x x)
  obtain ⟨C,B,hC,hCx,hB,hcost⟩ :=
    exists_compact_physical_neighborhood_integral_bound (G 0) x hR hbuffer
  have hchart := SingleHeatCoordinateTest.chart_squared_integral_lt_top
    κ hmin p hY hcd hband x α hR hbuffer
  have hs (t : ℝ) (ht : t ∈ Icc c d) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u t) := by
    have htime : t/q ∈ Icc (-ε⁻¹*r^2) (-ε*r^2) := by
      rw [show t/q = t*r^2 by dsimp only [q]; rw [div_inv_eq_mul]]
      exact ⟨mul_le_mul_of_nonneg_right (hband ht).1 (sq_nonneg _),
        mul_le_mul_of_nonneg_right (hband ht).2 (sq_nonneg _)⟩
    exact contMDiff_const.mul (hY.spatial_smooth _ htime)
  let V := fun z : Icc c d × M => u z.1.val z.2
  have hV : Measurable V := measurable_heat_coordinate_on_band G (Icc c d) u hs
    (fun t ht y => ((hY.unit_tests.1 t (hband ht)).2 y).1)
  let τ := (volume : Measure (Icc c d))
  let : IsFiniteMeasure τ := ⟨by
    rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top⟩
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite _
  let : IsFiniteMeasure (μ.restrict C) := ⟨by simpa using hC.measure_lt_top (μ := μ)⟩
  have h1 : (∫⁻ t : Icc c d, ∫⁻ y in C, ENNReal.ofReal ((u t.val y)^2) ∂μ ∂τ) < ⊤ := by
    have hj := lintegral_mono (μ := τ) fun t : Icc c d =>
      hcost (fun y => ENNReal.ofReal ((u t.val y)^2))
        (ENNReal.measurable_ofReal.comp ((hs t.val t.property).continuous.measurable.pow_const 2))
    apply hj.trans_lt
    rw [lintegral_const_mul' _ _ hB]
    exact ENNReal.mul_lt_top hB.lt_top hchart
  have h2 : Integrable (fun z => V z^2) (τ.prod (μ.restrict C)) := by
    refine ⟨(hV.pow_const 2).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun z => sq_nonneg (V z))).mpr ?_⟩
    exact (lintegral_prod (fun z => ENNReal.ofReal (V z ^ 2))
      (ENNReal.measurable_ofReal.comp (hV.pow_const 2)).aemeasurable).trans_lt h1
  have h3 : Integrable V (τ.prod (μ.restrict C)) := by
    apply ((integrable_const (1 : ℝ)).add h2).mono' hV.aestronglyMeasurable
    exact ae_of_all _ fun z => by
      change ‖V z‖ ≤ 1 + V z ^ 2
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> nlinarith [sq_nonneg (V z+1),sq_nonneg (V z-1),sq_nonneg (V z)]
  exact ⟨C,hC,hCx,integrableOn_time_rectangle_of_subtype μ h3,
    integrableOn_time_rectangle_of_subtype μ h2⟩

/-- The local integrability antecedent of the distributional heat
equation on the open slab, in the actual fixed physical volume. -/
theorem SingleHeatCoordinateTest.locallyIntegrableOn_unit_coordinate
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} (κ : M → Kernel ℝ M)
    (hmin : HasMinimalRescaledPoleKernels hn (fun p t => κ p t)) (p : M)
    {ε r : ℝ} {Y : ℝ → M → ℝ} (hY : SingleHeatCoordinateTest hn (fun t => κ p t) ε r Y) :
    let q := (r^2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let u := fun t x => r⁻¹*Y (t/q) x
    LocallyIntegrableOn (uncurry u) (Ioo (-ε⁻¹) (-ε) ×ˢ univ)
      (volume.prod (riemannianVolumeMeasure 𝓘(ℝ, E) M (G 0))) := by
  intro q G u z hz
  obtain ⟨c,hc1,hc2⟩ := exists_between hz.1.1
  obtain ⟨d,hd1,hd2⟩ := exists_between hz.1.2
  have hcd := hc2.trans hd1
  obtain ⟨C,_,hC,hint,_⟩ := SingleHeatCoordinateTest.exists_physical_integrable_neighborhood
    κ hmin p hY hcd (Icc_subset_Icc hc1.le hd2.le) z.2
  exact ⟨Icc c d ×ˢ C,mem_nhdsWithin_of_mem_nhds
    (prod_mem_nhds (Icc_mem_nhds hc2 hd1) hC),hint⟩

end RicciFlow.VolumeDichotomy
