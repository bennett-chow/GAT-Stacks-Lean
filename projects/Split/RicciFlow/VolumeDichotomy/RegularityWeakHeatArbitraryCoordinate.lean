/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatActualRetainedPatch
import RicciFlow.VolumeDichotomy.RegularityWeakHeatBaireNeighborhood
import RicciFlow.VolumeDichotomy.RegularityWeakHeatInteriorPatch
import RicciFlow.VolumeDichotomy.RegularityWeakHeatSaturatedFamilySupport

/-! # The arbitrary single heat coordinate on its original interior time slab -/
noncomputable section
open Set Filter Function Metric MeasureTheory ProbabilityTheory
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On every compactly buffered chart all bounded saturations and all
moving tests have empty common bad-time set. The interior parabolic
regularity input is used only after establishing the distributional
equation on the complementary cylinders. -/
theorem SingleHeatCoordinateTest.saturated_bad_times_eq_empty
    [MeasurableSpace E] (ν : Measure E) [ν.IsAddHaarMeasure] [SFinite ν]
    (hinterior : SmoothParabolicInteriorRegularityStatement (M := M) ν)
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} (κ : M → Kernel ℝ M)
    (hmin : HasMinimalRescaledPoleKernels hn (fun p t => κ p t)) (p : M)
    {ε r c d : ℝ} {Y : ℝ → M → ℝ} (hY : SingleHeatCoordinateTest hn (fun t => κ p t) ε r Y)
    (hcd : c < d) (hband : Icc c d ⊆ Ioo (-ε⁻¹) (-ε))
    (α : M) {z : E} (χ : ContDiffBump z)
    (houter : closedBall z χ.rOut ⊆ (extChartAt 𝓘(ℝ, E) α).target)
    {C : Set M} (hC : IsCompact C) (hCs : C ⊆ (chartAt E α).source)
    (hsmall : extChartAt 𝓘(ℝ, E) α '' C ⊆ ball z χ.rIn) :
    let q := (r^2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let u := fun t x => r⁻¹*Y (t/q) x
    regularitySaturatedFamilyBadTimes (G 0) G u c d (interior C) = ∅ := by
  intro q G u
  let O := interior C
  let J := Ioo c d
  have hJ := Ioo_subset_Icc_self.trans hband
  have hband' := hband.trans Ioo_subset_Icc_self
  let U := regularitySaturatedFamilySamples (G 0) u J O
  let Q := regularitySaturatedFamilySources (G 0) G u J O
  have hU (i) : ContinuousOn (U i) J :=
    (hY.continuousOn_actual_saturated_family hband' i).mono Ioo_subset_Icc_self
  have hi := SingleHeatCoordinateTest.saturated_family_integrability_on κ hmin p hY
    isOpen_Ioo (isOpen_interior (s := C)) hJ
  have hQ (i) : IntervalIntegrable (Q i) volume c d :=
    regularitySaturatedFamilySources_intervalIntegrable (G 0) G u hcd.le hi i i.2.property.2.2
  have hbase := SingleHeatCoordinateTest.locallyIntegrableOn_unit_coordinate κ hmin p hY
  apply regularitySaturatedFamilyBadTimes_eq_empty_of_retained_patches (G 0) G u hcd hU hQ
  intro S hSc hne hgood
  obtain ⟨V,L,hV,hVc,hit,_,hL⟩ :=
    hY.exists_relative_chart_time_patch hcd hband' α χ houter hC hCs hsmall hne
  refine ⟨V,hV,hit,SingleHeatCoordinateTest.saturated_family_retained_patch κ hmin p hY
    hcd hband' isOpen_interior hSc hVc
    (fun t ht s hs x hx => (hL t ht s hs x (interior_subset hx)).2) ?_⟩
  intro a ha b hb hab hdis
  have hwin : Ioo a b ⊆ Ioo (-ε⁻¹) (-ε) :=
    (Ioo_subset_Ioo ha.1.le hb.2.le).trans hJ
  have hint := SingleHeatCoordinateTest.saturated_family_integrability_on κ hmin p hY
    isOpen_Ioo (isOpen_interior (s := C)) hwin
  apply hY.smooth_on_distributional_patch ν hinterior isOpen_Ioo isOpen_interior hwin
  exact regularitySaturatedFamily_distributional_heat_on_good_gap (G 0) G u ha hb hab hdis hgood
    (hbase.mono_set (prod_mono hwin (subset_univ O))) hint

/-- The literal rescaling of every admissible coordinate is jointly smooth
throughout its strict test slab. No joint derivatives, global moments or
coordinate approximation are assumed. -/
theorem SingleHeatCoordinateTest.interior_contMDiff_of_parabolic_regularity
    [MeasurableSpace E] (ν : Measure E) [ν.IsAddHaarMeasure] [SFinite ν]
    (hinterior : SmoothParabolicInteriorRegularityStatement (M := M) ν)
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} (κ : M → Kernel ℝ M)
    (hmin : HasMinimalRescaledPoleKernels hn (fun p t => κ p t)) (p : M)
    {ε r : ℝ} {Y : ℝ → M → ℝ} (hY : SingleHeatCoordinateTest hn (fun t => κ p t) ε r Y) :
    let q := (r^2)⁻¹
    let u := fun t x => r⁻¹*Y (t/q) x
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry u) (Ioo (-ε⁻¹) (-ε) ×ˢ univ) := by
  intro q u
  rintro ⟨t,x⟩ ⟨ht,_⟩
  obtain ⟨c,hc₁,hct⟩ := exists_between ht.1
  obtain ⟨d,htd,hd₂⟩ := exists_between ht.2
  have hcd := hct.trans htd
  have hband : Icc c d ⊆ Ioo (-ε⁻¹) (-ε) := fun _ h => ⟨hc₁.trans_le h.1,h.2.trans_lt hd₂⟩
  let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
  obtain ⟨χ,C,hC,hx,hsrc,hsmall,houter⟩ := exists_baire_heat_chart_core (E := E) x
  let O := interior C
  have hbad := SingleHeatCoordinateTest.saturated_bad_times_eq_empty ν hinterior κ hmin p hY
    hcd hband x χ houter hC hsrc hsmall
  have hj := Ioo_subset_Icc_self.trans hband
  have hi := SingleHeatCoordinateTest.saturated_family_integrability_on κ hmin p hY
    isOpen_Ioo (isOpen_interior (s := C)) hj
  have hweak := regularitySaturatedFamily_distributional_heat_of_empty_common_support (G 0) G u hcd
    (fun i => hY.continuousOn_actual_saturated_family (hband.trans Ioo_subset_Icc_self) i)
    (fun i => regularitySaturatedFamilySources_intervalIntegrable (G 0) G u hcd.le hi i
      i.2.property.2.2)
    hbad ((SingleHeatCoordinateTest.locallyIntegrableOn_unit_coordinate κ hmin p hY).mono_set
      (prod_mono hj (subset_univ O))) hi
  have hlocal := hY.smooth_on_distributional_patch ν hinterior isOpen_Ioo isOpen_interior hj hweak
  have hnh := (isOpen_Ioo.prod isOpen_interior).mem_nhds (⟨⟨hct,htd⟩,hx⟩ :
    (t,x) ∈ Ioo c d ×ˢ O)
  exact (hlocal.contMDiffAt hnh).contMDiffWithinAt

end RicciFlow.VolumeDichotomy
