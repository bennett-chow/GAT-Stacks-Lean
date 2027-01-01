/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedHeatOnAllPointsOfMetricChart

/-! # Slice limits of a bounded heat density across the cubic deletion -/
noncomputable section
open Set Filter Metric MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open scoped Topology ENNReal ContDiff
namespace RicciFlow.VolumeDichotomy
private abbrev V := EuclideanSpace ℝ (Fin 4)
private abbrev I := Fin (Module.finrank ℝ V)

/-- An assigned kernel density may have arbitrary values on the deleted set.
On each physical slice its regular values have a limit at every interior
point. The construction uses the bounded classical equation off the defect. -/
theorem regular_slice_limit_of_bounded_heat_off_cubic_set
    {Ω : Set (ℝ × V)} (op : IsOpen Ω) {S : Set V} {C R : ℝ} (hR : 0 < R)
    (tube : ∀ r, 0 < r → r < R → volume (thickening r S) < ⊤ ∧
      volume.real (thickening r S) ≤ C * r ^ 3)
    {A : ℝ × V → Matrix I I ℝ}
    {β : ℝ × V → I → ℝ} {c u : ℝ × V → ℝ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω) (sc : ContDiffOn ℝ ∞ c Ω)
    (pos : ∀ z ∈ Ω, (A z).PosDef) (bounded : ∃ B : ℝ, ∀ z ∈ Ω, ‖u z‖ ≤ B)
    (sm : ContDiffOn ℝ ∞ u (Ω \ (Prod.snd ⁻¹' closure S)))
    (eqn : ∀ z ∈ Ω \ (Prod.snd ⁻¹' closure S), chartParabolicResidual A β c u z = 0) :
    ∀ (p : ℝ × V), p ∈ Ω → ∃ a : ℝ,
      Tendsto (fun y => u (p.1,y)) (𝓝[(closure S)ᶜ] p.2) (𝓝 a) := by
  classical
  let D := Ω \ (Prod.snd ⁻¹' closure S)
  have opD : IsOpen D := op.sdiff (isClosed_closure.preimage continuous_snd)
  let v := D.piecewise u 0
  have onD (z) (hz : z ∈ D) : v =ᶠ[𝓝 z] u := by
    filter_upwards [opD.mem_nhds hz] with y hy
    exact piecewise_eq_of_mem _ _ _ hy
  obtain ⟨B,cap⟩ := bounded
  have boundedV (K : Set (ℝ × V)) (_ : IsCompact K) (_ : K ⊆ Ω) :
      ∃ b, ∀ z ∈ K, ‖v z‖ ≤ b := by
    refine ⟨max B 0,fun z _ => ?_⟩
    by_cases hz : z ∈ D
    · have bv : ‖v z‖ ≤ B := (onD z hz).eq_of_nhds.symm ▸ cap z hz.1
      exact bv.trans (le_max_left _ _)
    · simp only [v,piecewise_eq_of_notMem _ _ _ hz,Pi.zero_apply,norm_zero,le_max_iff,le_refl,
        or_true]
  have mv : letI : MeasurableSpace V := borel V
      AEStronglyMeasurable v ((volume : Measure ℝ).prod
        (DifferentialGeometry.Integral.Measure.modelHaar (E := V))) := by
    let : MeasurableSpace V := borel V
    let : BorelSpace V := ⟨rfl⟩
    have mv : Measurable v := sm.continuousOn.measurable_piecewise
      (continuousOn_const (c := (0 : ℝ))) opD.measurableSet
    exact mv.aestronglyMeasurable
  have residual (z : ℝ × V) (hz : z ∈ D) : chartParabolicResidual A β c v z = 0 := by
    have germ := onD z hz
    simpa only [chartParabolicResidual,germ.eq_of_nhds,germ.fderiv_eq (𝕜 := ℝ),
      (germ.fderiv (𝕜 := ℝ)).fderiv_eq] using! eqn z hz
  intro p hp
  obtain ⟨W,w,openW,mem,sub,sw,agree,_,_⟩ :=
    classical_slice_density_across_cubic_spatial_set op hR tube sA sB sc pos mv boundedV
      (sm.congr fun z hz => (onD z hz).eq_of_nhds) residual p hp
  let row (y : V) := (p.1,y)
  have cr : Continuous row := continuous_const.prodMk continuous_id
  have near : row ⁻¹' W ∈ 𝓝 p.2 := cr.continuousAt.preimage_mem_nhds (openW.mem_nhds mem)
  have limit : Tendsto (fun y => w (row y)) (𝓝[(closure S)ᶜ] p.2) (𝓝 (w p)) :=
    ((sw.continuousOn.continuousAt (openW.mem_nhds mem)).comp cr.continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  refine ⟨w p,limit.congr' ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds near,self_mem_nhdsWithin] with y hy outside
  have good : row y ∈ D := ⟨sub hy,outside⟩
  exact (agree ⟨hy,outside⟩).symm.trans (onD _ good).eq_of_nhds

end RicciFlow.VolumeDichotomy
