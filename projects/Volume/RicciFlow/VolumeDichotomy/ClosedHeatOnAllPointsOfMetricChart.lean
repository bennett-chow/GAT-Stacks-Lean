/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedClassicalConjugateEquationAcrossTheSpatialDefect

/-! # The original slice-continuous heat flow is classical across the spatial defect -/
noncomputable section
open Set Filter Metric MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open scoped Topology ENNReal ContDiff
namespace RicciFlow.VolumeDichotomy
private abbrev V := EuclideanSpace ℝ (Fin 4)
private abbrev I := Fin (Module.finrank ℝ V)

private theorem parabolicResidual_congr {A : ℝ × V → Matrix I I ℝ}
    {β : ℝ × V → I → ℝ}
    {c u w : ℝ × V → ℝ} {z : ℝ × V} (germ : u =ᶠ[𝓝 z] w) :
    chartParabolicResidual A β c u z = chartParabolicResidual A β c w z := by
  simp only [chartParabolicResidual,germ.eq_of_nhds,germ.fderiv_eq (𝕜 := ℝ),
    (germ.fderiv (𝕜 := ℝ)).fderiv_eq]

/-- Slice continuity identifies every assigned value of the heat function with the
smooth representative. This includes slices exceptional for spacetime measure. For
a forward heat flow one takes the zeroth-order coefficient to be zero. -/
theorem smooth_heat_function_on_all_points_of_cubic_deletion
    {Ω : Set (ℝ × V)} (op : IsOpen Ω) {S : Set V} {C R : ℝ} (hR : 0 < R)
    (tube : ∀ r, 0 < r → r < R → volume (thickening r S) < ⊤ ∧
      volume.real (thickening r S) ≤ C * r ^ 3)
    {A : ℝ × V → Matrix I I ℝ}
    {β : ℝ × V → I → ℝ} {c u : ℝ × V → ℝ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω) (sc : ContDiffOn ℝ ∞ c Ω)
    (pos : ∀ z ∈ Ω, (A z).PosDef) (bounded : ∃ B : ℝ, ∀ z ∈ Ω, ‖u z‖ ≤ B)
    (slice : ∀ t : ℝ, ContinuousOn (fun x => u (t,x)) (Prod.mk t ⁻¹' Ω))
    (sm : ContDiffOn ℝ ∞ u (Ω \ (Prod.snd ⁻¹' closure S)))
    (eqn : ∀ z ∈ Ω \ (Prod.snd ⁻¹' closure S), chartParabolicResidual A β c u z = 0) :
    ContDiffOn ℝ ∞ u Ω ∧ ∀ z ∈ Ω, chartParabolicResidual A β c u z = 0 := by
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
  have dense : Dense (closure S)ᶜ := volume.dense_of_ae (by
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using closure_null_of_cubic_spatial_tubes hR tube)
  have mv : letI : MeasurableSpace V := borel V
      AEStronglyMeasurable v ((volume : Measure ℝ).prod
        (DifferentialGeometry.Integral.Measure.modelHaar (E := V))) := by
    let : MeasurableSpace V := borel V
    let : BorelSpace V := ⟨rfl⟩
    have mv : Measurable v := sm.continuousOn.measurable_piecewise
      (continuousOn_const (c := (0 : ℝ))) opD.measurableSet
    exact mv.aestronglyMeasurable
  have atPoint (p : ℝ × V) (hp : p ∈ Ω) :
      ContDiffAt ℝ ∞ u p ∧ chartParabolicResidual A β c u p = 0 := by
    obtain ⟨W,w,openW,mem,sub,sw,agree,zero,_⟩ :=
      classical_slice_density_across_cubic_spatial_set op hR tube sA sB sc pos
        mv
        boundedV (sm.congr fun z hz => (onD z hz).eq_of_nhds)
        (fun z hz => (parabolicResidual_congr (onD z hz)).trans (eqn z hz)) p hp
    have equal : EqOn u w W := by
      rintro ⟨t,x⟩ hx
      let T := Prod.mk t ⁻¹' W
      have ct : Continuous (Prod.mk t : V → ℝ × V) := continuous_const.prodMk continuous_id
      have opT : IsOpen T := openW.preimage ct
      have onReg : EqOn (fun y => u (t,y)) (fun y => w (t,y)) (T ∩ (closure S)ᶜ) :=
        fun y hy => ((onD _ ⟨sub hy.1,hy.2⟩).eq_of_nhds).symm.trans (agree ⟨hy.1,hy.2⟩)
      exact onReg.of_subset_closure ((slice t).mono (preimage_mono sub))
        (sw.continuousOn.comp ct.continuousOn (fun _ h => h)) inter_subset_left
        (fun y hy => opT.inter_closure ⟨hy,dense y⟩) hx
    have germ : u =ᶠ[𝓝 p] w := by
      filter_upwards [openW.mem_nhds mem] with z hz
      exact equal hz
    exact ⟨(sw.contDiffAt (openW.mem_nhds mem)).congr_of_eventuallyEq germ,
      (parabolicResidual_congr germ).trans (zero p mem)⟩
  exact ⟨fun p hp => (atPoint p hp).1.contDiffWithinAt,fun p hp => (atPoint p hp).2⟩

end RicciFlow.VolumeDichotomy
