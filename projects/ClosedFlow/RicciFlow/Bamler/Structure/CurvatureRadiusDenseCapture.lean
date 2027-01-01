/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Spacetime.PastNeighborhoodCapture
import RicciFlow.Bamler.Structure.CurvatureRadiusCompactnessExtendedNeighborhood
/-! # Capture from positive radius values on locally dense centers
Actual extended ordinary neighborhoods around dense centers capture any nearby
interior-time point at which their continuous radius is positive. Finite and
infinite values are treated together, with no uniform positive future height.
This is a local geometric input for the curvature-radius zero-extension argument.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology DifferentialGeometry RicciFlow.Geometry
open scoped ENNReal Topology Manifold ContDiff
universe u
namespace RicciFlow.Bamler.Structure
variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
private theorem mem_closure_future_of_mem_interior_closure
    (𝓢 : RicciFlowSpacetime I 𝓜) {x : 𝓜} (hx : 𝓢.time x ∈ interior I)
    {E : Set 𝓜} (hE : x ∈ interior (closure E)) :
    x ∈ closure (E ∩ {y | 𝓢.time x ≤ 𝓢.time y}) := by
  rw [mem_closure_iff_nhds]
  intro V hV
  obtain ⟨O, hOV, hOo, hxO⟩ := mem_nhds_iff.mp
    (inter_mem hV (mem_interior_iff_mem_nhds.mp hE))
  obtain ⟨φ, _hφ, ⟨p, t⟩, hpt⟩ := 𝓢.exists_mem_range x
  have hxt : 𝓢.time x = t := φ.time_eq_of_apply_eq hpt
  have htimes : φ.times ∈ 𝓝 (t : ℝ) := by
    have h := φ.times_mem_nhdsWithin t t.2
    rw [nhdsWithin_eq_nhds.mpr (by rw [← hxt]; exact mem_interior_iff_mem_nhds.mp hx)] at h
    exact h
  have hc : Continuous (fun s : φ.times => φ (p, s)) :=
    φ.continuous.comp (continuous_const.prodMk continuous_id)
  have hO : {s : φ.times | φ (p, s) ∈ O} ∈ 𝓝 t :=
    hc.continuousAt (hOo.mem_nhds (hpt ▸ hxO))
  obtain ⟨W, hW, hWO⟩ := (mem_nhds_subtype φ.times t _).mp hO
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (inter_mem htimes hW)
  have hs : (t : ℝ) + δ / 2 ∈ φ.times ∩ W := by
    apply hδsub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  let q : 𝓜 := φ (p, ⟨(t : ℝ) + δ / 2, hs.1⟩)
  have hqO : q ∈ O := hWO hs.2
  have hqt : 𝓢.time x < 𝓢.time q := by
    rw [hxt, show 𝓢.time q = (t : ℝ) + δ / 2 from φ.time_apply _]
    linarith
  have hopen : IsOpen (O ∩ {y | 𝓢.time x < 𝓢.time y}) :=
    hOo.inter (isOpen_lt continuous_const 𝓢.continuous_time)
  obtain ⟨y, ⟨hyO, hyt⟩, hyE⟩ := mem_closure_iff_nhds.mp (hOV hqO).2 _
    (hopen.mem_nhds ⟨hqO, hqt⟩)
  have hyt' : 𝓢.time x < 𝓢.time y := hyt
  exact ⟨y, (hOV hyO).1, hyE, (show 𝓢.time x ≤ 𝓢.time y from hyt'.le)⟩

/-- A positive continuous radius and actual dense-center neighborhood inclusions
force membership in the same set, even when the future heights shrink to zero. -/
theorem mem_of_continuousAt_pos_of_dense_extended_neighborhoods
    (𝓢 : RicciFlowSpacetime I 𝓜) {x : 𝓜} (hx : 𝓢.time x ∈ interior I)
    {E U : Set 𝓜} (hE : x ∈ interior (closure E)) (g : 𝓜 → ℝ≥0∞)
    (hg : ContinuousAt g x) (hpos : 0 < g x)
    (hU : ∀ᶠ y in 𝓝 x, y ∈ E →
      ∃ Tp : ℝ, 0 < Tp ∧ 𝓢.extendedOpenParabolicNbhd y (g y) Tp ⊆ U) : x ∈ U := by
  obtain ⟨r, _, hr, hrx⟩ := ENNReal.lt_iff_exists_real_btwn.mp hpos
  have hr' : 0 < r := ENNReal.ofReal_pos.mp hr
  have hradius : ∀ᶠ y in 𝓝 x, ENNReal.ofReal r < g y :=
    hg.eventually (Ioi_mem_nhds hrx)
  have hcapture := 𝓢.eventually_mem_openParabolicNbhd_of_time_le hx hr'
    (sq_pos_of_pos hr')
  have hfuture := mem_closure_future_of_mem_interior_closure 𝓢 hx hE
  obtain ⟨y, ⟨hry, hcap, hsub⟩, hyE, hyt⟩ := mem_closure_iff_nhds.mp hfuture _
    (inter_mem hradius (inter_mem hcapture hU))
  obtain ⟨Tp, hp, hP⟩ := hsub hyE
  apply hP
  apply 𝓢.extendedOpenParabolicNbhd_mono hry.le le_rfl
  rw [𝓢.extendedOpenParabolicNbhd_ofReal y hr' Tp]
  exact hcap hyt Tp hp
end RicciFlow.Bamler.Structure
