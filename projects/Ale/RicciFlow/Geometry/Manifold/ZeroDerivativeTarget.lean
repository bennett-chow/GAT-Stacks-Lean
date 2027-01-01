/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.MeanValue

/-! # Zero derivatives for manifold-valued maps on an open vector domain -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold
open scoped Manifold Topology
namespace Manifold
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A differentiable manifold-valued map with zero actual derivative on an open
vector domain is constant near every point of that domain. No completeness,
finite dimension, boundarylessness, or group structure is required. -/
theorem eventually_eq_of_mfderiv_eq_zero {f : P → M} {U : Set P}
    (hU : IsOpen U) (hf : MDifferentiableOn 𝓘(ℝ, P) I f U)
    (hdf : ∀ x ∈ U, mfderiv 𝓘(ℝ, P) I f x = 0) {p : P} (hp : p ∈ U) :
    ∀ᶠ x in 𝓝 p, f x = f p := by
  have hfp := (hf p hp).mdifferentiableAt (hU.mem_nhds hp)
  have hchart : f ⁻¹' (extChartAt I (f p)).source ∈ 𝓝 p :=
    hfp.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := I) (f p)).mem_nhds (mem_extChartAt_source (f p)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hp) hchart)
  let q : P → E := (extChartAt I (f p)) ∘ f
  have hqdiff (x : P) (hx : x ∈ Metric.ball p r) : DifferentiableAt ℝ q x := by
    have hfx := (hf x (hball hx).1).mdifferentiableAt (hU.mem_nhds (hball hx).1)
    have hc : f x ∈ (chartAt H (f p)).source := by
      simpa only [extChartAt_source, Set.mem_preimage] using (hball hx).2
    exact ((mdifferentiableAt_extChartAt (I := I) hc).comp x hfx).differentiableAt
  have hqd (x : P) (hx : x ∈ Metric.ball p r) : fderiv ℝ q x = 0 := by
    have hfx := (hf x (hball hx).1).mdifferentiableAt (hU.mem_nhds (hball hx).1)
    have hxchart : f x ∈ (chartAt H (f p)).source := by
      simpa only [extChartAt_source, Set.mem_preimage] using (hball hx).2
    have hc := mfderiv_comp (I' := I) x
      (mdifferentiableAt_extChartAt (I := I) hxchart) hfx
    rw [hdf x (hball hx).1, ContinuousLinearMap.comp_zero] at hc
    simpa only [mfderiv_eq_fderiv] using! hc
  filter_upwards [Metric.ball_mem_nhds p hr] with x hx
  apply (extChartAt I (f p)).injOn (hball hx).2 (mem_extChartAt_source (f p))
  exact (convex_ball p r).is_const_of_fderivWithin_eq_zero
    (fun y hy => (hqdiff y hy).differentiableWithinAt)
    (fun y hy => by rw [fderivWithin_of_isOpen Metric.isOpen_ball hy, hqd y hy])
    hx (Metric.mem_ball_self hr)

end Manifold
