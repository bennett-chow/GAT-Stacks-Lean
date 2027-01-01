/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ScalePrimitive
import RicciFlow.Analysis.Elliptic.MeanMoments
import RicciFlow.Analysis.Elliptic.MeanPrimitive

/-! # Both coordinate moments from a holomorphic disk -/

open MeasureTheory Set Metric Complex
open scoped ContDiff

namespace Real.LeviMean

variable {Y E : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous disk in a chart. Only the boundary and center are
used by the measure. The entire image is carried along so that changes
of chart and translations are meaningful. -/
def HasCoordinateDisk (d : LeviMean Y) (z : Y → E) (J : E →L[ℝ] E) : Prop :=
  ∃ (φ : ℂ → Y) (γ : ℂ → E) (ν : Measure Circle),
    IsProbabilityMeasure ν ∧ ν.IsMulRightInvariant ∧ IsChartDisk J γ ∧
    ContinuousOn φ (closedBall 0 1) ∧ EqOn (z ∘ φ) γ (closedBall 0 1) ∧
    d.carrier = φ '' closedBall 0 1 ∧ d.center = φ 0 ∧
    d.μ = ν.map (fun i : Circle => φ i)

variable [T2Space Y] [BorelSpace Y] {d : LeviMean Y} {z : Y → E}
  {J : E →L[ℝ] E} {β : E → ℝ} {L : Set Y} {B : ℝ} {a b : Y → ℝ}

/-- Integrate a function known to be continuous only on the carrier.
This lets us use coordinate functions without extending them continuously
through deleted points. -/
theorem integral_disk_map {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : ℂ → Y} {ν : Measure Circle} (cφ : ContinuousOn φ (closedBall 0 1))
    (eq : d.μ = ν.map (fun i : Circle => φ i)) {F : Y → V} (cf : ContinuousOn F d.carrier) :
    (∫ y, F y ∂d.μ) = ∫ i : Circle, F (φ i) ∂ν := by
  let _ := d.prob
  have hi : Integrable F d.μ := by
    have h := cf.integrableOn_compact (μ := d.μ) d.compact
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem d.supported] at h
  have c : Continuous (fun i : Circle => φ i) :=
    cφ.comp_continuous continuous_subtype_val
      (fun i => mem_closedBall_zero_iff.mpr (Circle.norm_coe i).le)
  rw [eq] at hi ⊢
  exact integral_map c.measurable.aemeasurable hi.aestronglyMeasurable

/-- The reference primitive is required to agree with the scale
correction on this one carrier. -/
theorem HasCoordinateDisk.moments [CompleteSpace E] (disk : d.HasCoordinateDisk z J)
    (sq : ∀ v, J (J v) = -v) (cz : ContinuousOn z d.carrier)
    (control : ControlsLeviScale J β (z '' L) B) (sub : d.carrier ⊆ L)
    (rep : d.Represents a b) (value : EqOn b (β ∘ z) L) :
    d.HasMoments z B := by
  obtain ⟨φ, γ, ν, hp, hi, hg, cf, coord, over, center, push⟩ := disk
  have mem (w : ℂ) (hw : ‖w‖ ≤ 1) : φ w ∈ d.carrier := by
    rw [over]
    exact ⟨w, mem_closedBall_zero_iff.mpr hw, rfl⟩
  have val (w : ℂ) (hw : ‖w‖ ≤ 1) : z (φ w) = γ w :=
    coord (mem_closedBall_zero_iff.mpr hw)
  have at0 : z d.center = γ 0 := by rw [center, val 0 (by simp)]
  have full (w : ℂ) (hw : ‖w‖ ≤ 1) : γ w ∈ z '' L :=
    ⟨_, sub (mem w hw), val _ hw⟩
  have edge (i : Circle) := val i (Circle.norm_coe i).le
  constructor
  · rw [integral_disk_map cf push cz, at0]
    simpa only [edge] using hg.barycenter sq ν
  have cb : ContinuousOn b d.carrier :=
    (control.1.continuous.comp_continuousOn cz).congr (value.mono sub)
  have cq : ContinuousOn (fun y => ‖z y - z d.center‖ ^ 2) d.carrier :=
    (cz.sub continuousOn_const).norm.pow 2
  have be (i : Circle) : b (φ i) = β (γ i) := by
    rw [value (sub (mem i (Circle.norm_coe i).le)), Function.comp_apply, edge]
  rw [integral_disk_map cf push cq, rep.2, integral_disk_map cf push cb,
    value (sub d.mem), Function.comp_apply, at0]
  simp only [be, edge]
  exact control.integral sq hg full ν

end Real.LeviMean
