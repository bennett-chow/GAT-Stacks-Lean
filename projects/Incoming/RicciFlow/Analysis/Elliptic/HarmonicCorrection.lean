/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CoordinateCircle
import RicciFlow.Analysis.Elliptic.MeasuredLine

/-! # Changing the primitive of a circle test by a harmonic function -/

open Set MeasureTheory Complex Metric
open scoped ContDiff

namespace Real.LeviMean

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [T2Space Y] [BorelSpace Y]
  {d : LeviMean Y} {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulRightInvariant]
  {a b f : Y → ℝ} {φ : ℂ → Y} {F H : ℂ → ℝ}

/-- The scale is unchanged. The other correction may be read from F
minus the input if the difference of the two primitives is harmonic. -/
theorem Represents.harmonic (rep : d.Represents a b)
    (ca : ContinuousOn a d.carrier) (cφ : Continuous φ)
    (at0 : d.center = φ 0) (push : d.μ = ν.map (fun i : Circle => φ i))
    (hh : ContDiff ℝ ∞ H) (zero : ∀ z : ℂ, ‖z‖ < 1 → diskLevi H z = 0)
    (eq : ∀ z : ℂ, ‖z‖ ≤ 1 → F z = a (φ z) + f (φ z) + H z) :
    d.IsBoundaryTest ν φ (fun y => F y - f (φ y)) := by
  let _ := d.prob
  have ia : Integrable a d.μ := by
    have h := ca.integrableOn_compact (μ := d.μ) d.compact
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem d.supported] at h
  have c : Continuous (fun i : Circle => φ i) := cφ.comp continuous_subtype_val
  rw [push] at ia
  have ia' : Integrable (fun i : Circle => a (φ i)) ν :=
    ia.comp_aemeasurable c.measurable.aemeasurable
  have ch : Continuous (fun i : Circle => H i) := hh.continuous.comp continuous_subtype_val
  have ih : Integrable (fun i : Circle => H i) ν :=
    ch.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have edge : (fun i : Circle => F i - f (φ i)) = fun i : Circle => a (φ i) + H i := by
    funext i
    rw [eq _ (Circle.norm_coe i).le]
    ring
  refine ⟨at0, push, ?_⟩
  rw [rep.1, integral_disk_map cφ.continuousOn push ca, at0, edge, integral_add ia' ih,
    mean_of_diskLevi_zero hh zero ν]
  simp only [eq 0 (by simp)]
  ring

end Real.LeviMean
