/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Support
import RicciFlow.Bamler.MetricFlow.Concentration
import Mathlib.Analysis.SpecificLimits.Basic
/-! # An empty-future boundary model
The original metric-flow data allow empty slices. This example retains one
point at time zero and has empty slices at all positive times. Forward
approximation therefore requires a source of actual future points.
-/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow

/-- A one-point slice at zero, and an empty slice at every positive time. -/
abbrev extinctSlice (t : Ici (0 : ℝ)) := {_x : PUnit // (t : ℝ) = 0}
/-- The unique backward map wherever a terminal point exists. -/
def extinctBackward (s t : Ici (0 : ℝ)) (hst : s ≤ t) (y : extinctSlice t) :
    extinctSlice s := ⟨PUnit.unit, by
  have hs : 0 ≤ (s : ℝ) := s.property
  have hst' : (s : ℝ) ≤ t := hst
  have ht := y.property
  linarith⟩
/-- The backward maps of the empty-future model are measurable. -/
theorem extinctBackward_measurable (s t : Ici (0 : ℝ)) (hst : s ≤ t) :
    Measurable (extinctBackward s t hst) :=
  measurable_const.subtype_mk
/-- A metric flow on nonnegative times that becomes empty immediately after zero. -/
noncomputable abbrev extinctFlow : MetricFlow (Ici (0 : ℝ)) where
  Slice := extinctSlice
  metric _ := inferInstance
  complete _ := inferInstance
  separable _ := inferInstance
  measurableSpace _ := inferInstance
  borelSpace _ := inferInstance
  kernel s t hst := Kernel.deterministic (extinctBackward s t hst)
    (extinctBackward_measurable s t hst)
  markov _ _ _ := inferInstance
  kernel_refl t := by
    apply Kernel.ext
    intro y
    simp only [Kernel.deterministic_apply, Kernel.id_apply]
    congr 1
  kernel_comp r s t hrs hst := by
    rw [Kernel.deterministic_comp_deterministic]
    congr 1
  gaussian_regularization s t hst T u hu hb hi := by
    left
    refine ⟨0, fun y => ?_⟩
    have hs : 0 ≤ (s : ℝ) := s.property
    have ht : (t : ℝ) = 0 := y.property
    have hst' : (s : ℝ) < t := hst
    exact False.elim (by linarith)
/-- The empty-future model is zero-concentrated. -/
theorem extinctFlow_concentrated : extinctFlow.IsHConcentrated 0 := by
  intro s t hst x y
  simp only [extinctFlow, Kernel.deterministic_apply, metricVariance_dirac_dirac]
  simp [Subsingleton.elim (extinctBackward s t hst x) (extinctBackward s t hst y)]
/-- Its nonempty slice at time zero has full intrinsic support. -/
theorem extinctFlow_sliceSupport :
    extinctFlow.sliceSupport ⟨0, by simp⟩ = Set.univ := by
  ext x
  simp only [sliceSupport, mem_iInter, mem_univ, iff_true]
  intro t ht y
  have hpos : (0 : ℝ) < t := ht
  have hzero : (t : ℝ) = 0 := y.property
  exact False.elim (by linarith)
/-- No points can be selected at the positive times 1 / (n + 1). -/
theorem extinctFlow_no_later_sequence :
    ¬ Nonempty (∀ n : ℕ, extinctFlow.Slice
      ⟨(1 : ℝ) / (n + 1), by change 0 ≤ (1 : ℝ) / (n + 1); positivity⟩) := by
  rintro ⟨y⟩
  have h := (y 0).property
  norm_num at h
/-- Those positive times nevertheless converge to the supported time zero. -/
theorem extinctFlow_positive_times_tendsto :
    Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat
/-- The target slice is actually nonempty. -/
theorem extinctFlow_zero_slice_nonempty :
    Nonempty (extinctFlow.Slice ⟨0, by simp⟩) :=
  ⟨⟨PUnit.unit, rfl⟩⟩

end Bamler.MetricFlow
