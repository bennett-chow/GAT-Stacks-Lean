/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOrdinaryKernelConcentratingTests

/-! # Restricting uniform compact-pole tests to the prescribed later spacetime chart -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory Bamler Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence

namespace RicciFlow.VolumeDichotomy

/-- On the prescribed later chart, compact convergence for future poles gives compact
convergence in physical spacetime coordinates, with no further extraction of the tests. -/
theorem closedRegularChart_compact_future_pole_pullback {I : Set ℝ} {F : MetricFlow I}
    (B : F.RegularChart) (s : ℝ) (f : ℕ → F.SpaceTime → ℝ) (v : F.SpaceTime → ℝ)
    (h : ∀ S : Set {z : F.SpaceTime // s < z.time}, IsCompact S →
      TendstoUniformlyOn (fun i z => f i z.val) (fun z => v z.val) atTop S)
    {C : Set (ℝ × B.Carrier)} (hc : IsCompact C)
    (adm : ∀ z ∈ C, z.1 ∈ B.times ∧ s < z.1) :
    TendstoUniformlyOn (fun i => pullFun B id (f i)) (pullFun B id v) atTop C := by
  let T (y : C) : B.times := ⟨y.val.1,(adm _ y.property).1⟩
  let lift (y : C) : {z : F.SpaceTime // s < z.time} :=
    ⟨B.toSpaceTime (y.val.2,T y),(adm _ y.property).2⟩
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc
  have tcont : Continuous T := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have cont : Continuous lift := (B.isOpenEmbedding_toSpaceTime.continuous.comp
    ((continuous_snd.comp continuous_subtype_val).prodMk tcont)).subtype_mk _
  have unif := h (range lift) (isCompact_range cont)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp unif ε hε] with i hi z hz
  have near := hi (lift ⟨z,hz⟩) (mem_range_self _)
  simp only [SmoothConvergence.pullFun, dite_eq_left (adm _ hz).1, id_eq]
  exact near

end RicciFlow.VolumeDichotomy
