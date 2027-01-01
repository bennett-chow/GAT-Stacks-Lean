/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SelectedSupport
import RicciFlow.Bamler.MetricFlow.FlowIsometry

/-! # Flow isometries on unselected time domains

Support restriction need not be onto on selected slices. On a time domain
disjoint from the selected times, it does give the existing bundled flow
isometry, with its actual kernel equation.
-/

open MeasureTheory ProbabilityTheory Set

universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ} (F : MetricFlow.{u} I)

/-- On unselected times the canonical slice isometries assemble into a genuine
flow isometry. This does not assert surjectivity on selected slices. -/
noncomputable def supportFlowOnRestrictIsometry {J : Set ℝ} (hJI : J ⊆ I)
    (A : Set ℝ) (hJA : Disjoint J A) :
    FlowIsometry (F.restrict hJI) ((F.supportFlowOn A).restrict hJI) where
  slice t := (F.supportFlowOnSliceIsometry A ⟨t, hJI t.property⟩
    (fun ht => Set.disjoint_left.mp hJA t.property ht)).symm
  map_kernel s t hst x :=
    F.supportFlowOn_map_kernel_of_not_mem A ⟨s, hJI s.property⟩ ⟨t, hJI t.property⟩ hst
      (fun hs => Set.disjoint_left.mp hJA s.property hs)
      (fun ht => Set.disjoint_left.mp hJA t.property ht) x

/-- An existing flow embedding is retained when only new times are
selected for support restriction. -/
noncomputable def FlowIsometricEmbedding.supportFlowOn {J : Set ℝ}
    {E : MetricFlow.{u} J} {hJI : J ⊆ I} (e : FlowIsometricEmbedding E F hJI)
    (A : Set ℝ) (hJA : Disjoint J A) :
    FlowIsometricEmbedding E (F.supportFlowOn A) hJI :=
  e.trans (F.supportFlowOnRestrictIsometry hJI A hJA)

/-- The retained embedding has exactly the original ambient point image. -/
theorem FlowIsometricEmbedding.supportFlowOn_slice_coe {J : Set ℝ}
    {E : MetricFlow.{u} J} {hJI : J ⊆ I} (e : FlowIsometricEmbedding E F hJI)
    (A : Set ℝ) (hJA : Disjoint J A) (t : J) (x : E.Slice t) :
    ((e.supportFlowOn F A hJA).slice t x).val = e.slice t x := rfl

end Bamler.MetricFlow
