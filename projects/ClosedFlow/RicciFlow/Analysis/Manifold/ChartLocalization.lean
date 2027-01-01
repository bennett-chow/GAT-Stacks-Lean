/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.DirectionalDerivative
import DifferentialGeometry.Topology.LipschitzSupport
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Compactly supported chart localization

Zero extension of chart-local Lipschitz data remains locally Lipschitz when its
support is compactly contained in the chart. In particular, a smooth chart cutoff
can localize genuinely locally Lipschitz manifold data without an intrinsic global
Lipschitz bound.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `locallyLipschitz_chartPullZero` from
`locallyLipschitz_chartPullZero_prod` in
`Geometry/Coordinates/Calculus/ParametricZeroExtension.lean`. Changes: the parameter is removed.
-/

set_option autoImplicit false
noncomputable section
open Filter Manifold Set
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Chart-local Lipschitz regularity survives zero extension across the chart
boundary when the original support is compact and contained in the chart. -/
theorem locallyLipschitz_chartPullZero
    (α : M) {f : M → ℝ} (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (chartAt H α).source)
    (hf : LocallyLipschitzOn (extChartAt I α).target (scalarOnE (I := I) α f)) :
    LocallyLipschitz (chartPullZero (I := I) α f) := by
  apply LocallyLipschitzOn.locallyLipschitz_of_tsupport_subset
    (isOpen_extChartAt_target (I := I) α)
  · intro y hy
    obtain ⟨C, V, hV, hC⟩ := hf hy
    refine ⟨C, V ∩ (extChartAt I α).target, inter_mem hV self_mem_nhdsWithin, ?_⟩
    intro z hz w hw
    rw [chartPullZero_mem α f hz.2, chartPullZero_mem α f hw.2]
    exact hC hz.1 hw.1
  · exact tsupport_chartPullZero_subset_target α hc hs

/-- Smooth compactly supported data inside a chart have a smooth zero extension
in the native normed coordinate model. -/
theorem contDiff_chartPullZero {k : WithTop ℕ∞} [IsManifold I k M]
    (α : M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) k f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ (chartAt H α).source) :
    ContDiff ℝ k (chartPullZero (I := I) α f) := by
  exact (chartPullZero_contDiffOn α hf).contDiff_of_tsupport_subset
    (isOpen_extChartAt_target (I := I) α)
    (tsupport_chartPullZero_subset_target α hc hs)

/-- A smooth multiplier preserves local Lipschitz regularity in each chart. -/
theorem locallyLipschitzOn_scalarOnE_mul [IsManifold I ∞ M]
    (α : M) {a u : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    (hu : LocallyLipschitzOn (extChartAt I α).target (scalarOnE (I := I) α u)) :
    LocallyLipschitzOn (extChartAt I α).target
      (scalarOnE (I := I) α (fun x => a x * u x)) := by
  have ha' : LocallyLipschitzOn (extChartAt I α).target
      (scalarOnE (I := I) α a) := by
    intro y hy
    obtain ⟨C, V, hV, hC⟩ :=
      (((scalarOnE_contDiffOn α ha).contDiffAt
        ((isOpen_extChartAt_target (I := I) α).mem_nhds hy)).of_le
          (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
    exact ⟨C, V, mem_nhdsWithin_of_mem_nhds hV, hC⟩
  have hmul : LocallyLipschitz (fun p : ℝ × ℝ => p.1 * p.2) :=
    (contDiff_fst.mul contDiff_snd : ContDiff ℝ 1 _).locallyLipschitz
  rw [locallyLipschitzOn_iff_restrict]
  exact hmul.comp (ha'.restrict.prodMk hu.restrict)

/-- A smooth compactly supported chart multiplier localizes chart-local
Lipschitz data to a globally defined locally Lipschitz coordinate function. -/
theorem locallyLipschitz_chartPullZero_mul [IsManifold I ∞ M]
    (α : M) {a u : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    (hac : HasCompactSupport a) (has : tsupport a ⊆ (chartAt H α).source)
    (hu : LocallyLipschitzOn (extChartAt I α).target (scalarOnE (I := I) α u)) :
    LocallyLipschitz (chartPullZero (I := I) α (fun x => a x * u x)) := by
  exact locallyLipschitz_chartPullZero α hac.mul_right
    (tsupport_mul_subset_left.trans has) (locallyLipschitzOn_scalarOnE_mul α ha hu)

end RicciFlow.Analysis.Manifold
