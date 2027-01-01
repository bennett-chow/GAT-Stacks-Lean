/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberCompactChildren
import RicciFlow.Bamler.MetricFlow.SliceMetric
import DifferentialGeometry.Geometry.Curvature.Naturality.OpenRestriction
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalIterCov

/-! # Child (β0): the window slice is flat

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7138
(the flow is flat on the window). Proof of the frozen `WindowSliceFlatStatement`
(`CentredLimitWindowFiberCompactChildren.lean`).

A point `x` of the window component lies at time `-5/8` on a regular chart `c'` of dimension `4`
(`windowSliceComponent_subset`, `SliceManifold.dim_eq_of_toSpaceTime_eq`), so `x = ι_{c'}(b)`.
The slice map `ι_{c'}` is a local isometry (`localPullMetric_sliceMetric`), `Rm` is natural
under local isometries (`metricRm04At_localPullMetric`) and its differential is onto, so the
flatness binder at `s = -5/8 < -1/2` gives `Rm = 0` at `x` for the slice metric; restriction
to the open window component does not change `Rm` (`metricRm04StandardAt_restrictOpen`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- **(β0) The window slice is flat** (Bamler III line 7138). -/
theorem windowSliceFlat : WindowSliceFlatStatement.{u} := by
  intro R H _ hRm x₀ x
  have hflat : metricRm04At (SliceManifold.metric R.flow (-5 / 8) 4)
      (x : SliceManifold R.flow (-5 / 8) 4) = 0 := by
    obtain ⟨c', b, h₁, hJ, hb⟩ := windowSliceComponent_subset R.flow x₀ x.2
    have ht := mem_openTimes_of_window c' hJ
    have hn : c'.dim = 4 := SliceManifold.dim_eq_of_toSpaceTime_eq
      (x : SliceManifold R.flow (-5 / 8) 4) c' h₁ hb
    have hx : c'.toSliceManifold ht hn b = (x : SliceManifold R.flow (-5 / 8) 4) :=
      SliceManifold.ext (Subtype.ext hb)
    have hf := c'.isLocalDiffeomorph_toSliceManifold ht hn
    let e := (hf b).mfderivToContinuousLinearEquiv (by simp)
    rw [← hx]
    ext v
    have key : metricRm04At (SliceManifold.metric R.flow (-5 / 8) 4)
        (c'.toSliceManifold ht hn b)
        (fun i => mfderiv (𝓡 c'.dim) (𝓡 4) (c'.toSliceManifold ht hn) b (e.symm (v i))) = 0 := by
      have h := DifferentialGeometry.Geometry.Tensor.metricRm04At_localPullMetric
        (SliceManifold.metric R.flow (-5 / 8) 4) (c'.toSliceManifold ht hn) hf b
        (fun i => e.symm (v i))
      rw [RegularChart.localPullMetric_sliceMetric, hRm c' (-5 / 8) h₁ (by norm_num) hn b] at h
      exact h.symm.trans rfl
    have hv : (fun i => mfderiv (𝓡 c'.dim) (𝓡 4) (c'.toSliceManifold ht hn) b (e.symm (v i))) =
        v := funext fun i => e.apply_symm_apply (v i)
    rw [hv] at key
    exact key.trans rfl
  ext v
  have hv : vec4 (v 0) (v 1) (v 2) (v 3) = v := by
    ext i
    fin_cases i <;> rfl
  have h := metricRm04StandardAt_restrictOpen (SliceManifold.metric R.flow (-5 / 8) 4)
    (windowSliceComponent R.flow x₀) x (v 0) (v 1) (v 2) (v 3)
  rw [metricRm04StandardAt_apply, metricRm04StandardAt_apply, hv, hflat] at h
  exact h.trans rfl

end RicciFlow.Bamler.Structure
