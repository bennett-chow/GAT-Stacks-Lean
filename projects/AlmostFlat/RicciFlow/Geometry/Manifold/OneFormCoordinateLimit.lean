/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.OneFormCoordinates
import RicciFlow.Topology.UniformSpace.LocallyUniformComposition
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! # Actual chartwise limits from relative coframe convergence

Uniform convergence of the relative coefficient operators produces locally
uniform convergence of the actual inverse-chart pullbacks. No boundedness of
an entire chart derivative is assumed; continuity gives the local control.
-/

noncomputable section
open Filter Set Bundle
open scoped Topology Manifold
namespace Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- Relative uniform convergence to a continuous operator field gives actual
locally uniform chart convergence, with a continuous limiting chart field. -/
theorem locallyUniform_chart_limit_of_relative
    (q : ℕ → ∀ x : M, TangentSpace I x ≃L[ℝ] L)
    (z : C(M, L →L[ℝ] L))
    (hlim : TendstoUniformly (fun n x =>
      (q n x).toContinuousLinearMap.comp (q 0 x).symm.toContinuousLinearMap) z atTop)
    (p : M)
    (hzero : ContinuousOn (oneFormInExtChart
      (fun x => (q 0 x).toContinuousLinearMap) p) (extChartAt I p).target) :
    let omega := fun x => (z x).comp (q 0 x).toContinuousLinearMap
    ContinuousOn (oneFormInExtChart omega p) (extChartAt I p).target ∧
      TendstoLocallyUniformlyOn
        (fun n => oneFormInExtChart (fun x => (q n x).toContinuousLinearMap) p)
        (oneFormInExtChart omega p) atTop (extChartAt I p).target := by
  let e := extChartAt I p
  let F := fun n x => (q n x).toContinuousLinearMap.comp (q 0 x).symm.toContinuousLinearMap
  let a := oneFormInExtChart (fun x => (q 0 x).toContinuousLinearMap) p
  have hz : ContinuousOn (fun y => z (e.symm y)) e.target :=
    z.continuous.comp_continuousOn (continuousOn_extChartAt_symm p)
  have hconst : TendstoUniformly (fun _ : ℕ => a) a atTop := by
    intro U hU
    exact Eventually.of_forall fun _ y => refl_mem_uniformity hU
  have hf : TendstoLocallyUniformlyOn (fun n y => F n (e.symm y))
      (fun y => z (e.symm y)) atTop e.target :=
    (hlim.comp e.symm).tendstoLocallyUniformly.tendstoLocallyUniformlyOn
  have ha := hconst.tendstoLocallyUniformly.tendstoLocallyUniformlyOn (s := e.target)
  have hp := (hf.prodMk ha).continuous_comp (hz.prodMk hzero)
    (show Continuous (fun b : (L →L[ℝ] L) × (E →L[ℝ] L) => b.1.comp b.2) by fun_prop)
  have htarget : (fun y => (z (e.symm y)).comp (a y)) =
      oneFormInExtChart (fun x => (z x).comp (q 0 x).toContinuousLinearMap) p := by
    funext y
    exact (ContinuousLinearMap.comp_assoc ..).symm
  refine ⟨?_, ?_⟩
  · rw [← htarget]
    exact hz.clm_comp hzero
  · rw [← htarget]
    apply hp.congr
    intro n y _
    apply ContinuousLinearMap.ext
    intro v
    change q n (e.symm y) ((q 0 (e.symm y)).symm
      (q 0 (e.symm y) (mfderiv 𝓘(ℝ, E) I e.symm y v))) =
        q n (e.symm y) (mfderiv 𝓘(ℝ, E) I e.symm y v)
    rw [ContinuousLinearEquiv.symm_apply_apply]

end Manifold
