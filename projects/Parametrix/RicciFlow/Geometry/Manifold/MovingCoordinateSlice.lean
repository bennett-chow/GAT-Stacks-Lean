/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.MovingCoordinateDrift

/-! # Genuine fixed-time slices of a moving coordinate graph -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace RicciFlow.Geometry.Manifold
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {Y : (ℝ × M) × F → M}

/-- A fixed time and pole give the actual forward map and inverse vector as
a genuine partial diffeomorphism, with exactly the corresponding sliced domains. -/
def MovingCoordinateChart.slice (d : MovingCoordinateChart (I := I) Y) (p : ℝ × M) :
    PartialDiffeomorph 𝓘(ℝ, F) I F M ∞ := by
  let i := fun v : F => (p, v)
  let j := fun x : M => (p.1, p.2, x)
  have hi : ContMDiff 𝓘(ℝ, F) ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) ∞ i :=
    contMDiff_const.prodMk contMDiff_id
  have hj : ContMDiff I (𝓘(ℝ, ℝ).prod (I.prod I)) ∞ j :=
    contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)
  have hforward (v : F) : d.graph.toFun (i v) = j (Y (p, v)) := by rw [d.graph_eq]
  have hright (x : M) (hx : j x ∈ d.graph.target) : Y (p, d.inverse (j x)) = x := by
    have hh := d.graph.right_inv hx
    change d.graph.toFun (d.graph.invFun (j x)) = j x at hh
    rw [d.inverse_eq hx, d.graph_eq] at hh
    exact congrArg (fun z : ℝ × (M × M) => z.2.2) hh
  have hmap (v : F) (hv : i v ∈ d.graph.source) : j (Y (p, v)) ∈ d.graph.target := by
    rw [← hforward]
    exact d.graph.map_source hv
  have hback (x : M) (hx : j x ∈ d.graph.target) : (p, d.inverse (j x)) ∈ d.graph.source := by
    have hh := d.graph.map_target hx
    change d.graph.invFun (j x) ∈ _ at hh
    rwa [d.inverse_eq hx] at hh
  have hf : ContMDiffOn 𝓘(ℝ, F) I ∞ (fun v => Y (p, v)) (i ⁻¹' d.graph.source) := by
    have hh := contMDiff_snd.snd.comp_contMDiffOn
      (d.graph.contMDiffOn_toFun.comp hi.contMDiffOn (fun _ h => h))
    apply hh.congr
    intro v _
    change Y (p, v) = (d.graph.toFun (i v)).2.2
    rw [hforward]
  exact
    { toFun := fun v => Y (p, v)
      invFun := fun x => d.inverse (j x)
      source := i ⁻¹' d.graph.source
      target := j ⁻¹' d.graph.target
      map_source' := hmap
      map_target' := hback
      left_inv' := fun v hv => d.inverse_forward hv
      right_inv' := hright
      open_source := d.graph.open_source.preimage hi.continuous
      open_target := d.graph.open_target.preimage hj.continuous
      contMDiffOn_toFun := hf
      contMDiffOn_invFun := d.inverse_smooth.comp hj.contMDiffOn (fun _ h => h) }

/-- The slice is exactly the original moving coordinate map. -/
theorem MovingCoordinateChart.slice_eq (d : MovingCoordinateChart (I := I) Y) (p : ℝ × M) :
    (d.slice p).toFun = fun v => Y (p, v) := rfl

/-- The slice domain is exactly the actual joint source at the fixed time and pole. -/
theorem MovingCoordinateChart.slice_source (d : MovingCoordinateChart (I := I) Y) (p : ℝ × M) :
    (d.slice p).source = {v | (p, v) ∈ d.graph.source} := rfl

/-- The slice target is exactly the actual joint target at the fixed time and pole. -/
theorem MovingCoordinateChart.slice_target (d : MovingCoordinateChart (I := I) Y) (p : ℝ × M) :
    (d.slice p).target = {x | (p.1, p.2, x) ∈ d.graph.target} := rfl

/-- The inverse differential of the actual slice is a genuine continuous linear inverse. -/
def MovingCoordinateChart.spatialDifferential (d : MovingCoordinateChart (I := I) Y)
    (q : (ℝ × M) × F) (hq : q ∈ d.graph.source) :
    TangentSpace 𝓘(ℝ, F) q.2 ≃L[ℝ] TangentSpace I (Y q) :=
  ((d.slice q.1).isLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ hq).mfderivToContinuousLinearEquiv (by simp)

/-- Its forward linear map is the actual spatial derivative of Y. -/
theorem MovingCoordinateChart.spatialDifferential_apply (d : MovingCoordinateChart (I := I) Y)
    (q : (ℝ × M) × F) (hq : q ∈ d.graph.source) (v : TangentSpace 𝓘(ℝ, F) q.2) :
    d.spatialDifferential q hq v = mfderiv 𝓘(ℝ, F) I (fun w => Y (q.1, w)) q.2 v := rfl

end RicciFlow.Geometry.Manifold
