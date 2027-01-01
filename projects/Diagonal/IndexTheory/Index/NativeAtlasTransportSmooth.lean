import IndexTheory.Index.NativeAtlasTransport
import Mathlib.Geometry.Manifold.ContMDiff.Basic

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.NativeAtlasTransportSmooth
open Set Topology
open scoped ContDiff Manifold
variable {X Y V H : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  (I : ModelWithCorners ℝ V H) [cs : ChartedSpace H X]

/-- The inverse of the actual atlas-transport homeomorphism is smooth for the
constructed target atlas. This is proved from the same source chart expression;
no differentiability premise for the homeomorphism is imposed. -/
theorem inverse_contMDiff (e : X ≃ₜ Y) :
    let := NativeAtlasTransport.chartedSpace cs e
    ContMDiff I I ∞ e.symm := by
  dsimp only
  let := NativeAtlasTransport.chartedSpace cs e
  intro y
  have h : ContMDiffAt I I ∞ (id : X → X) (e.symm y) := contMDiffAt_id
  rw [contMDiffAt_iff] at h ⊢
  refine ⟨e.symm.continuous.continuousAt,?_⟩
  let c := chartAt H (e.symm y)
  change ContDiffWithinAt ℝ ∞
    (fun v => I (c (e.symm (e (c.symm (I.symm v)))))) (range I) (I (c (e.symm y)))
  simpa only [extChartAt, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, Function.comp_def, id_eq, c, e.symm_apply_apply] using h.2

end IndexTheory.Index.NativeAtlasTransportSmooth
#lint- only unusedArguments simpNF synTaut
