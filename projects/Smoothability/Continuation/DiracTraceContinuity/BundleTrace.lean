import Mathlib.Topology.VectorBundle.Hom
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Trace

/-! Continuity of the intrinsic trace of a finite-dimensional vector-bundle endomorphism. -/
noncomputable section
open Filter Bundle
open scoped Topology
namespace Bundle
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] {E : X → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- A continuous fiberwise endomorphism has a continuous intrinsic ordinary trace. -/
theorem continuous_trace_of_continuous_total (A : ∀ x, E x →L[𝕜] E x)
    (hA : Continuous (fun p : TotalSpace F E => TotalSpace.mk' F p.proj (A p.proj p.2))) :
    Continuous (fun x => LinearMap.trace 𝕜 (E x) (A x).toLinearMap) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro x₀
  let e := trivializationAt F E x₀
  have he : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt F E x₀
  let Q : X → F →L[𝕜] F := fun x =>
    (e.continuousLinearMapAt 𝕜 x).comp ((A x).comp (e.symmL 𝕜 x))
  have hQ : ContinuousAt Q x₀ := by
    apply continuousAt_clm_apply.mpr
    intro v
    have hin : ContinuousAt (fun x => TotalSpace.mk' F x (e.symmL 𝕜 x v)) x₀ := by
      apply (e.continuousAt_symm_prodMk_left (v := v) he).congr_of_eventuallyEq
      filter_upwards [e.open_baseSet.mem_nhds he] with x hx
      rw [e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := 𝕜) x hx v,
        e.symm_continuousLinearEquivAt_eq hx]
    have hout := hA.continuousAt.comp hin
    have hf := (e.continuousAt (e.mem_source.mpr he)).comp hout
    apply hf.snd.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds he] with x hx
    exact e.continuousLinearMapAt_apply_of_mem 𝕜 hx (A x (e.symmL 𝕜 x v))
  let tr : (F →L[𝕜] F) →L[𝕜] 𝕜 :=
    ((LinearMap.trace 𝕜 F).comp (ContinuousLinearMap.coeLM 𝕜)).toContinuousLinearMap
  apply (tr.continuous.continuousAt.comp hQ).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with x hx
  have hm : (Q x).toLinearMap =
      (e.continuousLinearEquivAt 𝕜 x hx).toLinearEquiv.conj (A x).toLinearMap := by
    ext v
    change e.continuousLinearMapAt 𝕜 x (A x (e.symmL 𝕜 x v)) =
      e.continuousLinearEquivAt 𝕜 x hx
        (A x ((e.continuousLinearEquivAt 𝕜 x hx).symm v))
    rw [e.coe_continuousLinearEquivAt_eq hx, e.symm_continuousLinearEquivAt_eq hx]
  change LinearMap.trace 𝕜 (E x) (A x).toLinearMap = LinearMap.trace 𝕜 F (Q x).toLinearMap
  rw [hm, LinearMap.trace_conj']

end Bundle
