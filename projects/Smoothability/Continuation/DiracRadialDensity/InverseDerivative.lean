import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! Both derivative inverse laws for the actual maps of an open partial homeomorphism. -/
noncomputable section
open Filter
open scoped Topology
namespace OpenPartialHomeomorph
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The actual inverse differential is a right inverse of the forward differential. -/
theorem fderiv_comp_fderiv_symm (e : OpenPartialHomeomorph E F) {x : E}
    (hx : x ∈ e.source) (he : DifferentiableAt 𝕜 e x)
    (hinv : DifferentiableAt 𝕜 e.symm (e x)) :
    (fderiv 𝕜 e x).comp (fderiv 𝕜 e.symm (e x)) = ContinuousLinearMap.id 𝕜 F := by
  have hA : HasFDerivAt e (fderiv 𝕜 e x) (e.symm (e x)) := by
    rw [e.left_inv hx]
    exact he.hasFDerivAt
  have hcomp : HasFDerivAt (fun y => e (e.symm y))
      ((fderiv 𝕜 e x).comp (fderiv 𝕜 e.symm (e x))) (e x) :=
    hA.comp (e x) hinv.hasFDerivAt
  have hfg : (fun y => e (e.symm y)) =ᶠ[𝓝 (e x)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with y hy
    exact e.right_inv hy
  exact (hcomp.congr_of_eventuallyEq hfg.symm).unique (hasFDerivAt_id (e x))

/-- The actual inverse differential is also a left inverse of the forward differential. -/
theorem fderiv_symm_comp_fderiv (e : OpenPartialHomeomorph E F) {x : E}
    (hx : x ∈ e.source) (he : DifferentiableAt 𝕜 e x)
    (hinv : DifferentiableAt 𝕜 e.symm (e x)) :
    (fderiv 𝕜 e.symm (e x)).comp (fderiv 𝕜 e x) = ContinuousLinearMap.id 𝕜 E := by
  have h := e.symm.fderiv_comp_fderiv_symm (e.map_source hx) hinv
    (by simpa only [symm_symm, e.left_inv hx] using he)
  simpa only [symm_symm, e.left_inv hx] using h

end OpenPartialHomeomorph
