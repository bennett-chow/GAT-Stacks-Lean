import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Second derivatives commute with fixed continuous linear maps. -/
noncomputable section
open Filter
open scoped ContDiff Topology
namespace ContinuousLinearMap
variable {𝕜 V E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A fixed continuous linear map commutes with the full second Fréchet derivative. -/
theorem fderiv_fderiv_comp_of_contDiffAt (L : E →L[𝕜] F)
    {f : V → E} {x : V} (hf : ContDiffAt 𝕜 2 f x) (X Y : V) :
    fderiv 𝕜 (fderiv 𝕜 (fun y => L (f y))) x X Y =
      L (fderiv 𝕜 (fderiv 𝕜 f) x X Y) := by
  let K : (V →L[𝕜] E) →L[𝕜] V →L[𝕜] F := compL 𝕜 V E F L
  have heq : fderiv 𝕜 (fun y => L (f y)) =ᶠ[𝓝 x] fun y => K (fderiv 𝕜 f y) := by
    filter_upwards [(hf.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).eventually
      (by norm_num)] with y hy
    exact (L.hasFDerivAt.comp y (hy.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have hd : fderiv 𝕜 (fun y => K (fderiv 𝕜 f y)) x = K.comp (fderiv 𝕜 (fderiv 𝕜 f) x) :=
    (K.hasFDerivAt.comp x
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  rw [heq.fderiv_eq, hd]
  rfl

end ContinuousLinearMap
