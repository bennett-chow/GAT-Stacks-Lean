import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! Selected original source. Fixed revisions/ranges are recorded in
work/determinant-curvature-port/Exterior/source-provenance.json.
Main owns serial receiving compilation; proof adaptations preserve the original values. -/

noncomputable section

open ContinuousAlternatingMap
open scoped ContDiff

namespace DifferentialGeometry
namespace DifferentialForm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n m k l : ℕ}

theorem contDiffOn_extDeriv_infty {s : Set E} (alpha : E → E [⋀^Fin n]→L[ℝ] F)
    (hAlpha : ContDiffOn ℝ ∞ alpha s) (hs : IsOpen s) :
    ContDiffOn ℝ ∞ (fun x => extDeriv alpha x) s := by
  have hf : ContDiffOn ℝ ∞ (fderiv ℝ alpha) s := hAlpha.fderiv_of_isOpen hs (by simp)
  have hc : ContDiff ℝ ∞ (fun L : E →L[ℝ] E [⋀^Fin n]→L[ℝ] F =>
      alternatizeUncurryFinCLM ℝ E F L) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ)
      (E := E →L[ℝ] E [⋀^Fin n]→L[ℝ] F)
      (F := E [⋀^Fin (n + 1)]→L[ℝ] F)
      (alternatizeUncurryFinCLM (n := n) ℝ E F)
  exact hc.comp_contDiffOn hf

end DifferentialForm
end DifferentialGeometry
end
