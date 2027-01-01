/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A product rule for an operator curve continuous in operator norm and
differentiable on the single fixed vector required by the product. -/

open Set Filter
open scoped Topology

namespace RicciFlow.Analysis.Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiating a moving operator applied to a moving vector only needs
operator-norm continuity and a derivative on the fixed vector at the base
time, in addition to the vector's derivative. Relative endpoints are allowed. -/
theorem hasDerivWithinAt_clm_apply_of_strong_derivative
    {A : ℝ → E →L[ℝ] F} {U : ℝ → E} {S : Set ℝ} {t : ℝ}
    {a' : F} {u' : E} (hA : ContinuousWithinAt A S t)
    (ha : HasDerivWithinAt (fun r => A r (U t)) a' S t)
    (hu : HasDerivWithinAt U u' S t) :
    HasDerivWithinAt (fun r => A r (U r)) (a' + A t u') S t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at ha hu ⊢
  have hA' := hA.mono (sdiff_subset : S \ {t} ⊆ S)
  have hprod := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.tendsto
    (A t, u') |>.comp (Filter.Tendsto.prodMk_nhds hA' hu)
  have hlim := ha.add hprod
  apply hlim.congr'
  filter_upwards with r
  simp only [Function.comp_apply, slope_def_module, map_smul, map_sub]
  module

end RicciFlow.Analysis.Calculus
