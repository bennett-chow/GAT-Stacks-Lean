/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ContinuousLinearMapFrechet
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! The one-dimensional form of operator-norm differentiation checked
on dense input vectors. No completeness or finite-dimensional input is needed. -/

noncomputable section
open Set Filter
open scoped Topology

namespace RicciFlow.Analysis.Calculus

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A candidate derivative continuous in operator norm is the actual
operator-norm derivative if it differentiates a dense set of input vectors. -/
theorem hasDerivAt_clm_of_apply_of_denseRange
    {e : V → E} (he : DenseRange e) {A D : ℝ → E →L[ℝ] F} {t : ℝ}
    (hD : ContinuousAt D t)
    (hd : ∀ᶠ r in 𝓝 t, ∀ v, HasDerivAt (fun q => A q (e v)) (D r (e v)) r) :
    HasDerivAt A (D t) t := by
  let L := ContinuousLinearMap.smulRightL ℝ ℝ (E →L[ℝ] F) (1 : ℝ →L[ℝ] ℝ)
  apply ContinuousLinearMap.hasFDerivAt_of_hasFDerivAt_apply_of_denseRange
    (B := fun r => L (D r)) he (L.continuous.continuousAt.comp hD)
  filter_upwards [hd] with r hr
  intro v
  exact (hr v).hasFDerivAt

end RicciFlow.Analysis.Calculus
