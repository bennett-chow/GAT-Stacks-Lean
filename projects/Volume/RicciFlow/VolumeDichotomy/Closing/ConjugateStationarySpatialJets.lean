/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Exact jets of an artificial stationary spatial field -/

noncomputable section
open Set
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The artificial time derivative is zero and the spatial differential is the
literal original differential, with no physical time dependence asserted. -/
theorem stationary_spatial_first_jet {u : E → ℝ} {x : E}
    (smooth : DifferentiableAt ℝ u x) (t a : ℝ) (v : E) :
    fderiv ℝ (fun z : ℝ × E => u z.2) (t, x) (a, v) = fderiv ℝ u x v := by
  change fderiv ℝ (u ∘ Prod.snd) (t, x) (a, v) = _
  rw [fderiv_comp (t, x) smooth differentiableAt_snd, fderiv_snd]
  rfl

/-- The second stationary jet is the original spatial Hessian in both spatial
components; mixed and pure artificial-time derivatives therefore vanish. -/
theorem stationary_spatial_second_jet {O : Set E} (op : IsOpen O) {u : E → ℝ}
    (smooth : ContDiffOn ℝ ∞ u O) {x : E} (hx : x ∈ O)
    (t a b : ℝ) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun z : ℝ × E => u z.2)) (t, x) (a, v) (b, w) =
      fderiv ℝ (fderiv ℝ u) x v w := by
  let L := ContinuousLinearMap.snd ℝ ℝ E
  have openPre : IsOpen (L ⁻¹' O) := op.preimage L.continuous
  have identity := L.iteratedFDerivWithin_comp_right smooth op.uniqueDiffOn
    openPre.uniqueDiffOn (show L (t, x) ∈ O from hx) (i := 2) (by simp)
  rw [iteratedFDerivWithin_of_isOpen 2 openPre (show L (t, x) ∈ O from hx)] at identity
  have point : L (t, x) = x := rfl
  rw [point, iteratedFDerivWithin_of_isOpen 2 op hx] at identity
  have evaluated := congrArg (fun T => T ![(a, v), (b, w)]) identity
  have result :
      fderiv ℝ (fderiv ℝ (u ∘ (Prod.snd : ℝ × E → E))) (t, x) (a, v) (b, w) =
        fderiv ℝ (fderiv ℝ u) x v w := by
    simpa [iteratedFDeriv_two_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, L] using evaluated
  exact result

end RicciFlow.VolumeDichotomy.Closing
