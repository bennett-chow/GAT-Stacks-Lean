/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex - assisted)
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-! # Hamilton energy on a positive distance interval

For the physical variables `p=b′`, `w=1 / b`, and `v=F′`, the drift is
`3pw-v`. Its square minus `(3p²+6)w²` is constant. -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantFour

/-- Hamilton energy expressed in the warping slope, inverse warp and potential slope. -/
def physicalEnergy (p w v : ℝ) : ℝ := (3 * p * w - v) ^ 2 - (3 * p ^ 2 + 6) * w ^ 2

/-- Conservation follows directly from the two steady equations. -/
theorem hasDerivAt_physicalEnergy {p w v : ℝ → ℝ} {r : ℝ}
    (hp : HasDerivAt p (2 * (1 - (p r) ^ 2) * w r + v r * p r) r)
    (hw : HasDerivAt w (-p r * (w r) ^ 2) r)
    (hv : HasDerivAt v (3 * (2 * (1 - (p r) ^ 2) * w r + v r * p r) * w r) r) :
    HasDerivAt (fun x => physicalEnergy (p x) (w x) (v x)) 0 r := by
  have h := (((((hp.const_mul 3).mul hw).sub hv).pow 2).sub
    ((((hp.pow 2).const_mul 3).add_const 6).mul (hw.pow 2)))
  convert h using 1
  · rfl
  · dsimp
    ring

/-- Express the conserved energy as the sum of the squared potential gradient and scalar
curvature in the convention `Ric + Hess F = 0`. -/
theorem physicalEnergy_eq_trace (p w v a : ℝ) (ha : a = 2 * (1 - p ^ 2) * w + v * p) :
    physicalEnergy p w v = v ^ 2 - (3 * a * w + 3 * v * p * w) := by
  rw [ha]
  unfold physicalEnergy
  ring

/-- Vanishing energy derivative identifies the Hamilton scale throughout a connected interval. -/
theorem physicalEnergy_constant {p w v : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hIc : IsPreconnected I)
    (h : ∀ r ∈ I, HasDerivAt (fun x => physicalEnergy (p x) (w x) (v x)) 0 r)
    {a r : ℝ} (ha : a ∈ I) (hr : r ∈ I) :
    physicalEnergy (p r) (w r) (v r) = physicalEnergy (p a) (w a) (v a) := by
  exact hI.is_const_of_deriv_eq_zero hIc
    (fun t ht => (h t ht).differentiableAt.differentiableWithinAt)
    (fun ⦃t⦄ ht => (h t ht).deriv) hr ha

end BryantFour
