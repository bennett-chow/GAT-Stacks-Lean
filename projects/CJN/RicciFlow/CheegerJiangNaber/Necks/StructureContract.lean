/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.Basic
import RicciFlow.MeasureTheory.Rectifiable.Basic

/-! Proposed admissible-scale version of Theorem 2.9. The printed theorem omits
`r_x ≤ r`; packing atoms obstruct its literal all-small-scale upper bound.
An explicit local upper scale is also necessary: ball containment alone does
not bound the radius when the ambient ball is an entire compact space.
This open proposition uses the normalized range `r_x ≤ r ≤ 1`. The source's
Remark 2.7 motivates this local convention, but equivalence with the intended
source theorem and its use in the neck induction remain proof obligations. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
universe u

namespace CheegerJiangNaber

/-- Ahlfors constant depends only on dimension. Smallness may also depend on
noncollapse and the exclusion tolerance. The lower test scale is the removed
ball radius, the upper scale is one, and every tested radius is positive.
The local upper scale is a recorded correction, not a consequence of containment. -/
def AdmissibleScaleNeckStructure (n : ℕ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ v : ℝ, 0 < v → ∀ η : ℝ, 0 < η →
    ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
    ∀ δ : ℝ≥0, 0 < δ → δ ≤ δ₀ → ∀ k : ℕ, k ≤ n →
    ∀ (X : Type u) (_ : MetricSpace X) (_ : ProperSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (p : X)
      (N : NeckRegion n k v δ η p),
      (∀ (x : N.geometry.centers) (r : ℝ≥0),
        0 < r → N.geometry.radius x ≤ r → r ≤ 1 →
        ball (x : X) (2 * (r : ℝ)) ⊆ ball p 2 →
        ENNReal.ofReal (A⁻¹ * (r : ℝ) ^ k) <
          neckPackingMeasure k N.geometry.centers N.geometry.radius (ball (x : X) r) ∧
        neckPackingMeasure k N.geometry.centers N.geometry.radius (ball (x : X) r) <
          ENNReal.ofReal (A * (r : ℝ) ^ k)) ∧
      CountablyRectifiable k (zeroRadiusCenters N.geometry.centers N.geometry.radius)

end CheegerJiangNaber
