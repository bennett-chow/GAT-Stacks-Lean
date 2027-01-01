/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Strata.Definitions
import RicciFlow.CheegerJiangNaber.LimitGeometry
import RicciFlow.CheegerNaber2015.Stratification.Closed

/-! Closedness and measurability for the source's half-open scale interval. -/

noncomputable section
open Set
open scoped NNReal
universe u

namespace Metric
variable {X : Type u} [MetricSpace X] [ProperSpace X]

/-- Each failure-of-symmetry condition is closed in the center. Arbitrary
intersections preserve closedness, including an open upper interval of scales. -/
theorem isClosed_quantitativeStratumLT
    (hseg : ∀ a b : X, ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b)
    (k : ℕ) (ε : ℝ) (r R : ℝ≥0) : IsClosed (quantitativeStratumLT k ε r R X) := by
  have he : quantitativeStratumLT k ε r R X =
      ⋂ s : ℝ≥0, ⋂ (_ : r ≤ s), ⋂ (_ : 0 < s), ⋂ (_ : s < R),
        {x : X | IsQuantitativelySymmetric (k + 1) ε s x}ᶜ := by
    ext x
    simp [quantitativeStratumLT]
  rw [he]
  exact isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => (isOpen_setOf_isQuantitativelySymmetric hseg _ ε s).isClosed_compl

theorem measurableSet_localQuantitativeStratum [MeasurableSpace X] [BorelSpace X]
    (hseg : ∀ a b : X, ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b)
    (k : ℕ) (ε : ℝ) (r R : ℝ≥0) (p : X) :
    MeasurableSet (localQuantitativeStratum k ε r R p) :=
  isOpen_ball.measurableSet.inter (isClosed_quantitativeStratumLT hseg k ε r R).measurableSet

end Metric

namespace CheegerJiangNaber
variable {n : ℕ} {v : ℝ} {X : Type u} [MetricSpace X] [ProperSpace X]
  [MeasurableSpace X] [BorelSpace X] {p : X}

/-- In the actual noncollapsed Ricci-limit setting, measurability of quantitative
strata is a theorem and need not be added as an external assumption. -/
theorem IsNoncollapsedRicciLimit.measurableSet_localQuantitativeStratum
    (h : IsNoncollapsedRicciLimit n v p) (hn : 0 < n)
    (k : ℕ) (ε : ℝ) (r R : ℝ≥0) :
    MeasurableSet (Metric.localQuantitativeStratum k ε r R p) :=
  Metric.measurableSet_localQuantitativeStratum (h.exists_geodesic hn) k ε r R p

end CheegerJiangNaber
