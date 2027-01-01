/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.PackingBoundsContract

/-! The inactive neck case has no admissible local packing tests. -/

noncomputable section
open Set Metric MeasureTheory
open scoped NNReal
namespace CheegerJiangNaber.NeckGeometry
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- If no center has radius at most one, the local test-scale interval is
empty. This proves the packing conclusion without inferring a harmonic map
from a possibly empty symmetry interval. -/
theorem hasAdmissiblePackingBounds_of_inactive (N : NeckGeometry n k δ η p)
    (hinactive : ¬ ∃ x : N.centers, N.radius x ≤ 1) {A : ℝ} (hA : 0 < A) :
    HasAdmissibleNeckPackingBounds N A := by
  refine ⟨hA, ?_⟩
  intro x _r _hr hrx hr1 _hball
  exact False.elim (hinactive ⟨x, hrx.trans hr1⟩)

end CheegerJiangNaber.NeckGeometry
