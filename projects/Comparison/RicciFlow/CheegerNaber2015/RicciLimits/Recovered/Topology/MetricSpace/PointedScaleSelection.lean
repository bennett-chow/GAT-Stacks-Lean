/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.Geometry.Metric.PointedRescaling
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Strict source extraction at prescribed scales, radii and errors. -/

noncomputable section
open Set Metric Filter
namespace Metric

/-- Select one strictly increasing source extraction with a prescribed
approximation radius and error at every prescribed positive scale. -/
theorem TendstoPointedGromovHausdorff.exists_rescaled_approximations
    {X : ℕ → Type*} [mX : ∀ n, PseudoMetricSpace (X n)] {o : ∀ n, X n}
    {Y : Type*} [mY : PseudoMetricSpace Y] {p : Y}
    (h : TendstoPointedGromovHausdorff X o p)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (R δ : ℕ → ℝ) (hR : ∀ n, 0 < R n) (hδ : ∀ n, 0 < δ n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
      let : PseudoMetricSpace (X (φ k)) := (mX (φ k)).rescale (c k) (hc k)
      let : PseudoMetricSpace Y := mY.rescale (c k) (hc k)
      ∃ f : ball (o (φ k)) (R k) → Y,
        f ⟨o (φ k), by simpa using hR k⟩ = p ∧
        (∀ a b, |dist (f a) (f b) - dist a b| ≤ δ k) ∧
        ∀ y, y ∈ ball p (R k - δ k) → ∃ a, dist (f a) y ≤ δ k := by
  exact extraction_forall_of_eventually fun k => (h.rescale (c k) (hc k))
    (R k) (hR k) (δ k) (hδ k)
end Metric
