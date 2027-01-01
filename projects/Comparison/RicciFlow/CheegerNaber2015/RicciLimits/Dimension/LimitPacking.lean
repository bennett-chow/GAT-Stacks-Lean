/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Dimension.StratumTransfer
import RicciFlow.CheegerNaber2015.RicciLimits.Dimension.TubePacking
import RicciFlow.CheegerNaber2015.Stratification.BasedConeBalls

/-! Quantitative packing on the limiting metric space from the original smooth tube estimates. -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
universe u
namespace Metric

/-- Quantitative stratum packings in the limit lift to disjoint volume-tested balls in
a sufficiently close original space. No limit measure or volume-convergence theorem is needed. -/
theorem TendstoPointedGromovHausdorff.stratum_packing {A : ℕ → Type u} [∀ i, MetricSpace (A i)]
    [∀ i, ProperSpace (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)]
    {o : ∀ i, A i} {X : Type u} [MetricSpace X] [ProperSpace X] {p : X}
    (h : TendstoPointedGromovHausdorff A o p) (μ : ∀ i, Measure (A i)) {n k : ℕ}
    {ε η C v : ℝ} (hε : 0 < ε) (hv : 0 < v) (hC : 0 ≤ C)
    (hseg : ∀ i (a b : A i), ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b)
    (hT : ∀ i, HasQuantitativeStratumTubeBound (μ i) (ball (o i) 1) n k (ε / 2) η C)
    (hmass : ∀ i (x : A i), x ∈ ball (o i) 1 → ∀ r : ℝ≥0, 0 < r → r ≤ 1 →
      ENNReal.ofReal (v * (r : ℝ) ^ n) ≤ μ i (ball x r))
    {r : ℝ≥0} (hr : 0 < r) (hr₁ : r ≤ 1) {ι : Type*} [Fintype ι] (y : ι → X)
    (hy : ∀ j, y j ∈ quantitativeStratum k ε r X ∩ closedBall p (1 / 2 : ℝ))
    (hsep : Pairwise fun i j => 4 * (r : ℝ) ≤ dist (y i) (y j)) :
    (Fintype.card ι : ℝ) * (r : ℝ) ^ ((k : ℝ) + η) ≤ C / v := by
  let δ := min (r : ℝ) (min (1 / 4) (ε * r / 13))
  have hr' : 0 < (r : ℝ) := hr
  have hδ : 0 < δ := lt_min hr' (lt_min (by norm_num) (by positivity))
  have hδr : δ ≤ r := min_le_left _ _
  have hδ₁ : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε * r / 13 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨i, ⟨D⟩⟩ := (h.eventually_ballCorrespondence (by norm_num : (0 : ℝ) ≤ 4) hδ).exists
  choose x hx using fun j => D.cover_right (y j) ((hy j).2.trans (by norm_num : (1 / 2 : ℝ) ≤ 4))
  have hx' j := D.mem_source_quantitativeStratum hε hδr hδ₁ (by linarith) (hseg i) (hx j)
    (hy j).2 (hy j).1
  apply card_mul_rpow_le_of_stratum_tube (μ i) hv hC (hT i) hr hr₁ x hx' _ (fun j =>
    hmass i (x j) (hx' j).2 r hr hr₁)
  intro j l hjl
  have hl := (abs_le.mp (D.distortion (hx j) (hx l))).1
  linarith [hsep hjl]

end Metric
