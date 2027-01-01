/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.LimitChart
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.Pointed

/-! # Euclidean metric charts pass to proper pointed Gromov–Hausdorff limits -/

noncomputable section

open Set Metric Filter
open scoped Topology NNReal

namespace Metric

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

private theorem approximate_chart_of_pointed_approximation {n : ℕ} {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {c : X} {p : Y}
    {a A ρ R δ : ℝ} {C : ℝ≥0} (haA : a < A) (hA : 0 < A)
    (hδ : 0 ≤ δ) (hCA : C * A < R) (hρR : ρ < R) (hR : 0 < R)
    (hc : AdmitsEuclideanMetricChart n c a A ρ C) (f : ball c R → Y)
    (hb : f ⟨c, mem_ball_self hR⟩ = p)
    (hd : ∀ x y, |dist (f x) (f y) - dist x y| ≤ δ)
    (hden : ∀ y ∈ ball p (R - δ), ∃ x, dist (f x) y ≤ δ) :
    ∃ F : Euc n → Y, F 0 = p ∧
      (∀ z ∈ ball 0 A, ∀ w ∈ ball 0 A, dist (F z) (F w) ≤ C * dist z w + δ) ∧
      (∀ z ∈ closedBall 0 a, ∀ w ∈ closedBall 0 a,
        dist z w ≤ C * (dist (F z) (F w) + δ)) ∧
      ∀ y ∈ ball p (ρ - 2 * δ), ∃ w ∈ closedBall 0 a, dist (F w) y ≤ δ := by
  classical
  obtain ⟨φ, hφ0, hφ, hlow, hcov⟩ := hc
  have hmap : MapsTo φ (ball 0 A) (ball c R) := by
    intro v hv
    have h := hφ.dist_le_mul v hv 0 (mem_ball_self hA)
    rw [hφ0] at h
    exact h.trans_lt ((mul_le_mul_of_nonneg_left (mem_ball.mp hv).le C.coe_nonneg).trans_lt hCA)
  let F (v : Euc n) := if hv : v ∈ ball 0 A then f ⟨φ v, hmap hv⟩ else p
  have hF (v : Euc n) (hv : v ∈ ball 0 A) : F v = f ⟨φ v, hmap hv⟩ := dite_eq_left hv
  have hin : closedBall (0 : Euc n) a ⊆ ball 0 A := closedBall_subset_ball haA
  have hb' : F 0 = p := by rw [hF _ (mem_ball_self hA)]; simpa only [hφ0] using hb
  refine ⟨F, hb', ?_, ?_, ?_⟩
  · intro v hv w hw
    rw [hF v hv, hF w hw]
    have h := (abs_le.mp (hd ⟨φ v, hmap hv⟩ ⟨φ w, hmap hw⟩)).2
    change dist _ _ - dist (φ v) (φ w) ≤ δ at h
    linarith [hφ.dist_le_mul v hv w hw]
  · intro v hv w hw
    rw [hF v (hin hv), hF w (hin hw)]
    apply (hlow v hv w hw).trans
    apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
    have h := (abs_le.mp (hd ⟨φ v, hmap (hin hv)⟩ ⟨φ w, hmap (hin hw)⟩)).1
    change -δ ≤ dist _ _ - dist (φ v) (φ w) at h
    linarith
  · intro y hy
    change dist y p < ρ - 2 * δ at hy
    obtain ⟨z, hz⟩ := hden y (show dist y p < R - δ by linarith)
    have hd0 := (abs_le.mp (hd z ⟨c, mem_ball_self hR⟩)).1
    rw [hb] at hd0
    change -δ ≤ dist (f z) p - dist z.val c at hd0
    have hzc : z.val ∈ ball c ρ := by
      change dist z.val c < ρ
      linarith [dist_triangle (f z) y p]
    obtain ⟨w, hw, hφw⟩ := hcov hzc
    refine ⟨w, hw, ?_⟩
    rwa [hF w (hin hw), show (⟨φ w, hmap (hin hw)⟩ : ball c R) = z from Subtype.ext hφw]

/-- Uniform bi-Lipschitz charts at the basepoints of a pointed sequence
give a metric chart in the limit with identical radii and constants. -/
theorem TendstoPointedGromovHausdorff.admitsEuclideanMetricChart {n : ℕ}
    {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] {o : ∀ i, X i}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] {p : Y}
    (h : TendstoPointedGromovHausdorff X o p) {a A ρ : ℝ} {C : ℝ≥0}
    (haA : a < A) (hA : 0 < A) (hρ : 0 < ρ)
    (hc : ∀ᶠ i in atTop, AdmitsEuclideanMetricChart n (o i) a A ρ C) :
    AdmitsEuclideanMetricChart n p a A ρ C := by
  let R := C * A + ρ + 1
  let δ (j : ℕ) := 1 / ((j : ℝ) + 1)
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hR : 0 < R := by dsimp [R]; positivity
  have hCA : C * A < R := by dsimp [R]; linarith
  have hρR : ρ < R := by dsimp [R]; linarith [mul_nonneg C.coe_nonneg hA.le]
  have he (j : ℕ) := ((h R hR _ (hδ j)).and hc).exists
  choose i f hf using fun j => show ∃ i, ∃ f : ball (o i) R → Y,
    (f ⟨o i, mem_ball_self hR⟩ = p ∧ (∀ x y, |dist (f x) (f y) - dist x y| ≤ δ j) ∧
    ∀ y ∈ ball p (R - δ j), ∃ x, dist (f x) y ≤ δ j) ∧
    AdmitsEuclideanMetricChart n (o i) a A ρ C from by
      obtain ⟨i, ⟨f, hf⟩, hci⟩ := he j
      exact ⟨i, f, hf, hci⟩
  choose F hbase hupper hlower hcover using fun j =>
    approximate_chart_of_pointed_approximation haA hA (hδ j).le hCA hρR hR
      (hf j).2 (f j) (hf j).1.1 (hf j).1.2.1 (hf j).1.2.2
  apply admitsEuclideanMetricChart_of_approximate_charts p haA hA F hδ0
  · simpa only [hbase] using (tendsto_const_nhds (x := p) (f := (atTop : Filter ℕ)))
  · exact Eventually.of_forall hupper
  · exact Eventually.of_forall hlower
  · intro y hy
    have hh : 0 < ρ - dist y p := sub_pos.mpr hy
    have hsmall : Tendsto (fun j => 2 * δ j) atTop (𝓝 0) := by simpa using hδ0.const_mul 2
    filter_upwards [hsmall.eventually_lt_const hh] with j hj
    exact hcover j y (show dist y p < ρ - 2 * δ j by linarith)

end Metric
