/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.GreedyLayerSeparation
import CheegerColdingNaber.MeasureTheory.GreedyLayerMass
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Actual ball unions in the quantitative greedy construction. -/
noncomputable section
open Set Metric MeasureTheory Function
open scoped NNReal ENNReal BigOperators

/-- Finite nets constructed in actual residual sets have quantitatively small
uncovered measure, provided the measure has the stated ball growth and collar
bounds. No separated cover or residual mass estimate is assumed. -/
theorem TotallyBounded.exists_greedy_ball_cover_mass
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set X} (hA : TotallyBounded A) (μ : Measure X) [IsFiniteMeasure μ]
    (r : ℕ → ℝ≥0) (hr : ∀ n, 0 < r n) {δ C ω : ℝ}
    (hC : 0 ≤ C) (hω : 0 ≤ ω)
    (hscale : ∀ l k, l < k → 2 * (r k : ℝ) ≤ δ * r l)
    (hgrowth : ∀ n, ∀ z ∈ A, μ.real (ball z (4 * (r n : ℝ))) ≤
      C * μ.real (ball z (r n)))
    (hcollar : ∀ n, ∀ z ∈ A,
      μ.real (ball z ((1 + δ) * (r n : ℝ)) \ ball z (r n)) ≤
        ω * μ.real (ball z (r n))) :
    ∃ P : ℕ → Set X,
      (∀ n, P n ⊆ A ∧ (P n).Finite) ∧
      (∀ l k, ∀ z ∈ P l, ∀ w ∈ P k, (l ≠ k ∨ z ≠ w) →
        ∀ x ∈ closedBall z (r l), ∀ y ∈ closedBall w (r k),
          min (r l : ℝ) (r k) ≤ dist x y) ∧
      ∀ N : ℕ, 0 < N →
        μ.real (A \ ⋃ n ∈ Finset.range N, ⋃ z ∈ P n, ball z (r n)) ≤
          (C / (N : ℝ) + ω) * μ.real univ := by
  classical
  obtain ⟨T, P, hT, hdata, hgap⟩ :=
    hA.exists_separated_greedy_cover_layers r hr hscale
  let E (n : ℕ) : Set X := ⋃ z ∈ P n, ball z (r n)
  let O (n : ℕ) : Set X := ⋃ z ∈ P n, ball z ((1 + δ) * (r n : ℝ))
  have hpos (n : ℕ) : (0 : ℝ) < r n := by exact_mod_cast hr n
  have hballDis (l k : ℕ) (z : X) (hz : z ∈ P l) (w : X) (hw : w ∈ P k)
      (hne : l ≠ k ∨ z ≠ w) : Disjoint (ball z (r l)) (ball w (r k)) := by
    rw [disjoint_left]
    intro x hx hy
    have hh := hgap l k z hz w hw hne x (ball_subset_closedBall hx)
      x (ball_subset_closedBall hy)
    rw [dist_self] at hh
    exact (not_le_of_gt (lt_min (hpos l) (hpos k))) hh
  have hEmeas (n : ℕ) : MeasurableSet (E n) :=
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball).measurableSet
  have hdis : Pairwise (Disjoint on E) := by
    intro l k hlk
    change Disjoint (E l) (E k)
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨z, hz, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨w, hw, hy⟩ := mem_iUnion₂.mp hy
    exact (Set.disjoint_left.mp (hballDis l k z hz w hw (Or.inl hlk))) hx hy
  have hsum (n : ℕ) :
      μ.real (E n) = ∑ z ∈ (hdata n).2.2.1.toFinset, μ.real (ball z (r n)) := by
    have heq : E n = ⋃ z ∈ (hdata n).2.2.1.toFinset, ball z (r n) := by
      simp only [E, Set.Finite.mem_toFinset]
    rw [heq]
    apply measureReal_biUnion_finset
    · intro z hz w hw hzw
      exact hballDis n n z ((hdata n).2.2.1.mem_toFinset.mp hz)
        w ((hdata n).2.2.1.mem_toFinset.mp hw) (Or.inr hzw)
    · exact fun _ _ => isOpen_ball.measurableSet
    · exact fun _ _ => measure_ne_top _ _
  have hcover (n : ℕ) : μ.real (T n) ≤ C * μ.real (E n) := by
    have hsub : T n ⊆ ⋃ z ∈ (hdata n).2.2.1.toFinset, ball z (4 * (r n : ℝ)) := by
      intro x hx
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp
        ((isCover_iff_subset_iUnion_closedBall.mp (hdata n).2.2.2.2.1) hx)
      refine mem_iUnion₂.mpr ⟨z, (hdata n).2.2.1.mem_toFinset.mpr hz, ?_⟩
      change dist x z < 4 * (r n : ℝ)
      have hh : dist x z ≤ 3 * (r n : ℝ) := by
        simpa only [mem_closedBall, NNReal.coe_mul, NNReal.coe_ofNat] using hxz
      linarith [hpos n]
    apply (measureReal_mono hsub (measure_ne_top _ _)).trans
    apply (measureReal_biUnion_finset_le _ _).trans
    rw [hsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun z hz =>
      hgrowth n z ((hdata n).1 ((hdata n).2.1 ((hdata n).2.2.1.mem_toFinset.mp hz)))
  have hcollar' (n : ℕ) : μ.real (O n \ E n) ≤ ω * μ.real (E n) := by
    have hsub : O n \ E n ⊆ ⋃ z ∈ (hdata n).2.2.1.toFinset,
        ball z ((1 + δ) * (r n : ℝ)) \ ball z (r n) := by
      intro x hx
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hx.1
      exact mem_iUnion₂.mpr ⟨z, (hdata n).2.2.1.mem_toFinset.mpr hz,
        hxz, fun hh => hx.2 (mem_iUnion₂.mpr ⟨z, hz, hh⟩)⟩
    apply (measureReal_mono hsub (measure_ne_top _ _)).trans
    apply (measureReal_biUnion_finset_le _ _).trans
    rw [hsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun z hz =>
      hcollar n z ((hdata n).1 ((hdata n).2.1 ((hdata n).2.2.1.mem_toFinset.mp hz)))
  refine ⟨P, fun n => ⟨(hdata n).2.1.trans (hdata n).1, (hdata n).2.2.1⟩,
    hgap, ?_⟩
  intro N hN
  exact measureReal_uncovered_le_of_greedy_layers μ A T E O hT
    (fun n => (hdata n).2.2.2.2.2) hEmeas hdis hC hω hcover hcollar' hN
