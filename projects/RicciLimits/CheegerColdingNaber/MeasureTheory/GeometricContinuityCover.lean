/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.GeometricGreedyCover
import CheegerColdingNaber.MeasureTheory.ControlledBallShrinking

/-! Quantitative greedy covers with controlled null-boundary inner radii. -/
noncomputable section
open Set Metric MeasureTheory
open scoped NNReal ENNReal

/-- The constructed geometric layers admit null-sphere inner radii above
half their original radii, with any strictly larger prescribed mass tolerance.
The quantitative radius ratio therefore survives the continuity-ball step. -/
theorem TotallyBounded.exists_geometric_continuity_cover
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set X} (hA : TotallyBounded A) (hAm : MeasurableSet A)
    (μ : Measure X) [IsFiniteMeasure μ]
    {r₀ δ : ℝ≥0} (hr₀ : 0 < r₀) (hδ : 0 < δ) (hδone : δ ≤ 1)
    {C ω : ℝ} (hC : 0 ≤ C) (hω : 0 ≤ ω)
    (hgrowth : ∀ n, ∀ z ∈ A,
      μ.real (ball z (4 * ((r₀ * (δ / 4) ^ n : ℝ≥0) : ℝ))) ≤
        C * μ.real (ball z (r₀ * (δ / 4) ^ n)))
    (hcollar : ∀ n, ∀ z ∈ A,
      μ.real (ball z ((1 + (δ : ℝ)) * ((r₀ * (δ / 4) ^ n : ℝ≥0) : ℝ)) \
        ball z (r₀ * (δ / 4) ^ n)) ≤
          ω * μ.real (ball z (r₀ * (δ / 4) ^ n)))
    {N : ℕ} (hN : 0 < N) {ε : ℝ}
    (hε : (C / (N : ℝ) + ω) * μ.real univ < ε) :
    ∃ P : ℕ → Set X, (∀ n, P n ⊆ A ∧ (P n).Finite) ∧
      ∃ s : (Σ n : Fin N, P n) → ℝ,
        (∀ j, ((δ / 4) ^ N * r₀ : ℝ≥0) / 2 < s j ∧
          0 < s j ∧ s j < (r₀ * (δ / 4) ^ (j.1 : ℕ) : ℝ≥0) ∧
          (r₀ * (δ / 4) ^ (j.1 : ℕ) : ℝ≥0) ≤ r₀ ∧
          μ (sphere j.2.val (s j)) = 0) ∧
        (∀ j k, j ≠ k → ∀ x ∈ closedBall j.2.val (s j),
          ∀ y ∈ closedBall k.2.val (s k), min (s j) (s k) ≤ dist x y) ∧
        μ (A \ ⋃ j, ball j.2.val (s j)) < ENNReal.ofReal ε := by
  classical
  obtain ⟨P, hP, hgap, hmass⟩ := hA.exists_geometric_greedy_cover μ
    hr₀ hδ hδone hC hω hgrowth hcollar
  let J := Σ n : Fin N, P n
  let : ∀ n : Fin N, Fintype (P n) := fun n => (hP n).2.fintype
  let z (j : J) : X := j.2.val
  let R (j : J) : ℝ := (r₀ * (δ / 4) ^ (j.1 : ℕ) : ℝ≥0)
  have hR (j : J) : 0 < R j := by
    dsimp only [R]
    exact_mod_cast mul_pos hr₀ (pow_pos (div_pos hδ (by norm_num)) _)
  have hu : (⋃ j : J, ball (z j) (R j)) =
      ⋃ n ∈ Finset.range N, ⋃ w ∈ P n, ball w (r₀ * (δ / 4) ^ n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨n, w⟩, hx⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr n.isLt,
        mem_iUnion₂.mpr ⟨w, w.property, hx⟩⟩
    · intro hx
      obtain ⟨n, hn, hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨w, hw, hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨⟨n, Finset.mem_range.mp hn⟩, ⟨w, hw⟩⟩, hx⟩
  have hcover : μ (A \ ⋃ j : J, ball (z j) (R j)) < ENNReal.ofReal ε := by
    have hh := ((hmass N hN).2.2).trans_lt hε
    rw [← hu] at hh
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (measureReal_nonneg)).mpr hh
  obtain ⟨s, hs, hcover'⟩ := exists_controlled_shrunk_finite_balls μ hAm
    (measure_ne_top _ _) z (fun j => R j / 2) R
    (fun j => (div_pos (hR j) (by norm_num)).le)
    (fun j => by linarith [hR j]) hcover
  refine ⟨P, hP, s, ?_, ?_, hcover'⟩
  · intro j
    have hlower : (((δ / 4) ^ N * r₀ : ℝ≥0) : ℝ) ≤ R j := by
      exact_mod_cast ((hmass N hN).2.1 j.1 j.1.isLt).1
    exact ⟨by linarith [(hs j).2.1], (hs j).1, (hs j).2.2.1,
      ((hmass N hN).2.1 j.1 j.1.isLt).2, (hs j).2.2.2⟩
  · intro j k hjk x hx y hy
    have hne : (j.1 : ℕ) ≠ k.1 ∨ j.2.val ≠ k.2.val := by
      by_cases hn : j.1 = k.1
      · right
        intro hz
        apply hjk
        obtain ⟨n, a⟩ := j
        obtain ⟨m, b⟩ := k
        dsimp only at hn hz
        subst m
        have hab : a = b := Subtype.ext hz
        cases hab
        rfl
      · exact Or.inl (fun hh => hn (Fin.ext hh))
    have hxy := hgap j.1 k.1 j.2.val j.2.property k.2.val k.2.property hne
      x (closedBall_subset_closedBall (hs j).2.2.1.le hx)
      y (closedBall_subset_closedBall (hs k).2.2.1.le hy)
    exact (min_le_min (hs j).2.2.1.le (hs k).2.2.1.le).trans hxy
