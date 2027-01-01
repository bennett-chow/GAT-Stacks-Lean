/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! Sharp constants pass to the actual compact Hausdorff limit restriction. -/
noncomputable section
open Set Filter Metric
open scoped Topology NNReal ENNReal

/-- Uniform realization convergence and converging source Lipschitz constants
control the sharp Lipschitz constant on the actual compact limit set. Source
points are chosen from the same compact images, using their Hausdorff distance. -/
theorem LipschitzWith.lipschitzOnWith_of_sharp_realization_limit
    {X : ℕ → Type*} {Z : Type*} [MetricSpace Z]
    (e : ∀ i, X i → Z) (himage : ∀ i, IsCompact (range (e i)))
    (hne : ∀ i, (range (e i)).Nonempty)
    {S : Set Z} (hS : IsCompact S) (hSne : S.Nonempty)
    (hHaus : Tendsto (fun i => hausdorffDist (range (e i)) S) atTop (𝓝 0))
    (u : ∀ i, X i → ℝ) {C : ℕ → ℝ≥0} {L B : ℝ≥0}
    (hC : Tendsto (fun i => (C i : ℝ)) atTop (𝓝 (L : ℝ)))
    (hu : ∀ i x y, |u i x - u i y| ≤ (C i : ℝ) * dist (e i x) (e i y))
    {F : Z → ℝ} (hF : LipschitzWith B F)
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝 0))
    (hclose : ∀ i x, |u i x - F (e i x)| ≤ τ i) : LipschitzOnWith L F S := by
  have hnear : ∀ i x, x ∈ S → ∃ a : X i,
      dist x (e i a) ≤ hausdorffDist (range (e i)) S := by
    intro i x hx
    obtain ⟨w, ⟨a, rfl⟩, hw⟩ := (himage i).exists_infDist_eq_dist (hne i) x
    refine ⟨a, ?_⟩
    rw [← hw]
    have hfin : hausdorffEDist S (range (e i)) ≠ ∞ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded hSne (hne i) hS.isBounded
        (himage i).isBounded
    have hh := infDist_le_hausdorffDist_of_mem hx hfin
    rwa [hausdorffDist_comm] at hh
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hbound (i : ℕ) : |F x - F y| ≤
      (C i : ℝ) * dist x y + 2 * ((B : ℝ) + C i) * hausdorffDist (range (e i)) S +
        2 * τ i := by
    obtain ⟨a, ha⟩ := hnear i x hx
    obtain ⟨b, hb⟩ := hnear i y hy
    have hFx : |F x - F (e i a)| ≤ (B : ℝ) * hausdorffDist (range (e i)) S := by
      have hh := hF.dist_le_mul x (e i a)
      simp only [Real.dist_eq] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left ha B.coe_nonneg)
    have hFy : |F (e i b) - F y| ≤ (B : ℝ) * hausdorffDist (range (e i)) S := by
      have hh := hF.dist_le_mul y (e i b)
      simp only [Real.dist_eq] at hh
      have hh' : |F (e i b) - F y| ≤ (B : ℝ) * dist y (e i b) := by
        simpa only [abs_sub_comm] using hh
      exact hh'.trans (mul_le_mul_of_nonneg_left hb B.coe_nonneg)
    have hxa : |F x - u i a| ≤ (B : ℝ) * hausdorffDist (range (e i)) S + τ i := by
      have ht := abs_sub_le (F x) (F (e i a)) (u i a)
      rw [abs_sub_comm (F (e i a)) (u i a)] at ht
      linarith [hclose i a]
    have hby : |u i b - F y| ≤ (B : ℝ) * hausdorffDist (range (e i)) S + τ i := by
      have ht := abs_sub_le (u i b) (F (e i b)) (F y)
      linarith [hclose i b]
    have hd : dist (e i a) (e i b) ≤ dist x y + 2 * hausdorffDist (range (e i)) S := by
      have h1 := dist_triangle (e i a) x (e i b)
      have h2 := dist_triangle x y (e i b)
      rw [dist_comm (e i a) x] at h1
      linarith
    have hv := (hu i a b).trans (mul_le_mul_of_nonneg_left hd (C i).coe_nonneg)
    have h1 := abs_sub_le (F x) (u i a) (F y)
    have h2 := abs_sub_le (u i a) (u i b) (F y)
    nlinarith
  have ht : Tendsto (fun i =>
      (C i : ℝ) * dist x y + 2 * ((B : ℝ) + C i) * hausdorffDist (range (e i)) S + 2 * τ i)
      atTop (𝓝 ((L : ℝ) * dist x y)) := by
    simpa only [mul_zero, add_zero] using
      ((hC.mul_const (dist x y)).add (((tendsto_const_nhds.add hC).const_mul 2).mul hHaus)).add
        (hτ.const_mul 2)
  simpa only [Real.dist_eq] using ge_of_tendsto ht (Eventually.of_forall hbound)
