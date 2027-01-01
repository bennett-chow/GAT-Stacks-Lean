/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.MeasurableCompactProjection
import Mathlib.Analysis.SpecificLimits.Basic

/-! Measurable basepoint-preserving approximations from actual Hausdorff realizations. -/

noncomputable section
open Set Metric TopologicalSpace MeasureTheory
open Filter
open scoped Topology
namespace Metric

theorem exists_pointed_measurable_hausdorff_approximations
    (X : ℕ → Type*) [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)] [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    {A : Type*} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    (e : ∀ n, X n → A) (he : ∀ n, Isometry (e n)) (L : NonemptyCompacts A)
    (hL : Tendsto (fun n => hausdorffDist (range (e n)) (L : Set A)) atTop (𝓝 0))
    (o : ∀ n, X n) (p : L) (hp : Tendsto (fun n => e n (o n)) atTop (𝓝 (p : A))) :
    ∃ (F : ∀ n, X n → L) (δ : ℕ → ℝ),
      (∀ n, Measurable (F n)) ∧ (∀ n, F n (o n) = p) ∧
      (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ n x, dist (e n x) (F n x : A) ≤ δ n) ∧
      (∀ n x y, |dist (F n x) (F n y) - dist x y| ≤ 2 * δ n) ∧
      (∀ n (z : L), ∃ x : X n, dist (F n x) z ≤ 2 * δ n) := by
  classical
  let η (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hη (n : ℕ) : 0 < η n := by dsimp [η]; positivity
  choose P hPm hP using fun n => exists_measurable_approximation_to_compact L (hη n)
  let F (n : ℕ) : X n → L := ({o n} : Set (X n)).piecewise (fun _ => p) (P n ∘ e n)
  let D (n : ℕ) := hausdorffDist (range (e n)) (L : Set A)
  let δ (n : ℕ) := D n + dist (e n (o n)) (p : A) + η n
  have hm (n : ℕ) : Measurable (F n) :=
    Measurable.piecewise (measurableSet_singleton _) measurable_const
      ((hPm n).comp (he n).continuous.measurable)
  have ho (n : ℕ) : F n (o n) = p := by simp [F]
  have hδ (n : ℕ) : 0 < δ n := by
    have hd : 0 ≤ D n := hausdorffDist_nonneg
    have hp' := dist_nonneg (x := e n (o n)) (y := (p : A))
    dsimp only [δ]
    linarith [hη n]
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have h := (hL.add (hp.dist (tendsto_const_nhds (x := (p : A))))).add
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [dist_self, zero_add, D, δ, η] using h
  have hfin (n : ℕ) : hausdorffEDist (range (e n)) (L : Set A) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty _) L.nonempty
      (isCompact_range (he n).continuous).isBounded L.isCompact.isBounded
  have herr (n : ℕ) (x : X n) : dist (e n x) (F n x : A) ≤ δ n := by
    by_cases hx : x = o n
    · subst x
      rw [ho]
      have hd : 0 ≤ D n := hausdorffDist_nonneg
      dsimp only [δ]
      linarith [hη n]
    · have hf : F n x = P n (e n x) := by simp [F, hx]
      rw [hf]
      have hdist := hP n (e n x)
      have hinf := infDist_le_hausdorffDist_of_mem (mem_range_self x) (hfin n)
      dsimp only [δ, D]
      linarith [dist_nonneg (x := e n (o n)) (y := (p : A))]
  refine ⟨F, δ, hm, ho, hδ, hδlim, herr, ?_, ?_⟩
  · intro n x y
    rw [← (he n).dist_eq x y]
    have h := dist_dist_dist_le (F n x : A) (F n y : A) (e n x) (e n y)
    rw [Real.dist_eq] at h
    change |dist (F n x : A) (F n y : A) - dist (e n x) (e n y)| ≤ 2 * δ n
    have hx := herr n x
    have hy := herr n y
    rw [dist_comm (F n x : A) (e n x), dist_comm (F n y : A) (e n y)] at h
    linarith
  · intro n z
    obtain ⟨y, ⟨x, rfl⟩, hy⟩ := (isCompact_range (he n).continuous).exists_infDist_eq_dist
      (range_nonempty _) (z : A)
    have hinf := infDist_le_hausdorffDist_of_mem z.property
      (show hausdorffEDist (L : Set A) (range (e n)) ≠ ⊤ by rw [hausdorffEDist_comm]; exact hfin n)
    rw [hausdorffDist_comm] at hinf
    have hnear : dist (e n x) (z : A) ≤ D n := by rw [dist_comm, ← hy]; exact hinf
    refine ⟨x, ?_⟩
    have htri := dist_triangle (F n x : A) (e n x) (z : A)
    have hx := herr n x
    rw [dist_comm (F n x : A) (e n x)] at htri
    have hd : D n ≤ δ n := by
      dsimp only [δ]
      linarith [hη n, dist_nonneg (x := e n (o n)) (y := (p : A))]
    change dist (F n x : A) (z : A) ≤ 2 * δ n
    linarith
end Metric
