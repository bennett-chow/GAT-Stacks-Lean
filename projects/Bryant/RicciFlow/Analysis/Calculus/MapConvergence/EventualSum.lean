/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.LocalScalarAlgebra

/-! # Finite sums of eventually smooth coordinate families -/
noncomputable section
open Set Filter DifferentialGeometry.CheegerGromovCompactness
open scoped Topology ContDiff BigOperators
namespace RicciFlow.Analysis
variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

theorem mapCInf_sum_eventually {D : Set V} (hD : IsOpen D)
    {f : ι → ℕ → V → ℝ} {g : ι → V → ℝ}
    (hc : ∀ i, MapCInfConvergenceOnCompacts D (f i) (g i))
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) D) (hf : ∀ i, ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f i n) D) :
    MapCInfConvergenceOnCompacts D (fun n x => ∑ i, f i n x) (fun x => ∑ i, g i x) := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.eventually_all.mpr hf)
  let F (i : ι) (n : ℕ) := if N ≤ n then f i n else g i
  have hsame (i : ι) : ∀ᶠ n in atTop, F i n = f i n :=
    (eventually_ge_atTop N).mono fun _ hn => ite_eq_left hn
  have hFc (i : ι) (n : ℕ) : ContDiffOn ℝ ∞ (F i n) D := by
    by_cases hn : N ≤ n
    · simpa only [F, ite_eq_left hn] using hN n hn i
    · simpa only [F, ite_eq_right hn] using hg i
  have hh := Compactness.mapCInfConvergence_sum_on hD
    (fun i => (hc i).congr_eventually hD ((hsame i).mono fun n hn x _ => congrFun hn x)
      (eqOn_refl _ _)) hFc hg
  apply hh.congr_eventually hD _ (eqOn_refl _ _)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact fun x _ => by simp only [F, ite_eq_left hn]

/-- Coordinatewise smooth convergence gives smooth convergence of the finite
tuple when the coordinate families are only eventually smooth on the domain. -/
theorem mapCInf_pi_eventually {D : Set V} (hD : IsOpen D)
    {f : ι → ℕ → V → ℝ} {g : ι → V → ℝ}
    (hc : ∀ i, MapCInfConvergenceOnCompacts D (f i) (g i))
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) D) (hf : ∀ i, ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f i n) D) :
    MapCInfConvergenceOnCompacts D (fun n x i => f i n x) (fun x i => g i x) := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.eventually_all.mpr hf)
  let F (i : ι) (n : ℕ) := if N ≤ n then f i n else g i
  have hsame (i : ι) : ∀ᶠ n in atTop, F i n = f i n :=
    (eventually_ge_atTop N).mono fun _ hn => ite_eq_left hn
  have hFc (i : ι) (n : ℕ) : ContDiffOn ℝ ∞ (F i n) D := by
    by_cases hn : N ≤ n
    · simpa only [F, ite_eq_left hn] using hN n hn i
    · simpa only [F, ite_eq_right hn] using hg i
  have hh := mapCInfConvergence_pi hD
    (fun i => (hc i).congr_eventually hD ((hsame i).mono fun _ hn x _ => congrFun hn x)
      (eqOn_refl _ _)) hFc hg
  apply hh.congr_eventually hD _ (eqOn_refl _ _)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact fun x _ => by simp only [F, ite_eq_left hn]

end RicciFlow.Analysis
