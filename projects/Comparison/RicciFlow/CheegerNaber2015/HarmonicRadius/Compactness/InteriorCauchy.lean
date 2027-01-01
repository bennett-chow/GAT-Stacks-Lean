/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.IntegratedComparison
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Density

/-! # Local strong Cauchy control of first derivatives from scalar flux bounds -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace DifferentialGeometry.HarmonicRadius
open Tensor.Coordinates

variable {n : ℕ}

theorem gradient_energy_cauchy_of_scalar_flux
    {a : ℕ → ModelIndex n → ModelIndex n → Coordinates n → ℝ} {u : ℕ → Coordinates n → ℝ}
    {U : Set (Coordinates n)} {J K₀ P B : ℝ} (hB : 0 ≤ B) (hK₀ : 0 ≤ K₀) (hJ : 0 ≤ J)
    (hb : ∀ i, ScalarFluxBounds (a i) (u i) U J K₀ P B) (hU : IsOpen U)
    (hc : ∀ K : Set (Coordinates n), IsCompact K → K ⊆ U → ∀ ε > 0, ∃ N : ℕ,
      ∀ i ≥ N, ∀ j ≥ N, ∀ x ∈ K, |u i x - u j x| ≤ ε ∧
        ∀ l t, |a i l t x - a j l t x| ≤ ε)
    {S : Set (Coordinates n)} (hS : IsCompact S) (hSU : S ⊆ U) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      (∫ x in S, ∑ l : ModelIndex n,
        (partialDeriv l (u i) x - partialDeriv l (u j) x) ^ 2) < ε := by
  obtain ⟨d, χ, _, _, hχ, hk, hχr, hχS, hKU⟩ :=
    Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood hS hU hSU
  let K := tsupport χ
  have hK : IsCompact K := hk
  have hχ1 (x) (hx : x ∈ S) := hχS x (Metric.self_subset_cthickening S hx)
  have hSK : S ⊆ K := fun x hx => subset_tsupport χ (by
    change χ x ≠ 0
    rw [hχ1 x hx]
    norm_num)
  obtain ⟨E, hE⟩ := hK.bddAbove_image (hχ.continuous_fderiv (by simp)).norm.continuousOn
  let D := |E| * modelBasisBound n
  have hD : 0 ≤ D := mul_nonneg (abs_nonneg _) (modelBasisBound_pos n).le
  have hχD (x) (hx : x ∈ K) (l : ModelIndex n) : |partialDeriv l χ x| ≤ D :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      ((hE (mem_image_of_mem _ hx)).trans (le_abs_self E)) (modelBasis_norm_bounds l).1
      (norm_nonneg _) (abs_nonneg _))
  let C := B * fluxTestError n J K₀ P D 1 1 * volume.real K
  let η := ε / (|C| + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨N, hN⟩ := hc K hK hKU η hη
  refine ⟨N, fun i hi j hj => ?_⟩
  apply (setIntegral_gradient_difference_sq_le hB hK₀ hJ hD hη.le hη.le (hb i) (hb j) hU hK
    hKU hSK hS.measurableSet hχ Subset.rfl (fun x _ => hχr ⟨x, rfl⟩) hχ1 hχD
    (fun x hx => (hN i hi j hj x hx).1) (fun x hx => (hN i hi j hj x hx).2)).trans_lt
  calc
    _ = η * C := by dsimp only [C, fluxTestError]; ring
    _ < η * (|C| + 1) := mul_lt_mul_of_pos_left (by linarith [le_abs_self C]) hη
    _ = ε := div_mul_cancel₀ _ (by positivity)

end DifferentialGeometry.HarmonicRadius
