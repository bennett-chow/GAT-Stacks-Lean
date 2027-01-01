/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Topology.MetricSpace.SeparatedCover

/-! # Finite separated covers with centers in a possibly nonclosed sublevel set -/
noncomputable section
open Set Metric
open scoped ENNReal NNReal
namespace DifferentialGeometry.FourManifold

theorem exists_finite_separated_net_in_subset {X : Type*} [PseudoMetricSpace X]
    {A K : Set X} (hK : IsCompact K) (hA : A ⊆ K) {r : ℝ} (hr : 0 < r) :
    ∃ T : Finset X, (T : Set X) ⊆ A ∧ ((T : Set X).Pairwise fun x y => r ≤ dist x y) ∧
      ∀ x ∈ A, ∃ t ∈ T, dist x t ≤ r := by
  classical
  let R : ℝ≥0 := ⟨r, hr.le⟩
  have hR : R ≠ 0 := fun h => hr.ne' (congrArg (fun t : ℝ≥0 => (t : ℝ)) h)
  obtain ⟨C, _, hfin, hcov⟩ := exists_finite_isCover_of_isCompact
    (ε := R / 2) (div_ne_zero hR (by norm_num)) hK
  have hp : packingNumber R A ≠ ⊤ := by
    apply ne_top_of_le_ne_top (encard_ne_top_iff.mpr hfin)
    have h := (packingNumber_two_mul_le_externalCoveringNumber (R/2) A).trans
      ((hcov.anti hA).externalCoveringNumber_le_encard)
    simpa only [show 2 * (R/2) = R by ring] using h
  let T := maximalSeparatedSet R A
  have hf : T.Finite := encard_ne_top_iff.mp ((encard_maximalSeparatedSet hp).symm ▸ hp)
  refine ⟨hf.toFinset, by simpa [T] using maximalSeparatedSet_subset (ε := R) (A := A), ?_, ?_⟩
  · intro x hx y hy hne
    have h := isSeparated_maximalSeparatedSet (ε := R) (A := A)
      (hf.mem_toFinset.mp hx) (hf.mem_toFinset.mp hy) hne
    have hh : ENNReal.ofReal r < edist x y := by
      rw [ENNReal.ofReal_eq_coe_nnreal hr.le]
      exact h
    rw [edist_dist] at hh
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mp hh).le
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp (isCover_iff_subset_iUnion_closedBall.mp
      (isCover_maximalSeparatedSet hp) hx)
    exact ⟨t, hf.mem_toFinset.mpr ht, hxt⟩

end DifferentialGeometry.FourManifold
