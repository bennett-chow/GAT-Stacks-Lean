/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularExponentialProfile

/-! A uniform inner height collar for the explicit exponential profile. -/
noncomputable section
open Set
open scoped Topology ContDiff
namespace DifferentialGeometry.Analysis

/-- Every prescribed height below one holds on a positive inner collar of the
actual exponential profile. The collar depends only on the profile parameters. -/
theorem exists_annular_exponential_inner_collar {m : ℝ} (hm : 0 ≤ m)
    {t : ℝ} (ht : t < 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ r ∈ Icc 1 (1 + η), t ≤ annularExponentialProfile (3 * m + 1) 2 r := by
  obtain ⟨_, hΦ, _, hΦ1, _, _, _⟩ :=
    annular_exponential_profile_properties hm (by norm_num : (1 : ℝ) < 2)
  obtain ⟨ε, hε, hbound⟩ := Metric.continuousAt_iff.mp (hΦ.continuous.continuousAt (x := 1))
    ((1 - t) / 2) (by linarith)
  let η := min (ε / 2) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hηε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  refine ⟨η, hη, hη1, ?_⟩
  intro r hr
  have hdr : dist r 1 < ε := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
    linarith [hr.2]
  have hh := hbound hdr
  rw [hΦ1, Real.dist_eq] at hh
  have hl := (abs_lt.mp hh).1
  linarith
end DifferentialGeometry.Analysis
