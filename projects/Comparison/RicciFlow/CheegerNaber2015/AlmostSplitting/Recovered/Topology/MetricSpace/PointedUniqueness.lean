/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedIsometry
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedInverse
import Mathlib.Analysis.SpecificLimits.Basic

/-! Proper pointed limits are unique up to a basepoint-preserving isometry.
Source: BBI Theorem 8.1.7, pp.273--274; here both limits are assumed proper. -/

noncomputable section
namespace Metric
open Set Filter
open scoped Topology

/-- Pointed convergence is preserved by any cofinal reindexing. -/
theorem TendstoPointedGromovHausdorff.comp
    {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)] {o : ∀ n, X n}
    {Y : Type*} [PseudoMetricSpace Y] {p : Y}
    (h : TendstoPointedGromovHausdorff X o p) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    TendstoPointedGromovHausdorff (fun n => X (φ n)) (fun n => o (φ n)) p := by
  intro R hR ε hε
  exact hφ.eventually (h R hR ε hε)

/-- Two proper pointed metric limits of the same sequence are pointed isometric. -/
theorem TendstoPointedGromovHausdorff.exists_isometryEquiv
    {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)] {o : ∀ n, X n}
    {Y Z : Type*} [MetricSpace Y] [MetricSpace Z] [ProperSpace Y] [ProperSpace Z]
    {p : Y} {q : Z} (hY : TendstoPointedGromovHausdorff X o p)
    (hZ : TendstoPointedGromovHausdorff X o q) : ∃ F : Y ≃ᵢ Z, F p = q := by
  let R : ℕ → ℝ := fun n => (n : ℝ) + 1
  let η : ℕ → ℝ := fun n => (1 / ((n : ℝ) + 1)) / 32
  have hR : ∀ n, 0 < R n := fun n => by dsimp [R]; positivity
  have hη : ∀ n, 0 < η n := fun n => by dsimp [η]; positivity
  have hηR : ∀ n, 4 * η n < R n := by
    intro n
    have hh : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
    have := Nat.cast_nonneg (α := ℝ) n
    dsimp [η, R]
    linarith
  have hηzero : Tendsto η atTop (𝓝 0) := by
    simpa [η] using (tendsto_one_div_add_atTop_nhds_zero_nat).div_const (32 : ℝ)
  have hRtop : Tendsto R atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
    · intro n; dsimp [R]; linarith
    · exact tendsto_natCast_atTop_atTop
  have hex (k : ℕ) : ∃ F : ball p (R k) → Z,
      F ⟨p, by simpa using hR k⟩ = q ∧
      (∀ a b, |dist (F a) (F b) - dist a b| ≤ 16 * η k) ∧
      ∀ z, z ∈ ball q (R k - 16 * η k) → ∃ a, dist (F a) z ≤ 16 * η k := by
    have h2R : 0 < 2 * R k := mul_pos (by norm_num) (hR k)
    have h4η : 0 < 4 * η k := mul_pos (by norm_num) (hη k)
    obtain ⟨n, hnY, hnZ⟩ := ((hY (2 * (2 * R k)) (mul_pos (by norm_num) h2R)
      (η k) (hη k)).and (hZ (2 * R k) h2R (4 * η k) h4η)).exists
    obtain ⟨f, hfbase, hfdist, hfdense⟩ := hnY
    obtain ⟨g, hgbase, hgdist, hgdense⟩ := hnZ
    have hη2R : η k < 2 * R k := by have := hηR k; have := hη k; linarith
    obtain ⟨F, hFbase, hFdist, hFdense⟩ := exists_pointed_approximation_inverse
      (o n) p (2 * R k) (η k) h2R (hη k) hη2R f hfbase hfdist hfdense
    simpa only [show 4 * (4 * η k) = 16 * η k by ring] using
      exists_pointed_approximation_comp p (o n) q (R k) (4 * η k) (hR k) h4η
        (hηR k) F g hFbase hgbase hFdist hgdist hFdense hgdense
  choose F hbase hdist hdense using hex
  exact exists_pointed_isometry_of_expanding_approximations p q R (fun n => 16 * η n)
    hR hRtop (by simpa using tendsto_const_nhds.mul hηzero) F hbase hdist hdense
end Metric
