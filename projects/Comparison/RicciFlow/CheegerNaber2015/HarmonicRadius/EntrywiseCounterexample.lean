/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.LinearModel

/-!
# Entrywise control admits severe compression in high-dimensional flat space

The examples here are actual affine harmonic charts of the Euclidean metric.
Every entry meets (2.10) on every ball. For n ≥ 1000 their lower length
distortion can be arbitrarily close to zero.
-/

noncomputable section
open Set Manifold
open scoped Manifold ContDiff InnerProductSpace ENNReal
namespace DifferentialGeometry.HarmonicRadius
open Geometry.Operator Geometry.Connection

private theorem euclidean_linear_harmonic {n : ℕ} (L : Coordinates n →L[ℝ] ℝ) (y : Coordinates n) :
    laplacian (LeviCivita euclideanMetric) euclideanMetric L y = 0 := by
  let v := (InnerProductSpace.toDual ℝ (Coordinates n)).symm L
  let V (_ : Fin 1) := v
  let ε := ‖v‖ + |⟪v, v⟫_ℝ - 1| + 1
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hs := isComponentSplittingOnBall_euclidean_of_gram V y (r := 1) zero_lt_one hε
    (fun _ => by dsimp [V, ε]; linarith [abs_nonneg (⟪v, v⟫_ℝ - 1)]) (fun i j => by
      simp only [Subsingleton.elim i j, ↓reduceIte, sq_lt_sq, abs_of_pos hε]
      dsimp [V, ε]
      linarith [norm_nonneg v])
  have hy : y ∈ riemannianBallOf euclideanMetric y 1 := by
    change riemannianEDistOf euclideanMetric y y < ENNReal.ofReal 1
    rw [riemannianEDistOf_self, ENNReal.ofReal_one]
    exact zero_lt_one
  have he : inner ℝ (V 0) = (L : Coordinates n → ℝ) := by
    funext z
    exact InnerProductSpace.toDual_symm_apply
  exact he ▸ hs.harmonic 0 y hy

namespace LinearModel

def chart (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a) :
    OpenPartialHomeomorph (Coordinates n) (Coordinates n) :=
  (equiv n hn a ha).toHomeomorph.toOpenPartialHomeomorph

private theorem chart_deriv {n : ℕ} (hn : 0 < n) (a : ℝ) (ha : 0 < a) (z v : Coordinates n) :
    mfderiv (𝓡 n) (𝓡 n) (chart n hn a ha) z v = stretch n a v := by
  change mfderiv (𝓡 n) (𝓡 n) (stretch n a) z v = _
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

theorem chart_coefficient {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) (i j : Fin n) :
    coefficient euclideanMetric (chart n hn a ha) i j =
      fun _ => (if i = j then 1 else 0) + (a ^ 2 - 1) / n := by
  funext z
  unfold coefficient
  rw [chart_deriv, chart_deriv]
  exact inner_stretch_single hn a i j

/-- Every linear compression in the all-ones direction has a genuine
admissible harmonic chart in high enough dimension, at every positive radius. -/
theorem isChart_stretch {n : ℕ} (hn : 1000 ≤ n) {a r : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hr : 0 < r) :
    IsChart euclideanMetric (0 : Coordinates n) r (chart n (by omega) a ha) := by
  have hn' : 0 < n := by omega
  have hδ : |(a ^ 2 - 1) / n| ≤ 1 / 1000 := by
    have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hn
    have hsq : a ^ 2 - 1 ≤ 0 := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)]
    rw [abs_div, abs_of_nonpos hsq,
      abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [div_le_div_iff₀ (by positivity : 0 < (n : ℝ)) (by norm_num : (0:ℝ) < 1000)]
    nlinarith [sq_nonneg a]
  refine ⟨hr, fun _ _ => mem_univ _, ?_, ?_, ?_, ?_, ?_⟩
  · exact (stretch n a).map_zero
  · exact (stretch n a).contDiff.contMDiff.contMDiffOn
  · exact (stretch n a⁻¹).contDiff.contMDiff.contMDiffOn
  · intro i y _
    exact euclidean_linear_harmonic
      ((EuclideanSpace.proj i : Coordinates n →L[ℝ] ℝ).comp (stretch n a⁻¹)) y
  · intro i j k
    have : Nonempty (Metric.ball (0 : Coordinates n) r) := ⟨⟨0, Metric.mem_ball_self hr⟩⟩
    rw [chart_coefficient hn' ha i j]
    simpa [uniformNormOn] using ENNReal.ofReal_le_ofReal hδ

/-- There is no universal positive lower length factor for all charts in (2.10)
in any single fixed dimension n ≥ 1000. -/
theorem exists_isChart_with_small_stretch {n : ℕ} (hn : 1000 ≤ n) {m r : ℝ}
    (hm : 0 < m) (hr : 0 < r) :
    ∃ (φ : OpenPartialHomeomorph (Coordinates n) (Coordinates n)) (v : Coordinates n),
      IsChart euclideanMetric 0 r φ ∧ 0 < ‖v‖ ∧
        @norm (Coordinates n) _ (mfderiv (𝓡 n) (𝓡 n) φ (0 : Coordinates n) v) < m * ‖v‖ := by
  let a := min 1 (m / 2)
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  have ham : a < m := (min_le_right _ _).trans_lt (by linarith)
  have hn' : 0 < n := by omega
  refine ⟨chart n hn' a ha, ones n, isChart_stretch hn ha (min_le_left _ _) hr,
    norm_ones_pos hn', ?_⟩
  rw [chart_deriv, stretch_ones hn', norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  exact mul_lt_mul_of_pos_right ham (norm_ones_pos hn')

end LinearModel
end DifferentialGeometry.HarmonicRadius
