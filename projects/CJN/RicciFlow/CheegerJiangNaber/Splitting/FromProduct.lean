/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.Basic
import RicciFlow.CheegerNaber2015.AlmostSplitting.OperatorProduct

/-!
# CJN splitting functions from large-ball product approximations

This is the large-ball form explicitly allowed in Remark 4.12. It does not
assert the stronger radius-two hypothesis of Theorem 4.11(2). The tolerance
depends only on dimension, observation radius and requested accuracy, and is
chosen before the manifold, product factor and splitting rank.
-/

noncomputable section
open Manifold Metric Set WithLp
open scoped Manifold ContDiff NNReal

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison

universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Large-ball product closeness and a one-sided Ricci lower bound produce a
centered harmonic splitting map with CJN's absolute Gram and total Hessian
conditions. The target rank is proved to be at most the ambient dimension. -/
theorem exists_harmonicSplitting_of_ghDistClosedBalls_product
    (n : ℕ) (hn : 2 ≤ n) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M),
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * δ) →
      ∀ {k : ℕ} {Y : Type*} [MetricSpace Y] [ProperSpace Y] (y₀ : Y),
      letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
      letI : PseudoMetricSpace M := g.toPseudoMetricSpace
      letI : MetricSpace M := .ofT0PseudoMetricSpace M
      letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
      letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
      ghDistClosedBalls p (toLp 2 ((0 : Euc k), y₀)) (Real.toNNReal δ⁻¹) < δ →
      k ≤ n ∧ ∃ u : Fin k → M → ℝ, (∀ a, u a p = 0) ∧
        IsHarmonicSplittingOnBall g u p r ε := by
  let b : ℝ := (n : ℝ) + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hb1 : 1 ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let η := min (ε / b) (1 / (2 * b ^ 2))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηb : η * b ≤ ε := (le_div_iff₀ hb).mp (min_le_left ..)
  have hηε : η ≤ ε := (le_mul_of_one_le_right hη.le hb1).trans hηb
  have hsmall : b ^ 2 * η < 1 := by
    have ht := (le_div_iff₀ (by positivity : 0 < 2 * b ^ 2)).mp (min_le_right .. : η ≤ _)
    nlinarith only [ht]
  obtain ⟨δ, hδ, hδ1, H⟩ :=
    exists_splitting_with_operator_bound_of_ghDistClosedBalls_product.{u} n hn hr hη
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic k Y _ _ y₀
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  intro hgh
  obtain ⟨u, hu, hs, hop⟩ := H M g hg p hRic y₀ hgh
  have hk : k ≤ n := by
    simpa only [finrank_euclideanSpace_fin] using hs.rank_le_finrank
      (by simpa only [finrank_euclideanSpace_fin] using hsmall)
  refine ⟨hk, u, hu, harmonicSplitting_of_component hs hηε ?_ ?_⟩
  · have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
    have hgap : (k : ℝ) < b ^ 2 := by dsimp [b]; nlinarith [sq_nonneg (n : ℝ)]
    have hmul := mul_lt_mul_of_pos_right hgap (sq_pos_of_pos hη)
    have hsq := (sq_le_sq₀ (mul_nonneg hη.le hb.le) hε.le).2 hηb
    nlinarith only [hmul, hsq]
  · intro x hx w
    exact (hop x hx w).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end CheegerJiangNaber
