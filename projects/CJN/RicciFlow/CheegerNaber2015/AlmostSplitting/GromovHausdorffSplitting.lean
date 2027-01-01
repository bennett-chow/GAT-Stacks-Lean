/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.ProductSplitting
import RicciFlow.CheegerNaber2015.AlmostSplitting.UnbasedBall
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.Geodesic

/-!
# Harmonic splitting from the Gromov–Hausdorff distance of two large balls

This is Cheeger–Naber, Lemma 1.21(2), with the unpointed distance in (1.22).
The compact balls carry their restricted ambient distances.
-/

noncomputable section

open Set Metric GromovHausdorff Manifold WithLp
open scoped Manifold ContDiff NNReal

namespace Metric

/-- The Gromov–Hausdorff distance between closed balls of the same radius
in two proper metric spaces. -/
def ghDistClosedBalls {X Y : Type*} [MetricSpace X] [MetricSpace Y] [ProperSpace X] [ProperSpace Y]
    (x : X) (y : Y) (R : ℝ≥0) : ℝ :=
  letI : Nonempty (closedBall x R) := ⟨⟨x, mem_closedBall_self R.property⟩⟩
  letI : Nonempty (closedBall y R) := ⟨⟨y, mem_closedBall_self R.property⟩⟩
  letI : CompactSpace (closedBall x R) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  letI : CompactSpace (closedBall y R) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  ghDist (closedBall x R) (closedBall y R)

/-- An actual compact-ball GH distance bound supplies an unbased approximation
between the original metric balls. -/
theorem exists_closedBall_approximation_of_ghDistClosedBalls_lt
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [ProperSpace X] [ProperSpace Y]
    {x : X} {y : Y} {R : ℝ≥0} {d : ℝ} (h : ghDistClosedBalls x y R < d) :
    ∃ f : closedBall x R → closedBall y R,
      (∀ a b, |dist (f a) (f b) - dist a b| ≤ 2 * d) ∧
      ∀ z, ∃ a, dist (f a) z ≤ 2 * d := by
  let : Nonempty (closedBall x R) := ⟨⟨x, mem_closedBall_self R.property⟩⟩
  let : Nonempty (closedBall y R) := ⟨⟨y, mem_closedBall_self R.property⟩⟩
  let : CompactSpace (closedBall x R) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace (closedBall y R) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact exists_approximation_of_ghDist_lt h

end Metric

namespace DifferentialGeometry

open Geometry.Riemannian Geometry.Riemannian.BonnetMyers

universe u
local notation "Euc" n => EuclideanSpace ℝ (Fin n)
local notation "Eucl" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

/-- Equation (1.22) of Cheeger–Naber produces centered harmonic splitting
coordinates on the original manifold. The transverse factor may be any proper
metric space. The tolerance depends only on dimension, radius and accuracy. -/
theorem exists_splitting_of_ghDistClosedBalls_product (n : ℕ) (hn : 2 ≤ n) {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (Eucl n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (Eucl n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (Eucl n) M) (hg : RiemannianMetricComplete g) (p : M),
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * δ) →
      ∀ {k : ℕ} {Y : Type*} [MetricSpace Y] [ProperSpace Y] (y₀ : Y),
      letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (Eucl n) M
      letI : PseudoMetricSpace M := g.toPseudoMetricSpace
      letI : MetricSpace M := .ofT0PseudoMetricSpace M
      letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
      letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
      ghDistClosedBalls p (toLp 2 ((0 : Euc k), y₀)) (Real.toNNReal δ⁻¹) < δ →
      ∃ u : Fin k → M → ℝ, (∀ j, u j p = 0) ∧ IsComponentSplittingOnBall g u p r ε := by
  obtain ⟨d, hd, hd1, _, hsplit⟩ := exists_splitting_of_based_product_approximation.{u} n hn hr hε
  let δ := d / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδd : δ ≤ d := by dsimp [δ]; linarith
  have hSd : δ⁻¹ = 8 * d⁻¹ := by dsimp [δ]; rw [inv_div]; ring
  have hTS : d⁻¹ ≤ δ⁻¹ / 2 := by rw [hSd]; linarith [inv_pos.mpr hd]
  have heS : 32 * (2 * δ) ≤ δ⁻¹ := by
    have h1 : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr hd1
    rw [hSd]
    dsimp [δ]
    linarith
  refine ⟨δ, hδ, hδd.trans hd1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic k Y _ _ y₀
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (Eucl n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  intro hgh
  cases k with
  | zero =>
    let : MeasurableSpace M := borel M
    let : BorelSpace M := ⟨rfl⟩
    obtain ⟨h0, hfin⟩ := riemannianBall_volume_ne_zero_ne_top g hg p hr
    exact ⟨Fin.elim0, fun i => i.elim0, hr, hε, h0, hfin, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k =>
    have happ := exists_closedBall_approximation_of_ghDistClosedBalls_lt hgh
    rw [Real.coe_toNNReal _ (inv_pos.mpr hδ).le] at happ
    obtain ⟨F, hdist, hdense⟩ := happ
    obtain ⟨y, f, hp, hf, hz⟩ :=
      exists_based_product_approximation_of_closedBall_approximation p y₀
        (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) (by simp) (inv_pos.mpr hd) hTS
        (by positivity) heS (show 2 * (2 * δ) ≤ d by dsimp [δ]; linarith) F hdist hdense
    have hcurv : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * d) := by
      intro x v
      apply le_trans _ (hRic x v)
      apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg g x v)
      exact mul_le_mul_of_nonpos_left hδd (neg_nonpos.mpr (Nat.cast_nonneg _))
    obtain ⟨u, hu, hs, _⟩ := hsplit M g hg p hcurv y f hp hf hz
    exact ⟨u, hu, hs⟩

end DifferentialGeometry
