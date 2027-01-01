/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.CodimensionTwo.LocalRegularity.InteriorCharts
import RicciFlow.CheegerNaber2015.RegularConvergence.FiniteCover.Alignment

/-! Prescribed maps on the original closed two-balls and simultaneous interior chart centers. -/
noncomputable section
open Manifold Metric Filter Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Curvature Tensor0SBundle
universe u
variable {n : ℕ} {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
local notation "E" => Coordinates n

/-- Comparisons with the original Euclidean two-ball. Distances use the source metric. -/
structure TwoBallComparisons (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (p : ∀ i, M i) where
  map : ∀ i, M i → E
  error : ℕ → ℝ
  error_pos : ∀ i, 0 < error i
  error_zero : Tendsto error atTop (𝓝 0)
  bounded : ∀ i x, ‖map i x‖ ≤ 2
  center : ∀ i, ‖map i (p i)‖ ≤ 2 * error i
  distortion : ∀ i x, (riemannianEDistOf (g i) x (p i)).toReal ≤ 2 →
    ∀ y, (riemannianEDistOf (g i) y (p i)).toReal ≤ 2 →
    |dist (map i x) (map i y) - (riemannianEDistOf (g i) x y).toReal| ≤ error i
  dense : ∀ i, ∀ y ∈ closedBall (0 : E) 2, ∃ x, (riemannianEDistOf (g i) x (p i)).toReal ≤ 2 ∧
    dist (map i x) y ≤ error i

def TwoBallComparisons.reindex {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {p : ∀ i, M i}
    (W : TwoBallComparisons g p) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    TwoBallComparisons (fun i => g (σ i)) (fun i => p (σ i)) where
  map i := W.map (σ i)
  error i := W.error (σ i)
  error_pos i := W.error_pos (σ i)
  error_zero := W.error_zero.comp hσ.tendsto_atTop
  bounded i := W.bounded (σ i)
  center i := W.center (σ i)
  distortion i := W.distortion (σ i)
  dense i := W.dense (σ i)

variable [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]

theorem nonempty_twoBallComparisons [NeZero (Module.finrank ℝ E)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MetricSpace (M i) := fun i => .ofT0PseudoMetricSpace (M i)
    letI : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
    Tendsto (fun i => ghDistClosedBalls (p i) (0 : E) 2) atTop (𝓝 0) →
      Nonempty (TwoBallComparisons g p) := by
  classical
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MetricSpace (M i) := fun i => .ofT0PseudoMetricSpace (M i)
  let : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
  intro H
  let d (i : ℕ) := ghDistClosedBalls (p i) (0 : E) 2 + 1 / ((i : ℝ) + 1)
  have hgt (i : ℕ) : ghDistClosedBalls (p i) (0 : E) 2 < d i := by
    dsimp [d]; linarith [show 0 < 1 / ((i : ℝ) + 1) by positivity]
  have hd (i : ℕ) : 0 < d i :=
    lt_of_le_of_lt (show 0 ≤ ghDistClosedBalls _ _ _ from dist_nonneg) (hgt i)
  have h0 : Tendsto d atTop (𝓝 0) := by
    simpa [d] using H.add tendsto_one_div_add_atTop_nhds_zero_nat
  choose F hFd hFn using fun i => exists_closedBall_approximation_of_ghDistClosedBalls_lt (hgt i)
  let f (i : ℕ) (x : M i) : E := if h : x ∈ closedBall (p i) (2 : ℝ) then (F i ⟨x, h⟩).val else 0
  have hf (i : ℕ) (x : M i) (hx : x ∈ closedBall (p i) (2 : ℝ)) : f i x = (F i ⟨x, hx⟩).val :=
    by simp only [f, dite_eq_left hx]
  refine ⟨⟨f, fun i => 2 * d i, fun i => mul_pos (by norm_num) (hd i),
    by simpa using h0.const_mul 2,
    fun i x => ?_, fun i => ?_, fun i x hx y hy => ?_, fun i y hy => ?_⟩⟩
  · by_cases hx : x ∈ closedBall (p i) (2 : ℝ)
    · rw [hf i x hx]; exact mem_closedBall_zero_iff.mp (F i ⟨x, hx⟩).property
    · simp only [f, dite_eq_right hx, norm_zero]; norm_num
  · rw [hf i _ (mem_closedBall_self (by norm_num))]
    exact norm_center_le_of_closedBall_approximation (p i) (by norm_num)
      (mul_nonneg (by norm_num) (hd i).le) (F i) (hFd i) (hFn i)
  · rw [hf i x hx, hf i y hy]
    exact hFd i ⟨x, hx⟩ ⟨y, hy⟩
  · obtain ⟨x, hx⟩ := hFn i ⟨y, hy⟩
    exact ⟨x.val, x.property, by rw [hf i x.val x.property]; exact hx⟩

end DifferentialGeometry.HarmonicRadius
