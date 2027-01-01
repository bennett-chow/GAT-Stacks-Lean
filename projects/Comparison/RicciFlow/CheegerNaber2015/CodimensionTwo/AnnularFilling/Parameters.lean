import RicciFlow.CheegerNaber2015.ConeExclusion.ModelAnnulus
import RicciFlow.CheegerNaber2015.CodimensionTwo.AnnularFilling.CoarseProjection

/-! Coarse joint coordinates for a smooth manifold compared to a split cone. -/
noncomputable section
open Set Metric WithLp
open scoped Manifold ContDiff
namespace Metric.SplitCone
variable {k : ℕ} {Z : Type*} [MetricSpace Z]
local notation "Axes" => EuclideanSpace ℝ (Fin k)

theorem abs_sub_sq_le_of_distances {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : |a - b| ≤ d)
    (ha₃ : a ≤ 3) (hb₃ : b ≤ 3) : |a ^ 2 - b ^ 2| ≤ 6 * d := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  exact mul_le_mul (by linarith) hd (abs_nonneg _) (by norm_num)

theorem dist_levelParameters_le_of_bounded (y z : SplitCone k Z)
    (hy : dist y vertex ≤ 3) (hz : dist z vertex ≤ 3) :
    dist (levelParameters y) (levelParameters z) ≤ 6 * dist y z := by
  apply max_le
  · exact (WithLp.dist_fst_le y z).trans (by linarith [(dist_nonneg (x := y) (y := z))])
  · exact abs_sub_sq_le_of_distances dist_nonneg dist_nonneg
      (abs_dist_sub_le y z vertex) hy hz

theorem parameter_norm_sq_lt_height {s : Axes × ℝ}
    (hs : s ∈ closedBall ((0, 1) : Axes × ℝ) (1 / 4 : ℝ)) : ‖s.1‖ ^ 2 < s.2 := by
  change max (dist s.1 0) (dist s.2 1) ≤ 1 / 4 at hs
  rw [dist_zero_right, Real.dist_eq] at hs
  have h := (abs_le.mp (max_le_iff.mp hs).2).1
  nlinarith [(max_le_iff.mp hs).1, mul_nonneg (norm_nonneg s.1)
    (sub_nonneg.mpr (max_le_iff.mp hs).1)]

end Metric.SplitCone

namespace DifferentialGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] {k : ℕ} {Z : Type*} [MetricSpace Z]
local notation "Axes" => EuclideanSpace ℝ (Fin k)

/-- Extend the axis comparison smoothly over the original manifold. Squared intrinsic distance
supplies a global proper height on a proper manifold. Both agree uniformly with the cone
parameters on the original two-ball. -/
theorem exists_smooth_axis_with_coarse_squaredDistance {p : M} (A : M → SplitCone k Z)
    (h₀ : A p = SplitCone.vertex)
    (hd : ∀ x ∈ closedBall p 2, ∀ y ∈ closedBall p 2,
      |dist (A x) (A y) - dist x y| ≤ 1 / 10000) :
    ∃ u : M → Axes, ContMDiff I 𝓘(ℝ, Axes) ∞ u ∧ ∀ x ∈ closedBall p 2,
      dist (u x, dist x p ^ 2) (SplitCone.levelParameters (A x)) ≤ 1 / 1000 := by
  let S := closedBall p 2
  let f (x : S) := (A x.val).fst
  obtain ⟨u, hu, huf⟩ := exists_smooth_extension_of_additive_lipschitzOn
    (I := I) (f := f) (C := 1) (δ := 1 / 10000) (ε := 1 / 1000) isClosed_closedBall
    (by norm_num) (fun x y => by
      have h := (abs_le.mp (hd x x.property y y.property)).2
      change dist (A x.val).fst (A y.val).fst ≤ 1 * dist x.val y.val + _
      linarith [WithLp.dist_fst_le (A x.val) (A y.val)])
  refine ⟨u,hu,fun x hx => max_le (huf ⟨x,hx⟩).le ?_⟩
  have H := hd x hx p (mem_closedBall_self (by norm_num))
  rw [h₀] at H
  have hx' := mem_closedBall.mp hx
  have h₁ := (abs_le.mp H).2
  have h₂ := SplitCone.abs_sub_sq_le_of_distances dist_nonneg dist_nonneg H
    (show dist (A x) SplitCone.vertex ≤ 3 by linarith) (show dist x p ≤ 3 by linarith)
  change |dist x p ^ 2 - dist (A x) SplitCone.vertex ^ 2| ≤ _
  rw [abs_sub_comm]
  linarith

end DifferentialGeometry
