/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Equal masses at unit distance: variance, small balls, and the cost of doubling

Source: DG Stacks, *Metric Geometry · Compactness when the mass chooses the scale*
(`metric-geometry/metric-measure-spaces/compactness.html`, opening example and `#class`).

Give each of `N` points mass `1/N` and put all distinct points at distance `1`.

* `pair_variance`: the pair variance `V = ∑_{i,j} (1/N)(1/N) d(i,j)²` equals `1 - 1/N`, so it
  never exceeds one (`pair_variance_le_one`).
* `ball_mass`: every closed ball of radius `0 ≤ ρ < 1` has mass `1/N`.
* `near_pairs_matching`: place the `N`-point space and a `2N`-point space of the same kind
  isometrically in one pseudometric space `Z`. If `d(x_i, y_j) < 1/2` and `d(x_i, y_k) < 1/2`
  then `j = k`, and if `d(x_i, y_j) < 1/2` and `d(x_k, y_j) < 1/2` then `i = k`: by the triangle
  inequality the near pairs form a partial matching.
* `doubling_cost`: every coupling `π` of the two uniform laws (row sums `1/N`, column sums
  `1/(2N)`) has mean crossing distance `∑ π_{ij} d(x_i, y_j) ≥ 1/4`. The near pairs carry mass at
  most `N · 1/(2N) = 1/2`; the rest has mass at least `1/2` and sits at distance at least `1/2`,
  so it pays at least `1/4`. Since this holds for every common space and every coupling, the
  infimum `d_GW1` between the two spaces is at least `1/4` (that last step is not formalized).
  The hypothesis that the `x_i` are unit-separated is the page's model; the proof uses only the
  separation of the `y_j`.

Not formalized: the definition of `d_GW1` itself and the compactness theorem.
-/

namespace RicciFlow.MetricGeometry.UniformPointsCost

/-- The unit distance on `Fin N`: `0` on the diagonal and `1` off it. -/
def unitDist {N : ℕ} (i j : Fin N) : ℝ := if i = j then 0 else 1

theorem pair_variance :
    ∀ (N : ℕ), 0 < N →
      (∑ i : Fin N, ∑ j : Fin N,
          (1 / (N : ℝ)) * (1 / (N : ℝ)) *
            RicciFlow.MetricGeometry.UniformPointsCost.unitDist i j ^ 2) = 1 - 1 / (N : ℝ) := by
  intro N hN
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have h : ∀ i j : Fin N, unitDist i j ^ 2 = 1 - if i = j then 1 else 0 := by
    intro i j
    unfold unitDist
    split_ifs
    · norm_num
    · norm_num
  simp only [h, mul_sub, mul_one, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem pair_variance_le_one :
    ∀ (N : ℕ), 0 < N →
      (∑ i : Fin N, ∑ j : Fin N,
          (1 / (N : ℝ)) * (1 / (N : ℝ)) *
            RicciFlow.MetricGeometry.UniformPointsCost.unitDist i j ^ 2) ≤ 1 := by
  intro N hN
  rw [pair_variance N hN]
  have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  linarith

theorem ball_mass :
    ∀ (N : ℕ) (i : Fin N) (ρ : ℝ), 0 ≤ ρ → ρ < 1 →
      (∑ _j ∈ Finset.univ.filter
          (fun j : Fin N => RicciFlow.MetricGeometry.UniformPointsCost.unitDist i j ≤ ρ),
        1 / (N : ℝ)) = 1 / (N : ℝ) := by
  intro N i ρ h0 h1
  have hf : Finset.univ.filter (fun j : Fin N => unitDist i j ≤ ρ) = {i} := by
    rw [Finset.filter_congr (q := fun j => j = i), Finset.filter_eq',
      ite_eq_left (Finset.mem_univ i)]
    intro j _
    by_cases hij : i = j
    · subst hij
      simpa [unitDist] using h0
    · rw [unitDist, ite_eq_right hij]
      exact ⟨fun h => absurd h (not_le.mpr h1), fun h => absurd h.symm hij⟩
  rw [hf, Finset.sum_singleton]

theorem near_pairs_matching :
    ∀ {Z : Type*} [PseudoMetricSpace Z] {N M : ℕ} (x : Fin N → Z) (y : Fin M → Z),
      (∀ i k, i ≠ k → dist (x i) (x k) = 1) → (∀ j k, j ≠ k → dist (y j) (y k) = 1) →
      (∀ i j k, dist (x i) (y j) < 1 / 2 → dist (x i) (y k) < 1 / 2 → j = k) ∧
      (∀ i k j, dist (x i) (y j) < 1 / 2 → dist (x k) (y j) < 1 / 2 → i = k) := by
  intro Z _ N M x y hx hy
  refine ⟨fun i j k hj hk => ?_, fun i k j hi hk => ?_⟩
  · by_contra hne
    have h1 := dist_triangle (y j) (x i) (y k)
    rw [dist_comm (y j) (x i), hy j k hne] at h1
    linarith
  · by_contra hne
    have h1 := dist_triangle (x i) (y j) (x k)
    rw [dist_comm (y j) (x k), hx i k hne] at h1
    linarith

theorem doubling_cost :
    ∀ {Z : Type*} [PseudoMetricSpace Z] (N : ℕ), 0 < N →
      ∀ (x : Fin N → Z) (y : Fin (2 * N) → Z),
        (∀ i k, i ≠ k → dist (x i) (x k) = 1) → (∀ j k, j ≠ k → dist (y j) (y k) = 1) →
        ∀ π : Fin N → Fin (2 * N) → ℝ, (∀ i j, 0 ≤ π i j) →
          (∀ i, ∑ j, π i j = 1 / (N : ℝ)) → (∀ j, ∑ i, π i j = 1 / (2 * N : ℝ)) →
          1 / 4 ≤ ∑ i, ∑ j, π i j * dist (x i) (y j) := by
  intro Z _ N hN x y hx hy π hπ hrow hcol
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hmatch := (near_pairs_matching x y hx hy).1
  have key : ∀ i j, 1 / 2 * π i j - 1 / 2 * (if dist (x i) (y j) < 1 / 2 then π i j else 0) ≤
      π i j * dist (x i) (y j) := by
    intro i j
    split_ifs with h
    · have := mul_nonneg (hπ i j) (dist_nonneg (x := x i) (y := y j))
      linarith
    · have := mul_le_mul_of_nonneg_left (not_lt.mp h) (hπ i j)
      linarith
  have hnear : ∀ i, ∑ j, (if dist (x i) (y j) < 1 / 2 then π i j else 0) ≤
      1 / (2 * N : ℝ) := by
    intro i
    by_cases hex : ∃ j0, dist (x i) (y j0) < 1 / 2
    · obtain ⟨j0, hj0⟩ := hex
      rw [Finset.sum_eq_single j0 (fun j _ hj => ite_eq_right fun h => hj (hmatch i j j0 h hj0))
        (fun h => absurd (Finset.mem_univ j0) h), ite_eq_left hj0, ← hcol j0]
      exact Finset.single_le_sum (fun i' _ => hπ i' j0) (Finset.mem_univ i)
    · push Not at hex
      rw [Finset.sum_eq_zero fun j _ => ite_eq_right (not_lt.mpr (hex j))]
      positivity
  calc (1 / 4 : ℝ) = ∑ _i : Fin N, (1 / 2 * (1 / (N : ℝ)) - 1 / 2 * (1 / (2 * N))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
    _ ≤ ∑ i, (1 / 2 * ∑ j, π i j -
          1 / 2 * ∑ j, (if dist (x i) (y j) < 1 / 2 then π i j else 0)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hrow i]
        linarith [hnear i]
    _ = ∑ i, ∑ j, (1 / 2 * π i j -
          1 / 2 * (if dist (x i) (y j) < 1 / 2 then π i j else 0)) := by
        simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, π i j * dist (x i) (y j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j

end RicciFlow.MetricGeometry.UniformPointsCost
