/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Flow.CoordinateFiber
import Mathlib.Tactic.Linarith
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.L2Product

/-! Actual flow hitting times construct a coordinate-fiber product comparison. -/

noncomputable section
namespace RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set WithLp
open scoped Manifold ContDiff ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Actual coordinate-flow hitting points construct a map into the exact
coordinate fiber. Uniform two-time Pythagorean control yields the squared
product-distance comparison for this constructed map. -/
theorem exists_fiber_projection_of_cross_time_control
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ (fun y => X y))
    {L T ε κ c : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hbound : ∀ z, Real.sqrt (g.inner z (X z) (X z)) ≤ L)
    {k : ℕ} (u : M → EuclideanSpace ℝ (Fin k)) (j : Fin k) {U K : Set M}
    (hu : ContinuousOn (fun z => u z j) U)
    (hpath : ∀ x ∈ K, MapsTo (fun t => curveAt (fun y => X y) hc x t) (Icc (-T) T) U)
    (hlevel : ∀ x ∈ K, |c - u x j| ≤ T - ε)
    (herror : ∀ x ∈ K, ∀ t ∈ Icc (-T) T,
      ‖u (curveAt (fun y => X y) hc x t) - u x - t • PiLp.single 2 j 1‖ ≤ ε)
    (hcross : ∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T,
      |dist (curveAt (fun z => X z) hc x t) (curveAt (fun z => X z) hc y s) ^ 2 / 2 -
        dist x y ^ 2 / 2 - (t - s) * (u x j - u y j) - (t - s) ^ 2 / 2| ≤ κ) :
    ∃ proj : K → {z : M // u z j = c}, ∃ τ : K → ℝ,
      (∀ x, τ x ∈ Icc (-T) T ∧ (proj x).val = curveAt (fun y => X y) hc x.val (τ x) ∧
        |τ x - (c - u x.val j)| ≤ ε ∧
        ‖u (proj x).val - u x.val - (c - u x.val j) • PiLp.single 2 j 1‖ ≤ 2 * ε ∧
        dist (proj x).val x.val ≤ L * (|c - u x.val j| + ε)) ∧
      ∀ x y : K,
        |dist (proj x) (proj y) ^ 2 + (u x.val j - u y.val j) ^ 2 - dist x.val y.val ^ 2| ≤
          2 * κ + 4 * ε ^ 2 ∧
        |dist (toLp 2 (u x.val j, proj x)) (toLp 2 (u y.val j, proj y)) -
          dist x.val y.val| ≤ Real.sqrt (2 * κ + 4 * ε ^ 2) := by
  classical
  have hhit : ∀ x : K, ∃ t ∈ Icc (-T) T,
      u (curveAt (fun y => X y) hc x.val t) j = c ∧
      |t - (c - u x.val j)| ≤ ε ∧
      ‖u (curveAt (fun y => X y) hc x.val t) - u x.val -
        (c - u x.val j) • PiLp.single 2 j 1‖ ≤ 2 * ε ∧
      dist (curveAt (fun y => X y) hc x.val t) x.val ≤ L * (|c - u x.val j| + ε) := by
    intro x
    exact exists_coordinate_fiber_point_along_flow g hEnorm X hc hL hT hbound u j hu x.val
      (hpath x.val x.property) (hlevel x.val x.property) (herror x.val x.property)
  choose τ hτ hτlevel hτtime hτcoord hτdist using hhit
  let proj : K → {z : M // u z j = c} := fun x =>
    ⟨curveAt (fun y => X y) hc x.val (τ x), hτlevel x⟩
  refine ⟨proj, τ, fun x => ⟨hτ x, rfl, hτtime x, hτcoord x, hτdist x⟩, ?_⟩
  intro x y
  let d := u x.val j - u y.val j
  let w := τ x - τ y + d
  let Q := dist (proj x) (proj y) ^ 2 / 2 - dist x.val y.val ^ 2 / 2 -
    (τ x - τ y) * d - (τ x - τ y) ^ 2 / 2
  have hQ : |Q| ≤ κ := hcross x.val x.property y.val y.property (τ x) (hτ x) (τ y) (hτ y)
  have hw : |w| ≤ 2 * ε := by
    have he : w = (τ x - (c - u x.val j)) - (τ y - (c - u y.val j)) := by dsimp [w, d]; ring
    rw [he]
    exact (abs_sub _ _).trans (by linarith [hτtime x, hτtime y])
  have hw2 : w ^ 2 ≤ 4 * ε ^ 2 := by
    have hbounds := abs_le.mp hw
    nlinarith [mul_nonneg (show 0 ≤ 2 * ε - w by linarith)
      (show 0 ≤ 2 * ε + w by linarith)]
  have he : dist (proj x) (proj y) ^ 2 + d ^ 2 - dist x.val y.val ^ 2 = 2 * Q + w ^ 2 := by
    dsimp only [Q, w]
    ring
  have hsq : |dist (proj x) (proj y) ^ 2 + d ^ 2 - dist x.val y.val ^ 2| ≤
      2 * κ + 4 * ε ^ 2 := by
    rw [he]
    have hQb := abs_le.mp hQ
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg w, sq_nonneg ε], by nlinarith⟩
  refine ⟨hsq, ?_⟩
  let a := dist (toLp 2 (u x.val j, proj x)) (toLp 2 (u y.val j, proj y))
  let b := dist x.val y.val
  have ha : 0 ≤ a := dist_nonneg
  have hb : 0 ≤ b := dist_nonneg
  have hab : |a ^ 2 - b ^ 2| ≤ 2 * κ + 4 * ε ^ 2 := by
    simpa only [a, b, prod_dist_sq_eq_of_L2, toLp_fst, toLp_snd, Real.dist_eq,
      sq_abs, d, add_comm] using hsq
  have herr : 0 ≤ 2 * κ + 4 * ε ^ 2 := (abs_nonneg _).trans hab
  have hdiff : (a - b) ^ 2 ≤ |a ^ 2 - b ^ 2| := by
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (by nlinarith : a ^ 2 - b ^ 2 ≤ 0)]
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hab)]
    · rw [abs_of_nonneg (by nlinarith : 0 ≤ a ^ 2 - b ^ 2)]
      nlinarith [mul_nonneg hb (sub_nonneg.mpr hba)]
  have hh := hdiff.trans hab
  change |a - b| ≤ Real.sqrt (2 * κ + 4 * ε ^ 2)
  have hs := Real.sq_sqrt herr
  have hn := Real.sqrt_nonneg (2 * κ + 4 * ε ^ 2)
  have heabs := sq_abs (a - b)
  nlinarith [abs_nonneg (a - b)]
end RicciFlow.Geometry
