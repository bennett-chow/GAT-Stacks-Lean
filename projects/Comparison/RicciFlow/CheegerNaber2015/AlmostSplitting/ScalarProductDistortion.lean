/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.CalibratedTriangle
import RicciFlow.CheegerNaber2015.AlmostSplitting.ScalarProjection
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PythagoreanProductDistance

/-!
# Pairwise control for original calibrated scalar projections on a fixed interior ball

The Pythagorean comparison may be applied twice, once for each projected
endpoint. This controls the metric of the actual original level as the
transverse factor. The fixed interior ratio does not depend on the tolerance.
-/

noncomputable section

open Set Metric Manifold WithLp
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- Decreasing a nonnegative curvature deficit gives the fixed weaker lower bound. -/
theorem Geometry.Riemannian.BonnetMyers.RicciBoundedBelow.mono_deficit
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric (𝓡 n) M} {a b : ℝ} (hab : a ≤ b)
    (h : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * a)) :
    RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * b) := by
  intro z v
  have hv : 0 ≤ g.inner z v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (g.pos z v hv).le
  have hn : -((n - 1 : ℕ) : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hab hn) hv).trans (h z v)

/-- On B_R, a δ-splitting on the fixed B_{40R} produces a centered scalar
coordinate and an actual base-level projection with pairwise ε-product-distance
error. The same projection fixes the level and realizes its coordinate displacement. -/
theorem exists_pos_scalar_product_distortion_tolerance
    (n : ℕ) (hn : 2 ≤ n) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_hg : RiemannianMetricComplete g) (p : M),
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * δ) →
      ∀ {k : ℕ} {u : Fin k → M → ℝ}, IsComponentSplittingOnBall g u p (40 * R) δ →
      ∀ j : Fin k, ∃ π : riemannianClosedBallOf g p R →
          {z : M // z ∈ riemannianBallOf g p (2 * R) ∧ u j z = u j p},
        (∀ x, u j x.val = u j p → (π x).val = x.val) ∧
        (∀ x, (riemannianEDistOf g x.val (π x).val).toReal ≤ |u j x.val - u j p| + ε) ∧
        ∀ x y, let d := fun a b : M => (riemannianEDistOf g a b).toReal
          |d x.val y.val - Real.sqrt ((u j x.val - u j y.val) ^ 2 +
            d (π x).val (π y).val ^ 2)| ≤ ε := by
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let E := ε ^ 2 / 2
  have hE : 0 < E := by dsimp [E]; positivity
  obtain ⟨θ, hθ, _, htri⟩ := exists_pos_calibrated_triangle_tolerance.{u}
    n hn (r := 4 * R) (by positivity) hE
  let s := min θ ε
  have hs : 0 < s := lt_min hθ hε
  obtain ⟨τ, hτ, _, hproj⟩ := exists_pos_scalar_fiber_projection_tolerance.{u} n (by omega) hR hs
  obtain ⟨b, hb, hrestrict⟩ := exists_pos_fixed_ball_splitting_restriction.{u} (I := 𝓡 n)
    (show 0 < 2 * R by positivity) (show 2 * R ≤ 40 * R by linarith) hτ
  let δ := min 1 (min θ (min τ b))
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hd1 : δ ≤ 1 := min_le_left ..
  have hdθ : δ ≤ θ := (min_le_right ..).trans (min_le_left ..)
  have hdτ : δ ≤ τ := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hdb : δ ≤ b := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  refine ⟨δ, hd, hd1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic k u hu j
  have hweak : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ)) := by
    simpa using RicciBoundedBelow.mono_deficit hd1 hRic
  have hloc : ricciBoundedBelowOn g (riemannianBallOf g p (40 * R))
      (((Module.finrank ℝ (Euc n) - 1 : ℕ) : ℝ) * (-1)) := by
    apply ricciBoundedBelowOn_of_global
    simpa using hweak
  obtain ⟨π, hfix, hcal⟩ := hproj M g hg p (RicciBoundedBelow.mono_deficit hdτ hRic)
    (hrestrict hg hloc (hu.mono hdb)) j
  have ht := htri M g hg p hweak (by
    convert hu.mono hdθ using 1; ring : IsComponentSplittingOnBall g u p (10 * (4 * R)) θ) j
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hdxy (a b : M) : (riemannianEDistOf g a b).toReal = dist a b := rfl
  let f (z : M) := u j z - u j p
  have hc (x : riemannianClosedBallOf g p R) : dist x.val (π x).val ≤ |f x.val| + s := by
    have hh := (abs_le.mp (hcal x).2).2
    change (riemannianEDistOf g x.val (π x).val).toReal ≤ |u j x.val - u j p| + s
    linarith
  have hxin (x : riemannianClosedBallOf g p R) : x.val ∈ riemannianClosedBallOf g p (4 * R / 2) :=
    riemannianClosedBallOf_mono _ _ (by linarith) x.property
  have hpin (x : riemannianClosedBallOf g p R) :
      (π x).val ∈ riemannianClosedBallOf g p (4 * R / 2) := by
    rw [show 4 * R / 2 = 2 * R by ring]
    exact (show riemannianEDistOf g p (π x).val < ENNReal.ofReal (2 * R) from (π x).property.1).le
  have hz (x : riemannianClosedBallOf g p R) : f (π x).val = 0 := sub_eq_zero.mpr (π x).property.2
  let D (a b : M) := dist a b ^ 2 - (f b - f a) ^ 2
  have hvert (a : M) (ha : a ∈ riemannianClosedBallOf g p (4 * R / 2))
      (x : riemannianClosedBallOf g p R) : |D a x.val - D a (π x).val| ≤ E := by
    have hh := ht a (π x).val x.val ha (hpin x) (hxin x)
    have hh' := hh (by
      change dist (π x).val x.val ≤ |u j x.val - u j (π x).val| + θ
      rw [dist_comm, (π x).property.2]
      exact (hc x).trans (add_le_add le_rfl (min_le_left ..)))
    simpa only [D, f, sub_sub_sub_cancel_right, hdxy] using hh'
  refine ⟨π, hfix, fun x => (hc x).trans (add_le_add le_rfl (min_le_right ..)), ?_⟩
  intro x y
  have hh := abs_dist_sub_prod_dist_le_of_pythagorean_errors f x.val y.val (π x).val (π y).val
    (hz x) (hz y) (hvert x.val (hxin x) y) (hvert (π y).val (hpin y) x)
  let px := toLp 2 (f x.val, (⟨(π x).val, hz x⟩ : {z : M // f z = 0}))
  let py := toLp 2 (f y.val, (⟨(π y).val, hz y⟩ : {z : M // f z = 0}))
  have hdst := prod_dist_sq_eq_of_L2 px py
  change dist px py ^ 2 = dist (f x.val) (f y.val) ^ 2 + dist (π x).val (π y).val ^ 2 at hdst
  rw [Real.dist_eq, sq_abs] at hdst
  change |dist x.val y.val - dist px py| ≤ Real.sqrt (E + E) at hh
  rw [show E + E = ε ^ 2 by dsimp [E]; ring, Real.sqrt_sq hε.le] at hh
  have hfd : f x.val - f y.val = u j x.val - u j y.val := sub_sub_sub_cancel_right ..
  rw [hfd] at hdst
  change |dist x.val y.val - Real.sqrt ((u j x.val - u j y.val) ^ 2 +
    dist (π x).val (π y).val ^ 2)| ≤ ε
  rwa [← hdst, Real.sqrt_sq dist_nonneg]


end DifferentialGeometry
