/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.ProductSplitting
import RicciFlow.CheegerNaber2015.AlmostSplitting.ScalarProductDistortion
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.Pointed
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.PointwiseChart

/-! # Full-rank harmonic coordinates separating the boundary of the original ball -/

noncomputable section
open Bundle Manifold Set Metric Filter WithLp
open scoped ENNReal NNReal ContDiff Manifold Topology
namespace DifferentialGeometry.HarmonicRadius
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers

variable {n : ℕ}
local notation "E" => Coordinates n

private theorem norm_le_card_mul_of_coordinates (v : E) {b : ℝ}
    (h : ∀ i, |v i| ≤ b) : ‖v‖ ≤ n * b := by
  let B := EuclideanSpace.basisFun (Fin n) ℝ
  have he := B.toBasis.sum_repr v
  calc
    _ = ‖∑ i, v i • B i‖ := (congrArg norm he).symm
    _ ≤ ∑ i, ‖v i • B i‖ := norm_sum_le ..
    _ ≤ ∑ _i : Fin n, b := Finset.sum_le_sum fun i _ => by
      simpa only [norm_smul, B.orthonormal.norm_eq_one, mul_one, Real.norm_eq_abs] using h i
    _ = _ := by simp

universe u
variable {M : ℕ → Type u} [∀ s, TopologicalSpace (M s)] [∀ s, ChartedSpace (Coordinates n) (M s)]
    [∀ s, IsManifold (𝓡 n) ∞ (M s)] [∀ s, T2Space (M s)] [∀ s, SigmaCompactSpace (M s)]
    [∀ s, ConnectedSpace (M s)] [∀ s, T2Space (TangentBundle (𝓡 n) (M s))]
    {g : ∀ s, SmoothRiemannianMetric (𝓡 n) (M s)} {p : ∀ s, M s}

theorem eventually_exists_boundary_separating_splitting (hn : 2 ≤ n)
    (hcomp : ∀ s, RiemannianMetricComplete (g s)) {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ s, RicciBoundedBelow (g s) (-((n - 1 : ℕ) : ℝ) * κ s))
    (hGH : letI : ∀ s, TopologicalSpace.MetrizableSpace (M s) := fun _ =>
             Manifold.metrizableSpace (𝓡 n) _
           letI : ∀ s, PseudoMetricSpace (M s) := fun s => (g s).toPseudoMetricSpace
           TendstoPointedGromovHausdorff M p (0 : E))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in atTop, ∃ u : Fin n → M s → ℝ,
      (∀ a, u a (p s) = 0) ∧ IsComponentSplittingOnBall (g s) u (p s) 8 ε ∧
      ∀ x ∈ riemannianClosedBallOf (g s) (p s) 3, euclideanTuple u x ∈ ball 0 2 →
        x ∈ riemannianBallOf (g s) (p s) 3 := by
  let : ∀ s, TopologicalSpace.MetrizableSpace (M s) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ s, PseudoMetricSpace (M s) := fun s => (g s).toPseudoMetricSpace
  let q := min ε (1 / (4 * (n + 1)))
  have hq : 0 < q := lt_min hε (by positivity)
  have hnq : n * q ≤ (1 / 4 : ℝ) := by
    apply (mul_le_mul_of_nonneg_left (min_le_right ..) (Nat.cast_nonneg n)).trans
    change (n : ℝ) * (1 / (4 * (n + 1))) ≤ _
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨d, hd, hd1, h32, hs⟩ := exists_splitting_of_based_product_approximation.{u} n hn
    (by norm_num : (0 : ℝ) < 8) hq
  let a := min d (1 / 4)
  have ha : 0 < a := lt_min hd (by norm_num)
  have hR : 0 < d⁻¹ := inv_pos.mpr hd
  filter_upwards [hGH d⁻¹ hR a ha, hκ.eventually_lt_const hd] with s hF hk
  obtain ⟨f, hbase, hdist, hdense⟩ := hF
  let T := WithLp 2 (E × PUnit.{1})
  let F (x : ball (p s) d⁻¹) : T := toLp 2 (f x, 0)
  let b : ball (p s) d⁻¹ := ⟨p s, mem_ball_self hR⟩
  have hB : f b = 0 := hbase
  have hfb (x : ball (p s) d⁻¹) (hx : x.val = p s) : F x = toLp 2 (0, 0) := by
    rw [show x = b from Subtype.ext hx]
    exact congrArg (fun v : E => toLp 2 (v, (0 : PUnit.{1}))) hB
  have hfd (x y : ball (p s) d⁻¹) : |dist (F x) (F y) - dist x y| ≤ d := by
    change |dist (toLp 2 (f x, (0 : PUnit.{1}))) (toLp 2 (f y, 0)) - dist x y| ≤ d
    rw [WithLp.dist_toLp_fst]
    exact (hdist x y).trans (min_le_left ..)
  have hden (z : T) (hz : z ∈ ball (toLp 2 (0, 0)) (d⁻¹ - d)) : ∃ x, dist (F x) z ≤ d := by
    have he : toLp 2 (z.fst, (0 : PUnit.{1})) = z := by
      apply WithLp.ofLp_injective
      exact Prod.ext rfl (Subsingleton.elim ..)
    have hz' : z.fst ∈ ball 0 (d⁻¹ - a) := by
      change dist _ _ < _ at hz ⊢
      rw [← he, WithLp.dist_toLp_fst] at hz
      exact hz.trans_le (sub_le_sub_left (min_le_left ..) _)
    obtain ⟨x, hnear⟩ := hdense _ hz'
    refine ⟨x, ?_⟩
    rw [← he]
    change dist (toLp 2 (f x, (0 : PUnit.{1}))) (toLp 2 (z.fst, 0)) ≤ d
    rw [WithLp.dist_toLp_fst]
    exact hnear.trans (min_le_left ..)
  obtain ⟨u, hu, hsplit, happrox⟩ := hs (M s) (g s) (hcomp s) (p s)
    (RicciBoundedBelow.mono_deficit hk.le (hRic s)) (0 : PUnit.{1}) F hfb hfd hden
  refine ⟨u, hu, hsplit.mono (min_le_left ..), fun x hx hux => ?_⟩
  have hx3 : dist x (p s) ≤ 3 := by
    change edist (p s) x ≤ ENNReal.ofReal 3 at hx
    rwa [edist_comm, edist_dist, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hx
  have hx8 : x ∈ riemannianBallOf (g s) (p s) 8 := by
    change edist (p s) x < ENNReal.ofReal 8
    rw [edist_comm, edist_lt_ofReal]
    linarith
  let y : ball (p s) d⁻¹ := ⟨x, by change dist x (p s) < _; linarith⟩
  have huf : ‖euclideanTuple u x - f y‖ ≤ 1 / 4 :=
    (norm_le_card_mul_of_coordinates _ (happrox y hx8)).trans hnq
  have hfx : ‖f y‖ < 2 + 1 / 4 := by
    have hnorm := norm_add_le (f y - euclideanTuple u x) (euclideanTuple u x)
    rw [sub_add_cancel, norm_sub_rev] at hnorm
    linarith [mem_ball_zero_iff.mp hux]
  have hd0 := abs_le.mp (hdist y b)
  rw [hB, dist_zero_right] at hd0
  change edist (p s) x < ENNReal.ofReal 3
  rw [edist_comm, edist_lt_ofReal]
  change -a ≤ ‖f y‖ - dist x (p s) ∧ _ at hd0
  linarith [min_le_right d (1 / 4 : ℝ)]

end DifferentialGeometry.HarmonicRadius
