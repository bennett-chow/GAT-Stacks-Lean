/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.ConeSplitting
import DifferentialGeometry.Geometry.Metric.ChartLipschitz.DistanceComparison
import RicciFlow.Geometry.Metric.EuclideanCone.RoundProduct
import Mathlib.Topology.MetricSpace.GromovHausdorff

/-! Actual Euclidean closed-ball GH approximations at every sufficiently
small scale of a complete smooth manifold. The chart comparison uses the
canonical Riemannian distance and keeps the same radius on both balls. -/

noncomputable section
open Set Metric GromovHausdorff
open scoped NNReal
namespace Metric

variable {X E : Type*} [MetricSpace X] [ProperSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- A local chart with multiplicative distance loss `K` controls the actual
closed-ball GH distance. The inverse chart is required on the smaller
Euclidean ball, so both metric balls use their original common radius. -/
theorem ghDistClosedBalls_le_of_local_comparison
    (p : X) (f : X → E) (j : E → X) (U : Set X) (hfp : f p = 0)
    {K : ℝ} (hK : 1 ≤ K) (r : ℝ≥0) (hball : closedBall p (r : ℝ) ⊆ U)
    (hcomp : ∀ x ∈ U, ∀ y ∈ U,
      dist (f x) (f y) ≤ K * dist x y ∧ dist x y ≤ K * dist (f x) (f y))
    (hinv : ∀ z ∈ closedBall (0 : E) ((r : ℝ) / K), j z ∈ U ∧ f (j z) = z) :
    ghDistClosedBalls p (0 : E) r ≤ 2 * (K ^ 2 - 1) * (r : ℝ) := by
  have hp : p ∈ U := hball (mem_closedBall_self r.coe_nonneg)
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hKsq : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hi : 0 ≤ K⁻¹ := (inv_pos.mpr hK0).le
  have hi1 : K⁻¹ ≤ 1 := (inv_le_one₀ hK0).mpr hK
  have hcancel : K * K⁻¹ = 1 := mul_inv_cancel₀ hK0.ne'
  let : Nonempty (closedBall p (r : ℝ)) := ⟨⟨p, mem_closedBall_self r.coe_nonneg⟩⟩
  let : Nonempty (closedBall (0 : E) (r : ℝ)) := ⟨⟨0, mem_closedBall_self r.coe_nonneg⟩⟩
  let F : closedBall p (r : ℝ) → closedBall (0 : E) (r : ℝ) := fun x =>
    ⟨K⁻¹ • f x, by
      have hx := (hcomp x (hball x.property) p hp).1
      rw [hfp, dist_zero_right] at hx
      change dist (K⁻¹ • f x) 0 ≤ (r : ℝ)
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hi]
      calc
        _ ≤ K⁻¹ * (K * dist (x : X) p) := mul_le_mul_of_nonneg_left hx hi
        _ = dist (x : X) p := by rw [← mul_assoc, inv_mul_cancel₀ hK0.ne', one_mul]
        _ ≤ (r : ℝ) := x.property⟩
  have hFd (x y : closedBall p (r : ℝ)) :
      dist (F x) (F y) = K⁻¹ * dist (f x) (f y) := by
    change dist (K⁻¹ • f x) (K⁻¹ • f y) = _
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hi]
  have hdist (x y : closedBall p (r : ℝ)) :
      |dist x y - dist (F x) (F y)| ≤ 2 * (K ^ 2 - 1) * (r : ℝ) := by
    have hxy := hcomp x (hball x.property) y (hball y.property)
    have hFle : dist (F x) (F y) ≤ dist x y := by
      rw [hFd]
      calc
        _ ≤ K⁻¹ * (K * dist (x : X) y) := mul_le_mul_of_nonneg_left hxy.1 hi
        _ = dist x y := by rw [← mul_assoc, inv_mul_cancel₀ hK0.ne', one_mul]; rfl
    have hsource : dist x y ≤ K ^ 2 * dist (F x) (F y) := by
      rw [hFd]
      calc
        _ ≤ K * dist (f x) (f y) := hxy.2
        _ = _ := by field_simp
    have hdiam : dist x y ≤ 2 * (r : ℝ) := by
      change dist (x : X) (y : X) ≤ _
      calc
        _ ≤ dist (x : X) p + dist p (y : X) := dist_triangle _ _ _
        _ ≤ (r : ℝ) + (r : ℝ) := add_le_add x.property
          (by simpa only [mem_closedBall, dist_comm] using y.property)
        _ = _ := by ring
    rw [abs_of_nonneg (sub_nonneg.mpr hFle)]
    nlinarith [mul_le_mul_of_nonneg_left (hFle.trans hdiam) (sub_nonneg.mpr hKsq)]
  have hdense (z : closedBall (0 : E) (r : ℝ)) :
      ∃ x : closedBall p (r : ℝ), dist z (F x) ≤ (K ^ 2 - 1) * (r : ℝ) := by
    have hz : ‖(z : E)‖ ≤ (r : ℝ) := by
      simpa only [mem_closedBall, dist_zero_right] using z.property
    have hz' : K⁻¹ • (z : E) ∈ closedBall (0 : E) ((r : ℝ) / K) := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hi]
      simpa only [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_left hz hi
    obtain ⟨hj, hfj⟩ := hinv _ hz'
    have hjball : j (K⁻¹ • (z : E)) ∈ closedBall p (r : ℝ) := by
      have hh := (hcomp _ hj p hp).2
      rw [hfp, hfj, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hi] at hh
      rw [← mul_assoc, hcancel, one_mul] at hh
      exact hh.trans hz
    refine ⟨⟨j (K⁻¹ • (z : E)), hjball⟩, ?_⟩
    have hcoef : 0 ≤ 1 - K⁻¹ * K⁻¹ := by nlinarith
    have he : dist z (F ⟨j (K⁻¹ • (z : E)), hjball⟩) =
        (1 - K⁻¹ * K⁻¹) * ‖(z : E)‖ := by
      change dist (z : E) (K⁻¹ • f (j (K⁻¹ • (z : E)))) = _
      rw [hfj, smul_smul, dist_eq_norm]
      rw [show (z : E) - (K⁻¹ * K⁻¹) • (z : E) = (1 - K⁻¹ * K⁻¹) • (z : E) by
        rw [sub_smul, one_smul]]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef]
    rw [he]
    have hcoef' : 1 - K⁻¹ * K⁻¹ ≤ K ^ 2 - 1 := by
      nlinarith [sq_nonneg (K - K⁻¹)]
    exact (mul_le_mul_of_nonneg_left hz hcoef).trans
      (mul_le_mul_of_nonneg_right hcoef' r.coe_nonneg)
  have hgh : ghDist (closedBall p (r : ℝ)) (closedBall (0 : E) (r : ℝ)) ≤
      0 + (2 * (K ^ 2 - 1) * (r : ℝ)) / 2 + (K ^ 2 - 1) * (r : ℝ) := by
    apply ghDist_le_of_approx_subsets (s := univ) (fun x => F x.val)
    · intro x
      exact ⟨x, mem_univ _, by simp⟩
    · intro z
      obtain ⟨x, hx⟩ := hdense z
      exact ⟨⟨x, mem_univ _⟩, hx⟩
    · intro x y
      exact hdist x.val y.val
  change ghDist (closedBall p (r : ℝ)) (closedBall (0 : E) (r : ℝ)) ≤ _
  linarith

end Metric

open Manifold Filter DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Every point of a complete smooth Riemannian manifold has arbitrarily
accurate Euclidean closed-ball models at all sufficiently small scales. -/
theorem exists_radius_ghDistClosedBalls_lt_euclidean
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) {ε : ℝ} (hε : 0 < ε) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ≥0, 0 < r → (r : ℝ) ≤ R →
      Metric.ghDistClosedBalls p (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r <
        ε * (r : ℝ) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let a : ℝ := min (ε / 16) 1
  have ha : 0 < a := lt_min (div_pos hε (by norm_num)) zero_lt_one
  have ha1 : a ≤ 1 := min_le_right _ _
  have haε : a ≤ ε / 16 := min_le_left _ _
  let K : ℝ := 1 + a
  have hK : 1 < K := by dsimp only [K]; linarith
  have hK0 : 0 < K := zero_lt_one.trans hK
  have herror : 2 * (K ^ 2 - 1) < ε := by
    dsimp only [K]
    nlinarith [mul_le_mul_of_nonneg_left ha1 ha.le]
  obtain ⟨U, hpU, _hUchart, hcomp⟩ := exists_open_riemannianEDistOf_comparison g p hK
  let A := metricChartEuclideanEquiv g p
  let φ := extChartAt I p
  let z₀ := A (φ p)
  let f : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun x => A (φ x) - z₀
  let j : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → M := fun z => φ.symm (A.symm (z + z₀))
  have hfp : f p = 0 := sub_self _
  have hj0 : j 0 = p := by
    dsimp only [j, z₀]
    rw [zero_add, A.symm_apply_apply]
    exact φ.left_inv (mem_extChartAt_source p)
  have hAj : Continuous (fun z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
      A.symm (z + z₀)) := A.symm.continuous.comp (continuous_id.add continuous_const)
  have hjc : ContinuousAt j 0 := by
    have hh : ContinuousAt φ.symm
        (A.symm ((0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) + z₀)) := by
      simpa only [z₀, zero_add, A.symm_apply_apply] using continuousAt_extChartAt_symm (I := I) p
    exact hh.comp (x := 0) hAj.continuousAt
  have hjU : j ⁻¹' (U : Set M) ∈ 𝓝 0 :=
    hjc.preimage_mem_nhds (by rw [hj0]; exact U.isOpen.mem_nhds hpU)
  have htarget : (fun z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
      A.symm (z + z₀)) ⁻¹' φ.target ∈ 𝓝 0 := by
    apply hAj.continuousAt.preimage_mem_nhds
    simpa only [zero_add, z₀, A.symm_apply_apply] using extChartAt_target_mem_nhds (I := I) p
  obtain ⟨s, hs, hsball⟩ := Metric.mem_nhds_iff.mp (inter_mem hjU htarget)
  obtain ⟨t, ht, htball⟩ := Metric.mem_nhds_iff.mp (U.isOpen.mem_nhds hpU)
  refine ⟨min (s / 2) (t / 2), lt_min (by positivity) (by positivity), ?_⟩
  intro r hr hrR
  have hrs : (r : ℝ) ≤ s / 2 := hrR.trans (min_le_left _ _)
  have hrt : (r : ℝ) ≤ t / 2 := hrR.trans (min_le_right _ _)
  have hball : closedBall p (r : ℝ) ⊆ (U : Set M) := by
    intro x hx
    apply htball
    have hd : dist x p ≤ (r : ℝ) := hx
    change dist x p < t
    linarith
  have hcomparison : ∀ x ∈ U, ∀ y ∈ U,
      dist (f x) (f y) ≤ K * dist x y ∧ dist x y ≤ K * dist (f x) (f y) := by
    intro x hx y hy
    have hh := hcomp x hx y hy
    have heuc := edist_metricChartEuclideanEquiv g p x y
    dsimp only at heuc hh
    rw [← heuc] at hh
    have he (x y : M) : riemannianEDistOf g x y = edist x y := rfl
    rw [he, edist_dist, edist_dist, ← ENNReal.ofReal_mul hK0.le,
      ← ENNReal.ofReal_mul hK0.le] at hh
    change dist (A (φ x) - z₀) (A (φ y) - z₀) ≤ K * dist x y ∧
      dist x y ≤ K * dist (A (φ x) - z₀) (A (φ y) - z₀)
    rw [dist_sub_right]
    exact ⟨(ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK0.le dist_nonneg)).mp hh.1,
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK0.le dist_nonneg)).mp hh.2⟩
  have hinverse : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      ((r : ℝ) / K), j z ∈ U ∧ f (j z) = z := by
    intro z hz
    have hsmall : z ∈ ball 0 s := by
      have hd : dist z 0 ≤ (r : ℝ) / K := hz
      have hdiv : (r : ℝ) / K ≤ (r : ℝ) := div_le_self r.coe_nonneg hK.le
      change dist z 0 < s
      linarith
    have hzU := hsball hsmall
    refine ⟨hzU.1, ?_⟩
    dsimp only [f, j]
    rw [φ.right_inv hzU.2, A.apply_symm_apply]
    exact add_sub_cancel_right z z₀
  exact (Metric.ghDistClosedBalls_le_of_local_comparison p f j (U : Set M) hfp
    hK.le r hball hcomparison hinverse).trans_lt
      (mul_lt_mul_of_pos_right herror (by exact_mod_cast hr))

end DifferentialGeometry

namespace Metric
universe u
variable {X : Type u} [MetricSpace X] [ProperSpace X]

/-- An `n`-dimensional Euclidean closed-ball model supplies every rank `k≤n`
split-cone model, including the zero-dimensional transverse factor. -/
theorem isQuantitativelySymmetric_of_euclidean_ghDist
    {n k : ℕ} (hkn : k ≤ n) {p : X} {ε : ℝ} {r : ℝ≥0}
    (h : ghDistClosedBalls p (0 : EuclideanSpace ℝ (Fin n)) r < ε * (r : ℝ)) :
    IsQuantitativelySymmetric k ε r p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  let Z := ULift.{u} (AngularSphere (EuclideanSpace ℝ (Fin m)))
  let eZ : Z ≃ᵢ AngularSphere (EuclideanSpace ℝ (Fin m)) :=
    { toEquiv := Equiv.ulift
      isometry_toFun := fun _ _ => rfl }
  let e := SplitCone.isometryEquivEuclideanOfRound k m eZ
  have he : e SplitCone.vertex = 0 := SplitCone.isometryEquivEuclideanOfRound_vertex _ _ _
  have hzero : ghDistClosedBalls (0 : EuclideanSpace ℝ (Fin (k + m)))
      (SplitCone.vertex : SplitCone k Z) r = 0 := by
    calc
      _ = ghDistClosedBalls (SplitCone.vertex : SplitCone k Z)
          (0 : EuclideanSpace ℝ (Fin (k + m))) r := dist_comm _ _
      _ = 0 := by rw [← he]; exact ghDistClosedBalls_isometry e _ _
  refine ⟨Z, inferInstance, inferInstance, ?_⟩
  have htri : ghDistClosedBalls p (SplitCone.vertex : SplitCone k Z) r ≤
      ghDistClosedBalls p (0 : EuclideanSpace ℝ (Fin (k + m))) r +
        ghDistClosedBalls (0 : EuclideanSpace ℝ (Fin (k + m)))
          (SplitCone.vertex : SplitCone k Z) r := dist_triangle _ _ _
  rw [hzero, add_zero] at htri
  exact htri.trans_lt h
end Metric
