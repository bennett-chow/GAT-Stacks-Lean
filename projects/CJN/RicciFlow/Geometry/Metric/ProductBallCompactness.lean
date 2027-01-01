/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.CorrespondenceBalls
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Product-ball approximations and compactness of the actual transverse factors.
The first coordinate stays fixed when lifting a factor approximation. The
additive product-distance error is bounded by the factor-distance error.
Finite product nets pull back to factor-ball nets with a controlled mesh;
uniform nets then give an actual compact factor limit and convergent marked
centers. No geodesic structure of the factors is assumed. -/

noncomputable section
open Set Metric WithLp
namespace WithLp

/-- An additive error in the second-factor distance bounds the additive
error in the L² product distance, with the first coordinates fixed. -/
theorem abs_prod_dist_sub_le {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    (a b : X) (y y' : Y) (z z' : Z) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : |dist y y' - dist z z'| ≤ δ) :
    |dist (toLp 2 (a, y)) (toLp 2 (b, y')) -
      dist (toLp 2 (a, z)) (toLp 2 (b, z'))| ≤ δ := by
  have hab := abs_le.mp h
  have hs₁ := prod_dist_sq_eq_of_L2 (toLp 2 (a, y)) (toLp 2 (b, y'))
  have hs₂ := prod_dist_sq_eq_of_L2 (toLp 2 (a, z)) (toLp 2 (b, z'))
  simp only [toLp_fst, toLp_snd] at hs₁ hs₂
  have hle₁ : dist y y' ≤ dist (toLp 2 (a, y)) (toLp 2 (b, y')) :=
    dist_snd_le (toLp 2 (a, y)) (toLp 2 (b, y'))
  have hle₂ : dist z z' ≤ dist (toLp 2 (a, z)) (toLp 2 (b, z')) :=
    dist_snd_le (toLp 2 (a, z)) (toLp 2 (b, z'))
  have hsq₁ := mul_self_le_mul_self (dist_nonneg (x := y) (y := y'))
    (show dist y y' ≤ dist z z' + δ by linarith)
  have hsq₂ := mul_self_le_mul_self (dist_nonneg (x := z) (y := z'))
    (show dist z z' ≤ dist y y' + δ by linarith)
  have hleft : dist (toLp 2 (a, y)) (toLp 2 (b, y')) ≤
      dist (toLp 2 (a, z)) (toLp 2 (b, z')) + δ := by
    apply (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg hδ)).mp
    nlinarith [mul_le_mul_of_nonneg_right hle₂ hδ]
  have hright : dist (toLp 2 (a, z)) (toLp 2 (b, z')) ≤
      dist (toLp 2 (a, y)) (toLp 2 (b, y')) + δ := by
    apply (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg hδ)).mp
    nlinarith [mul_le_mul_of_nonneg_right hle₁ hδ]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end WithLp

namespace Metric.BallCorrespondence

/-- A finite-distortion dense map on a transverse closed ball lifts to a
based product correspondence. The product radius stays within the factor
ball, and the first coordinate is kept unchanged. -/
def ofProductFactorApproximation {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    (a : X) (y : Y) (z : Z) {R T δ : ℝ} (hT : 0 ≤ T) (hRT : R ≤ T) (hδ : 0 ≤ δ)
    (f : closedBall y T → Z)
    (hf : ∀ x w, |dist (f x) (f w) - dist x w| ≤ δ)
    (hn : ∀ w, ∃ x, dist (f x) w ≤ δ)
    (hc : dist (f ⟨y, mem_closedBall_self hT⟩) z ≤ δ) :
    BallCorrespondence (toLp 2 (a, y)) (toLp 2 (a, z)) R (3 * δ) where
  rel x w := ∃ h : x.snd ∈ closedBall y T,
    dist (toLp 2 (x.fst, f ⟨x.snd, h⟩)) w ≤ δ
  center := ⟨mem_closedBall_self hT, by
    apply (sq_le_sq₀ dist_nonneg hδ).mp
    rw [prod_dist_sq_eq_of_L2]
    simpa using (sq_le_sq₀ dist_nonneg hδ).mpr hc⟩
  distortion := by
    rintro x w x' w' ⟨hx, hxw⟩ ⟨hx', hxw'⟩
    have hdist := WithLp.abs_prod_dist_sub_le x.fst x'.fst
      x.snd x'.snd (f ⟨x.snd, hx⟩) (f ⟨x'.snd, hx'⟩) hδ
      (by rw [abs_sub_comm]; exact hf _ _)
    have hh := dist_dist_dist_le (toLp 2 (x.fst, f ⟨x.snd, hx⟩))
      (toLp 2 (x'.fst, f ⟨x'.snd, hx'⟩)) w w'
    rw [Real.dist_eq] at hh
    have hxeta : toLp 2 (x.fst, x.snd) = x := by
      apply WithLp.ofLp_injective
      exact Prod.eta x.ofLp
    have hx'eta : toLp 2 (x'.fst, x'.snd) = x' := by
      apply WithLp.ofLp_injective
      exact Prod.eta x'.ofLp
    rw [hxeta, hx'eta] at hdist
    exact (abs_sub_le _ _ _).trans ((add_le_add hdist hh).trans (by linarith))
  cover_left x hx := by
    have hs : x.snd ∈ closedBall y T :=
      (WithLp.dist_snd_le x (toLp 2 (a, y))).trans (hx.trans hRT)
    exact ⟨toLp 2 (x.fst, f ⟨x.snd, hs⟩), hs, (dist_self _).le.trans hδ⟩
  cover_right w _ := by
    obtain ⟨x, hx⟩ := hn w.snd
    refine ⟨toLp 2 (w.fst, x.val), x.property, ?_⟩
    apply (sq_le_sq₀ dist_nonneg hδ).mp
    rw [prod_dist_sq_eq_of_L2]
    simpa using (sq_le_sq₀ dist_nonneg hδ).mpr hx

end Metric.BallCorrespondence

noncomputable section
open Set Filter WithLp
open scoped Topology
namespace Metric

/-- A product-ball net controls the transverse factor-ball net, with twice
the mesh and no increase in cardinality. -/
theorem HasBallNet.factor_snd {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (a : X) (y : Y) {R s : ℝ} {N : ℕ}
    (H : HasBallNet (toLp 2 (a, y)) R s N) : HasBallNet y R (2 * s) N := by
  have hd (x z : Y) : dist (toLp 2 (a, x)) (toLp 2 (a, z)) = dist x z := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp only [prod_dist_sq_eq_of_L2, toLp_fst, toLp_snd, dist_self,
      zero_pow (by decide : 2 ≠ 0), zero_add]
  let f (x : closedBall y R) : closedBall (toLp 2 (a, y)) R :=
    ⟨toLp 2 (a, x.val), (hd x.val y).trans_le x.property⟩
  have hf (x z : closedBall y R) : |dist (f x) (f z) - dist x z| ≤ 0 := by
    change |dist (toLp 2 (a, x.val)) (toLp 2 (a, z.val)) - dist x.val z.val| ≤ 0
    rw [hd, sub_self, abs_zero]
  obtain ⟨A, hA, hnet⟩ := H
  obtain ⟨B, hB, hcover⟩ := exists_finset_cover_of_distortion_and_image_cover f hf A
    (fun z => hnet (f z))
  exact ⟨B, hB.trans hA, by simpa only [add_zero] using hcover⟩

/-- Uniform product-ball nets give uniform nets in their actual transverse
factor balls. No geodesic hypothesis on the factors is required. -/
theorem UniformBallNets.factor_snd {X : ℕ → Type*} {Y : ℕ → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)] (a : ∀ i, X i) (y : ∀ i, Y i)
    {R : ℝ} (H : UniformBallNets (fun i => toLp 2 (a i, y i)) R) :
    UniformBallNets y R := by
  intro s hs
  obtain ⟨N, hN⟩ := H (s / 2) (half_pos hs)
  refine ⟨N, ?_⟩
  filter_upwards [hN] with i hi
  simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hi.factor_snd (a i) (y i)

/-- Uniform nets transfer through vanishing-distortion based correspondences
at any strictly buffered radius. -/
theorem UniformBallNets.of_correspondences {X Y : ℕ → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)] (x : ∀ i, X i) (y : ∀ i, Y i)
    {r R S : ℝ} (hrR : r ≤ R) (hrS : r < S) (H : UniformBallNets y S)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (C : ∀ i, BallCorrespondence (x i) (y i) R (δ i)) : UniformBallNets x r := by
  intro s hs
  obtain ⟨N, hN⟩ := H (s / 4) (by positivity)
  refine ⟨N, ?_⟩
  filter_upwards [hN, hδ.eventually_lt_const (half_pos hs),
    hδ.eventually_lt_const (sub_pos.mpr hrS)] with i hi hdi hbuffer
  obtain ⟨F, hF, hnet⟩ := (C i).hasBallNet hrR (S := S)
    (by rw [dist_self]; linarith) hi
  exact ⟨F, hF, fun z => by
    obtain ⟨w, hw, hzw⟩ := hnet z
    exact ⟨w, hw, hzw.trans (by linarith)⟩⟩

end Metric

noncomputable section
open Set Filter GromovHausdorff
open scoped Topology
namespace Metric

/-- Uniform finite nets in the actual factor balls give compact approximations
along a subsequence, including convergence of the marked centers. -/
theorem exists_closedBall_approximations_subseq {Y : ℕ → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, ProperSpace (Y i)] (y : ∀ i, Y i)
    {R : ℝ} (hR : 0 ≤ R) (H : UniformBallNets y R) :
    ∃ (φ : ℕ → ℕ) (W : Type) (_ : MetricSpace W) (_ : CompactSpace W)
      (z : W) (δ : ℕ → ℝ) (f : ∀ i, closedBall (y (φ i)) R → W),
      StrictMono φ ∧ (∀ i, 0 ≤ δ i) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ i a b, |dist (f i a) (f i b) - dist a b| ≤ δ i) ∧
      (∀ i w, ∃ a, dist (f i a) w ≤ δ i) ∧
      Tendsto (fun i => f i ⟨y (φ i), mem_closedBall_self hR⟩) atTop (𝓝 z) := by
  let u (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn (n : ℕ) : ∃ K, ∀ i, ∃ t : Finset (closedBall (y i) R), t.card ≤ K ∧
      ∀ a, ∃ b ∈ t, dist a b < u n :=
    exists_uniform_closedBall_cover_bound_of_eventually Y y (by dsimp [u]; positivity)
      (H (u n) (by dsimp [u]; positivity))
  choose K hK using hn
  let : ∀ i, Nonempty (closedBall (y i) R) := fun i => ⟨⟨y i, mem_closedBall_self hR⟩⟩
  have hdiam (i : ℕ) : diam (univ : Set (closedBall (y i) R)) ≤ 2 * R := by
    rw [← isometry_subtype_coe.diam_image, image_univ, Subtype.range_coe]
    exact diam_closedBall hR
  obtain ⟨a, φ, hφ, ht⟩ := exists_tendsto_subseq_toGHSpace_of_finset_covers
    (fun i => closedBall (y i) R) hu hdiam (fun i n => hK n i)
  have hGH : Tendsto (fun i => ghDist (closedBall (y (φ i)) R) a.Rep) atTop (𝓝 0) := by
    simpa only [ghDist, a.toGHSpace_rep, dist_self] using ht.dist (tendsto_const_nhds (x := a))
  obtain ⟨δ, f, hδ, hδt, hf, hn⟩ := SplitCone.exists_approximations_of_link_convergence
    (fun i => closedBall (y (φ i)) R) a.Rep hGH
  obtain ⟨z, _, ψ, hψ, hz⟩ := (isCompact_univ : IsCompact (univ : Set a.Rep)).tendsto_subseq
    (fun i => mem_univ (f i ⟨y (φ i), mem_closedBall_self hR⟩))
  exact ⟨φ ∘ ψ, a.Rep, inferInstance, inferInstance, z, δ ∘ ψ, fun i => f (ψ i),
    hφ.comp hψ, fun i => hδ (ψ i), hδt.comp hψ.tendsto_atTop,
    fun i => hf (ψ i), fun i => hn (ψ i), hz⟩

end Metric
