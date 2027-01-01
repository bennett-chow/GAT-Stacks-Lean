/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.GromovHausdorffSplitting
import RicciFlow.CheegerNaber2015.AlmostSplitting.OperatorEstimate
import RicciFlow.CheegerNaber2015.AlmostSplitting.FixedBalls

/-!
# Harmonic coordinates with the joint operator bound from (1.22)

The tolerance is chosen before the manifold, the transverse factor, and the
splitting rank. Both component splitting and the Euclidean operator estimate
hold for the same centered map on the requested original ball.
-/

noncomputable section

open Manifold Metric Set WithLp
open scoped Manifold ContDiff NNReal

namespace Metric

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Unbased closeness at scale δ⁻¹ supplies a based approximation at scale
d⁻¹ for every sufficiently small δ relative to d. The transverse center can
change, while the Euclidean coordinate at the chosen center is always zero. -/
theorem exists_based_product_approximation_of_ghDistClosedBalls_le_tolerance
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [ProperSpace X] [ProperSpace Y]
    (p : X) (y₀ : Y) {k : ℕ} (v : Euc k) (hv : ‖v‖ = 1)
    {d δ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hδ : 0 < δ) (hδd : δ ≤ d / 8)
    (hgh : ghDistClosedBalls p (toLp 2 ((0 : Euc k), y₀)) (Real.toNNReal δ⁻¹) < δ) :
    ∃ (y : Y) (F : ball p d⁻¹ → WithLp 2 (Euc k × Y)),
      (∀ x, x.val = p → F x = toLp 2 (0, y)) ∧
      (∀ x z, |dist (F x) (F z) - dist x z| ≤ d) ∧
      ∀ z ∈ ball (toLp 2 (0, y)) (d⁻¹ - d), ∃ x, dist (F x) z ≤ d := by
  have hδ8 : δ ≤ 1 / 8 := by linarith
  have hi := inv_anti₀ hδ hδ8
  norm_num at hi
  have hT : d⁻¹ ≤ δ⁻¹ / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    calc
      d⁻¹ * 2 ≤ d⁻¹ * 8 := mul_le_mul_of_nonneg_left (by norm_num) (inv_nonneg.mpr hd.le)
      _ = (d / 8)⁻¹ := by rw [inv_div]; ring
      _ ≤ δ⁻¹ := inv_anti₀ hδ hδd
  have happ := exists_closedBall_approximation_of_ghDistClosedBalls_lt hgh
  rw [Real.coe_toNNReal _ (inv_pos.mpr hδ).le] at happ
  obtain ⟨F, hd', hden⟩ := happ
  exact exists_based_product_approximation_of_closedBall_approximation p y₀ v hv
    (inv_pos.mpr hd) hT (by positivity) (by linarith : 32 * (2 * δ) ≤ δ⁻¹)
    (by linarith : 2 * (2 * δ) ≤ d) F hd' hden

end Metric

namespace DifferentialGeometry

open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison

universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Cheeger–Naber Lemma 1.21(2) in the stronger Euclidean operator-norm
convention. Equation (1.22) with actual compact GH distance and the Ricci
lower bound produce one centered original harmonic tuple with all strict
Gram and Hessian estimates and the sharp joint differential bound. -/
theorem exists_splitting_with_operator_bound_of_ghDistClosedBalls_product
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
      ∃ u : Fin k → M → ℝ, (∀ j, u j p = 0) ∧ IsComponentSplittingOnBall g u p r ε ∧
        ∀ x ∈ riemannianBallOf g p r, ∀ w : TangentSpace (𝓡 n) x,
          ‖toLp 2 (fun j => mvfderiv (𝓡 n) (u j) x w)‖ ≤ (1 + ε) * Real.sqrt (g.inner x w w) := by
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  obtain ⟨τ, hτ, _, hop⟩ := exists_pos_componentSplitting_operator_tolerance.{u} n hn hε
  obtain ⟨θ, hθ, hre⟩ := exists_pos_fixed_ball_splitting_restriction.{u} (I := 𝓡 n)
    hr (show r ≤ 2 * r by linarith) hε
  obtain ⟨d, hd, hd1, _, hprod⟩ := exists_splitting_of_based_product_approximation.{u} n hn
    (show 0 < 2 * r by positivity) (lt_min hτ hθ)
  let δ := min (d / 8) (τ / r ^ 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδd : δ ≤ d / 8 := min_le_left ..
  have hδ1 : δ ≤ 1 := by linarith
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic k Y _ _ y₀
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  intro hgh
  cases k with
  | zero =>
    let : MeasurableSpace M := borel M
    let : BorelSpace M := ⟨rfl⟩
    obtain ⟨hm, hf⟩ := riemannianBall_volume_ne_zero_ne_top g hg p hr
    refine ⟨Fin.elim0, fun j => j.elim0, ⟨hr, hε, hm, hf, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩, ?_⟩
    intro x _ w
    rw [Subsingleton.elim (toLp 2 _) (0 : Euc 0), norm_zero]
    positivity
  | succ k =>
    obtain ⟨y, F, hp, hdist, hden⟩ :=
      exists_based_product_approximation_of_ghDistClosedBalls_le_tolerance p y₀
        (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) (by simp) hd hd1 hδ hδd hgh
    have hcurv {a : ℝ} (ha : δ ≤ a) : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * a) := by
      intro x w
      apply le_trans _ (hRic x w)
      apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg g x w)
      exact mul_le_mul_of_nonpos_left ha (neg_nonpos.mpr (Nat.cast_nonneg _))
    obtain ⟨u, hu, hsplit, _⟩ := hprod M g hg p (hcurv (by linarith)) y F hp hdist hden
    have hRic1 := hcurv hδ1
    have hRicτ := hcurv (show δ ≤ τ / r ^ 2 from min_le_right ..)
    refine ⟨u, hu, hre hg ?_ (hsplit.mono (min_le_right ..)), hop M g hg p hr ?_ u
      (hsplit.mono (min_le_left ..))⟩
    · intro x _ w
      simpa only [finrank_euclideanSpace_fin, mul_neg, mul_one, neg_mul, one_mul] using hRic1 x w
    · intro x _ w
      simpa only [mul_div_assoc] using hRicτ x w

end DifferentialGeometry
