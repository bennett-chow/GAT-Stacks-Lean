/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.OriginalRadiusHarmonicCombinationTolerance
import RicciFlow.CheegerNaber2015.Laplacian.SplittingRank
import RicciFlow.CheegerNaber2015.Splitting.OperatorBound

/-!
# The Euclidean operator bound for harmonic splitting coordinates

Original averaged Gram errors on a doubled ball give scalar gradient
estimates in every unit target direction. Duality gives the sharp
operator estimate on the inner ball, with no square-root rank loss.
-/

noncomputable section

open Manifold Set MeasureTheory WithLp
open scoped Manifold ContDiff

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Bounds for the gradients of all unit scalar combinations give the true
Euclidean operator norm bound for the joint differential. -/
theorem tuple_differential_bound_of_unit_combinations
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ) {x : M}
    (hu : ∀ j, MDifferentiableAt I 𝓘(ℝ, ℝ) (u j) x) {K : ℝ} (hK : 0 ≤ K)
    (hgrad : ∀ c : Fin k → ℝ, (∑ j, c j ^ 2) = 1 →
      Real.sqrt (normGradSqFun g (fun y => ∑ j, c j * u j y) x) ≤ K)
    (w : TangentSpace I x) :
    ‖toLp 2 (fun j => mvfderiv I (u j) x w)‖ ≤ K * Real.sqrt (g.inner x w w) := by
  let v := toLp 2 (fun j => mvfderiv I (u j) x w)
  change ‖v‖ ≤ _
  by_cases hz : v = 0
  · rw [hz, norm_zero]; exact mul_nonneg hK (Real.sqrt_nonneg _)
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  let c := fun j => v j / ‖v‖
  have hc : ∑ j, c j ^ 2 = 1 := by
    simp only [c, div_pow, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]
    exact div_self (pow_ne_zero _ hn)
  let f := fun y => ∑ j, c j * u j y
  have hdf : mvfderiv I f x w = ‖v‖ := by
    unfold f
    rw [mvfderiv_finset_sum_apply_at Finset.univ (fun j y => c j * u j y) w
      (fun j _ => mdifferentiableAt_const.mul (hu j))]
    simp only [mvfderiv_const_mul_apply (I := I) _ w (hu _)]
    calc
      (∑ j, c j * mvfderiv I (u j) x w) = (∑ j, (v j) ^ 2) / ‖v‖ := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by change v j / ‖v‖ * v j = v j ^ 2 / ‖v‖; ring
      _ = ‖v‖ := by rw [← EuclideanSpace.real_norm_sq_eq]; field_simp
  have he := g.abs_metric_inner_le_sqrt_metric_quadratic x (gradFun g f x) w
  have hfun : g.inner x (gradFun g f x) w = mvfderiv I f x w := inner_gradFun g f x w
  rw [hfun, hdf, abs_of_nonneg (norm_nonneg v)] at he
  exact he.trans (mul_le_mul_of_nonneg_right (hgrad c hc) (Real.sqrt_nonneg _))

universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- With a tolerance depending only on dimension and desired accuracy,
component splitting on the doubled ball gives the sharper Euclidean operator
bound on the inner ball. The same function and metric are used throughout. -/
theorem exists_pos_componentSplitting_operator_tolerance (n : ℕ) (hn : 2 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M), RiemannianMetricComplete g →
      ∀ (p : M) {r : ℝ}, 0 < r →
      ricciBoundedBelowOn g (riemannianBallOf g p (2 * r)) (-((n - 1 : ℕ) : ℝ) * τ / r ^ 2) →
      ∀ {k : ℕ} (u : Fin k → M → ℝ), IsComponentSplittingOnBall g u p (2 * r) τ →
      ∀ x ∈ riemannianBallOf g p r, ∀ w : TangentSpace (𝓡 n) x,
      ‖toLp 2 (fun j => mvfderiv (𝓡 n) (u j) x w)‖ ≤ (1 + ε) * Real.sqrt (g.inner x w w) := by
  classical
  have hdim : Module.finrank ℝ (Euc n) = n := by simp
  have hn' : 2 ≤ Module.finrank ℝ (Euc n) := by rwa [hdim]
  choose d hd hd1 hder using fun j : Fin (n + 1) =>
    exists_pos_original_radius_harmonic_combination_tolerance.{u} (I := 𝓡 n) hn' j.val hε
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  let b := ((n : ℝ) + 1) ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  let τ := min (d j) (1 / (2 * b))
  have hτ : 0 < τ := lt_min (hd j) (by positivity)
  refine ⟨τ, hτ, (min_le_left ..).trans (hd1 j), ?_⟩
  intro M _ _ _ _ _ _ _ g hg p r hr hRic k u h
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hk := h.rank_le_finrank (by
    rw [hdim]; change b * τ < 1
    have hh := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hb)).mp
      (show τ ≤ 1 / (2 * b) from min_le_right ..)
    nlinarith only [hh])
  let j' : Fin (n + 1) := ⟨k, by omega⟩
  have ht : τ ≤ d j' := (min_le_left ..).trans (hj j' (Finset.mem_univ _))
  have H := h.mono ht
  have hcurv : ricciBoundedBelowOn g (riemannianBallOf g p (2 * r))
      (((Module.finrank ℝ (Euc n) - 1 : ℕ) : ℝ) * (-d j') / r ^ 2) := by
    rw [hdim]
    intro y hy w
    apply le_trans _ (hRic y hy w)
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg g y w)
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have ha : 0 ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith [mul_le_mul_of_nonneg_left ht ha]
  have hh := hder j' M g hg p r hr hcurv u H.smooth H.harmonic
    (fun i j => (H.integral_gram_error_sq_lt i j).1)
    (fun i j => (H.integral_gram_error_sq_lt i j).2.le)
  intro x hx
  have hx2 := riemannianBallOf_mono g p (show r ≤ 2 * r by linarith) hx
  have hopen := isOpen_lt (continuous_riemannianEDist g p)
    (continuous_const (y := ENNReal.ofReal (2 * r)))
  exact tuple_differential_bound_of_unit_combinations g u
    (fun j => ((H.smooth j).contMDiffAt (hopen.mem_nhds hx2)).mdifferentiableAt (by simp))
    (by positivity : 0 ≤ 1 + ε) (fun c hc => (hh c hc x hx).2)

end DifferentialGeometry
