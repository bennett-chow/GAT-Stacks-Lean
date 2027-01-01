/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.OperatorEstimate
import RicciFlow.CheegerNaber2015.AlmostSplitting.ShiftedBalls
import RicciFlow.CheegerNaber2015.AlmostSplitting.ScalarDoubleBall

/-! # Sharp joint Lipschitz control of the original tuple on interior paths -/

noncomputable section

open Set Metric Manifold WithLp MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers

universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- On a closed interior ball every unit linear combination of the actual
original coordinates has gradient norm at most 1+ε, simultaneously. -/
theorem exists_pos_interior_directional_gradient (n k : ℕ) (hn : 2 ≤ n)
    {P S ε : ℝ} (hP : 0 < P) (hPS : P < S) (hε : 0 < ε) :
    ∃ θ > 0, θ ≤ 1 ∧ ∀ {δ : ℝ}, δ ≤ θ →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M), RiemannianMetricComplete g →
      ∀ (p : M), RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * δ) →
      ∀ (u : Fin k → M → ℝ), IsComponentSplittingOnBall g u p S δ →
      ∀ (c : Fin k → ℝ), (∑ i, c i ^ 2) = 1 → ∀ x ∈ riemannianClosedBallOf g p P,
        Real.sqrt (normGradSqFun g (fun z => ∑ i, c i * u i z) x) ≤ 1 + ε := by
  have he : Module.finrank ℝ (Euc n) = n := by simp
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by omega⟩
  obtain ⟨a,ha,ha1,hgrad⟩ := exists_pos_original_radius_harmonic_combination_tolerance.{u}
    (I := 𝓡 n) (by omega) k hε
  let r := min ((S - P) / 2) 1
  have hr : 0 < r := lt_min (by linarith) zero_lt_one
  have hr1 : r ≤ 1 := min_le_right ..
  have hroom : P + 2 * r ≤ S := by linarith [show r ≤ (S - P) / 2 from min_le_left ..]
  obtain ⟨t,ht,hshift⟩ := exists_pos_shifted_ball_splitting_restriction.{u} (I := 𝓡 n)
    hP (show 0 < 2 * r by positivity) hroom ha
  refine ⟨min a t, lt_min ha ht, (min_le_left ..).trans ha1,?_⟩
  intro δ hδ M _ _ _ _ _ _ _ g hg p hRic u hs c hc x hx
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hδa := hδ.trans (min_le_left a t)
  have hweak : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ)) := by
    simpa using RicciBoundedBelow.mono_deficit (hδa.trans ha1) hRic
  have H := hshift hg (o := p) (k := k) (f := u)
    (by apply ricciBoundedBelowOn_of_global; simpa using hweak)
    (hs.mono (hδ.trans (min_le_right a t))) x hx
  have hcurv : ricciBoundedBelowOn g (riemannianBallOf g x (2 * r))
      (((Module.finrank ℝ (Euc n) - 1 : ℕ) : ℝ) * (-a) / r ^ 2) := by
    apply ricciBoundedBelowOn_of_global
    intro y w
    apply le_trans _ (hRic y w)
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg g y w)
    rw [he]
    apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
    have Hδ := hs.tolerance_pos.le
    have Hr : r ^ 2 ≤ 1 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
    have hh := mul_le_mul_of_nonneg_left (show δ * r ^ 2 ≤ a by
      calc
        δ * r ^ 2 ≤ δ * 1 := mul_le_mul_of_nonneg_left Hr Hδ
        _ ≤ a := by simpa using hδa) (Nat.cast_nonneg (α := ℝ) (n - 1))
    linarith only [hh]
  exact (hgrad M g hg x r hr hcurv u H.smooth H.harmonic
    (fun i j => (H.integral_gram_error_sq_lt i j).1)
    (fun i j => (H.integral_gram_error_sq_lt i j).2.le) c hc x
    (by change riemannianEDistOf g x x < _; rw [riemannianEDistOf_self, ENNReal.ofReal_pos];
        exact hr)).2

/-- A pair joined with radial room sees the sharp Euclidean distance
estimate for the whole tuple. No target-rank factor is lost. -/
theorem exists_pos_interior_tuple_lipschitz (n k : ℕ) (hn : 2 ≤ n) {P S ε : ℝ}
    (hP : 0 < P) (hPS : P < S) (hε : 0 < ε) :
    ∃ θ > 0, θ ≤ 1 ∧ ∀ {δ : ℝ}, δ ≤ θ →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M), RiemannianMetricComplete g →
      ∀ (p : M), RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * δ) →
      ∀ (u : Fin k → M → ℝ), IsComponentSplittingOnBall g u p S δ → ∀ (x y : M),
        (riemannianEDistOf g p x).toReal + (riemannianEDistOf g x y).toReal ≤ P →
        dist (euclideanTuple u y) (euclideanTuple u x) ≤
          (riemannianEDistOf g x y).toReal * (1 + ε) := by
  let Q := (P + S) / 2
  have hPQ : P < Q := by dsimp [Q]; linarith
  have hQS : Q < S := by dsimp [Q]; linarith
  obtain ⟨θ,hθ,hθ1,H⟩ := exists_pos_interior_directional_gradient.{u} n k hn
    (hP.trans hPQ) hQS hε
  refine ⟨θ,hθ,hθ1,?_⟩
  intro δ hδ M _ _ _ _ _ _ _ g hg p hRic u hs x y hsize
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let v := euclideanTuple u y - euclideanTuple u x
  rw [dist_eq_norm]
  change ‖v‖ ≤ _
  by_cases hz : v = 0
  · rw [hz, norm_zero]; positivity
  have hn' := norm_ne_zero_iff.mpr hz
  let c (j : Fin k) := v j / ‖v‖
  have hc : ∑ j, c j ^ 2 = 1 := by
    simp only [c, div_pow, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]
    exact div_self (pow_ne_zero _ hn')
  let f (z : M) := ∑ j, c j * u j z
  have hval : f y - f x = ‖v‖ := by
    dsimp only [f]
    rw [← Finset.sum_sub_distrib]
    calc
      _ = (∑ j, v j ^ 2) / ‖v‖ := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        change (u j y - u j x) / ‖v‖ * u j y - (u j y - u j x) / ‖v‖ * u j x =
          (u j y - u j x) ^ 2 / ‖v‖
        ring
      _ = ‖v‖ := by rw [← EuclideanSpace.real_norm_sq_eq]; field_simp
  let d := (riemannianEDistOf g p x).toReal
  let r := Q - d
  have hi (z : M) (hz : z ∈ riemannianBallOf g x r) : z ∈ riemannianBallOf g p Q := by
    have hr := (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g x z)).mp hz
    apply (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g p z)).mpr
    have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨riemannianEDistOf_ne_top g p x, riemannianEDistOf_ne_top g x z⟩)
      (riemannianEDistOf_triangle g p x z)
    rw [ENNReal.toReal_add (riemannianEDistOf_ne_top g p x) (riemannianEDistOf_ne_top g x z)] at ht
    dsimp [r,d] at hr
    linarith
  have hy := (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g x y)).mpr
    (show (riemannianEDistOf g x y).toReal < r by dsimp [r,d]; linarith)
  have hh := abs_sub_le_radial_dist_mul_of_gradient_bound g hg x (by positivity : 0 ≤ 1 + ε)
    ((contMDiffOn_finsetSum (fun i _ => contMDiffOn_const.mul (hs.smooth i))).of_le
      (by simp) |>.mono (fun z hz => riemannianBallOf_mono g p hQS.le (hi z hz)))
    (fun z hz => H hδ M g hg p hRic u hs c hc z
      (show riemannianEDistOf g p z ≤ ENNReal.ofReal Q from (hi z hz).le)) hy
  change |f y - f x| ≤ _ at hh
  rw [hval, abs_of_nonneg (norm_nonneg _)] at hh
  exact hh

end DifferentialGeometry
