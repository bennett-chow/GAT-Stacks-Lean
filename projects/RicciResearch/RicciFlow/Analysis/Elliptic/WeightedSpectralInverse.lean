/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.WeightedSpectralOperator
import RicciFlow.Analysis.Elliptic.WeightedPoissonEnergy
import RicciFlow.Analysis.Operator.CompactPerturbation

/-! The normalized weighted Poisson operator is a bounded isomorphism at
every integer Sobolev order. Coercivity of its existing weak form gives
injectivity by smooth density; the compact perturbation theorem gives
surjectivity on the same fixed spectral spaces. -/

noncomputable section
open MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Laplacian DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Operator RicciFlow.Geometry.Operator
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace

namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem operator_injective (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (k : ℕ)
    (hB : IsCoercive (weightedPoissonForm g (expNegDensity f))) :
    Function.Injective (weightedPoissonHsOperator g f k) := by
  obtain ⟨c, hc, hcoercive⟩ := hB
  let A := weightedPoissonHsOperator g f k
  let jX := scalarHsToLp g (by positivity : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))
  let jY := scalarHsToLp g (by positivity : (0 : ℝ) ≤ (k : ℝ))
  let Bρ := appHs g 0 0 (k + 2) (scalarCc g (expNegDensity f))
  have hsmooth (u : C^∞⟮I, M; ℝ⟯) :
      ⟪jX (Bρ (smoothScalarToHs g ((k + 2 : ℕ) : ℝ) u)),
        jY (A (smoothScalarToHs g ((k + 2 : ℕ) : ℝ) u))⟫_ℝ =
      weightedPoissonForm g (expNegDensity f)
        (smoothToH1Compl g (⟨u, u.contMDiff⟩ : SmoothScalar g))
        (smoothToH1Compl g (⟨u, u.contMDiff⟩ : SmoothScalar g)) := by
    dsimp only [jX, jY, Bρ, A]
    rw [appHs_smoothScalarToHs, weightedPoissonHsOperator_smooth,
      scalarHsToLp_smoothScalarToHs, scalarHsToLp_smoothScalarToHs,
      smoothToLp_inner_eq_integral_mul]
    calc
      _ = ∫ x : M, (expNegDensity f x * u x) * (positiveWeightedLaplacian g f u x +
          ∫ y : M, expNegDensity f y * u y ∂riemannianVolumeMeasure I M g)
          ∂riemannianVolumeMeasure I M g := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro x
        change (expNegDensity f x * u x) * (positiveWeightedLaplacian g f u x +
          (∫ y : M, expNegDensity f y * u y ∂riemannianVolumeMeasure I M g) * 1) = _
        rw [mul_one]
      _ = _ := (weightedPoissonForm_expNeg_smooth_eq_integral g f u u).symm
  have hbound (u : TensorHs g 0 0 ((k + 2 : ℕ) : ℝ)) :
      c * ‖jX u‖ ^ 2 ≤ ⟪jX (Bρ u), jY (A u)⟫_ℝ := by
    refine (smoothScalarToHs_denseRange g (by positivity :
      (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))).induction_on u ?_ ?_
    · exact isClosed_le (continuous_const.mul (jX.continuous.norm.pow 2))
        ((jX.continuous.comp Bρ.continuous).inner (jY.continuous.comp A.continuous))
    intro v
    rw [hsmooth]
    have hn := norm_scalarHsToLp_smooth_le_H1 g
      (by positivity : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ)) v
    calc
      _ ≤ c * ‖smoothToH1Compl g (⟨v, v.contMDiff⟩ : SmoothScalar g)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hc.le
      _ ≤ _ := by
        simpa only [pow_two, mul_assoc] using
          hcoercive (smoothToH1Compl g (⟨v, v.contMDiff⟩ : SmoothScalar g))
  have hzero (u : TensorHs g 0 0 ((k + 2 : ℕ) : ℝ)) (hu : A u = 0) : u = 0 := by
    have h := hbound u
    rw [hu, map_zero, inner_zero_right] at h
    have hs : ‖jX u‖ ^ 2 ≤ 0 := (mul_le_mul_iff_right₀ hc).mp (by simpa only [mul_zero] using h)
    have hn : ‖jX u‖ = 0 := by nlinarith [norm_nonneg (jX u)]
    apply scalarHsToLp_injective g (by positivity : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))
    simpa only [map_zero] using norm_eq_zero.mp hn
  intro u v huv
  apply sub_eq_zero.mp
  exact hzero (u - v) (by rw [map_sub, huv, sub_self])

/-- Coercivity of the actual weak Poisson form closes the strong operator on
every integer Sobolev level, without assuming regularity of a solution. -/
theorem weightedPoissonHsOperator_bijective_of_coercive
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (k : ℕ)
    (hB : IsCoercive (weightedPoissonForm g (expNegDensity f))) :
    Function.Bijective (weightedPoissonHsOperator g f k) := by
  let e := weightedPoissonHsPrincipalEquiv g f k
  let K := weightedPoissonHsOperator g f k - e.toContinuousLinearMap
  have hK : IsCompactOperator K := weightedPoissonHsOperator_sub_principal_isCompactOperator g f k
  have heq : e.toContinuousLinearMap + K = weightedPoissonHsOperator g f k := by
    dsimp only [K]
    abel
  have hinj : Function.Injective (e.toContinuousLinearMap + K) := by
    rw [heq]
    exact operator_injective g f k hB
  simpa only [heq] using e.bijective_add_of_isCompactOperator K hK hinj

/-- The actual normalized weighted Laplacian has a bounded inverse between
orders `k+2` and `k` whenever its weighted Poincaré inequality holds. -/
def weightedPoissonHsEquiv (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (k : ℕ)
    (hmass : (∫ x, expNegDensity f x ∂riemannianVolumeMeasure I M g) = 1)
    {m C : ℝ} (hm : 0 < m) (hρ : ∀ x, m ≤ expNegDensity f x) (hC : 0 ≤ C)
    (hP : ∀ u : H1Compl g, weightedMean g (expNegDensity f) u = 0 →
      weightedL2Form g (expNegDensity f) u u ≤ C * weightedDirichletForm g (expNegDensity f) u u) :
    TensorHs g 0 0 ((k + 2 : ℕ) : ℝ) ≃L[ℝ] TensorHs g 0 0 (k : ℝ) :=
  ContinuousLinearEquiv.ofBijective (weightedPoissonHsOperator g f k)
    (LinearMap.ker_eq_bot.mpr
      (weightedPoissonHsOperator_bijective_of_coercive g f k
        (weightedPoissonForm_coercive g (expNegDensity f) hmass hm hρ hC hP)).1)
    (LinearMap.range_eq_top.mpr
      (weightedPoissonHsOperator_bijective_of_coercive g f k
        (weightedPoissonForm_coercive g (expNegDensity f) hmass hm hρ hC hP)).2)

/-- The isomorphism is the specified normalized weighted differential operator. -/
theorem weightedPoissonHsEquiv_apply (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (k : ℕ)
    (hmass : (∫ x, expNegDensity f x ∂riemannianVolumeMeasure I M g) = 1)
    {m C : ℝ} (hm : 0 < m) (hρ : ∀ x, m ≤ expNegDensity f x) (hC : 0 ≤ C)
    (hP : ∀ u : H1Compl g, weightedMean g (expNegDensity f) u = 0 →
      weightedL2Form g (expNegDensity f) u u ≤ C * weightedDirichletForm g (expNegDensity f) u u)
    (u : TensorHs g 0 0 ((k + 2 : ℕ) : ℝ)) :
    weightedPoissonHsEquiv g f k hmass hm hρ hC hP u = weightedPoissonHsOperator g f k u := rfl

end RicciFlow.Analysis
