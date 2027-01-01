/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingGrowth
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingExterior
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingWedgeMean

/-! One geometric tolerance gives any prescribed positive power growth. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Matrix Finset
open scoped Manifold ContDiff ENNReal ProbabilityTheory Matrix.Norms.Operator
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian.VolumeComparison
open Integral.Measure Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Before choosing the manifold or the normalization family, one can choose
a positive splitting tolerance giving any prescribed positive power envelope,
a positive actual first wedge mean with inverse at most two, and a point
outside the original harmonicity buffer. -/
theorem exists_pos_componentSplitting_power_growth_tolerance
    (hn : 2 ≤ Module.finrank ℝ E) {a : ℝ} (ha : 0 ≤ a)
    {k : ℕ} (hk : 0 < k) {θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ η ≤ 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric I M), RiemannianMetricComplete g →
      ∀ (p : M) {R₀ ρ : ℝ}, 2 ≤ R₀ → R₀ < ρ →
      ricciBoundedBelowOn g (riemannianBallOf g p R₀) (-a / R₀ ^ 2) →
      ∀ u : Fin k → M → ℝ,
      (∀ j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u j) (riemannianBallOf g p ρ)) →
      (∀ j, ∀ x ∈ riemannianBallOf g p ρ, laplacian (LeviCivita g) g (u j) x = 0) →
      ∀ A : ℝ → Matrix (Fin k) (Fin k) ℝ, A 2 = 1 →
      (∀ r ∈ Icc (2 : ℝ) R₀, (A r).IsLowerTriangular ∧ (∀ j, 0 < A r j j) ∧
        IsComponentSplittingOnBall g (fun j y => ∑ b, A r j b * u b y) p r η) →
      letI : MeasurableSpace M := borel M
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      let ν := (riemannianVolumeMeasure I M g)[|riemannianBallOf g p 2]
      let F := fun x : M =>
        letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
        letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
        ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
          fun j => mfderiv I 𝓘(ℝ, ℝ) (u j) x)‖
      Integrable F ν ∧ (∫ x, |F x - 1| ∂ν) ≤ 1 / 2 ∧
      0 < (∫ x, F x ∂ν) ∧ (∫ x, F x ∂ν)⁻¹ ≤ 2 ∧
      (∃ y : M, ρ ≤ (riemannianEDistOf g p y).toReal) ∧
      ∀ r ∈ Icc (2 : ℝ) R₀,
        ‖A r‖ ≤ r ^ θ ∧ ‖(A r)⁻¹‖ ≤ r ^ θ ∧
        (∀ x ∈ riemannianBallOf g p r, ∀ j,
          Real.sqrt (g.inner x (gradFun g (u j) x) (gradFun g (u j) x)) ≤ 2 * r ^ θ) ∧
        (∀ x ∈ riemannianBallOf g p r, F x ≤ 2 * r ^ θ) ∧
        (∀ j, r ^ 2 * (∫ x, normSq0S g x 2 (hessTensorAt g (u j) x)
          ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) ≤ r ^ θ) := by
  let D := doublingConstant (Module.finrank ℝ E) a
  have hD : 0 < D := doublingConstant_pos _ _ hn ha
  let α := 8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k) *
    D / Real.log 2
  let C := 1 + (2 : ℝ) ^ k + (k : ℝ) + ((k : ℝ) + 2) * α
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C, α]; positivity
  obtain ⟨W, hW, hwedge⟩ := exists_pos_componentSplitting_wedge_error_bound (I := I) k
  let η := min ε (min 1 (min (1 / (2 * ((k : ℝ) * D + 1)))
    (min (1 / C) (min (θ / C) (1 / (2 * W))))))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηε : η ≤ ε := min_le_left _ _
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrest : η ≤ min (1 / (2 * ((k : ℝ) * D + 1)))
      (min (1 / C) (min (θ / C) (1 / (2 * W)))) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hηD : η ≤ 1 / (2 * ((k : ℝ) * D + 1)) := hrest.trans (min_le_left _ _)
  have hηC : η ≤ 1 / C := (hrest.trans (min_le_right _ _)).trans (min_le_left _ _)
  have htail : η ≤ min (θ / C) (1 / (2 * W)) :=
    (hrest.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hCη : C * η ≤ 1 := by nlinarith [(le_div_iff₀ hC).mp hηC]
  have hCθ : C * η ≤ θ := by
    nlinarith [(le_div_iff₀ hC).mp (htail.trans (min_le_left _ _))]
  have hWη : W * η ≤ 1 / 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * W by positivity)).mp
      (htail.trans (min_le_right _ _))
    nlinarith
  have hsmall : (k : ℝ) * (D * η) ≤ 1 / 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * ((k : ℝ) * D + 1) by positivity)).mp hηD
    nlinarith
  refine ⟨η, hη, hηε, hη1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p R₀ ρ hR hρ hRic u hu hhu A hA hfamily
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have href : IsComponentSplittingOnBall g u p 2 η := by
    have hh := (hfamily 2 ⟨le_rfl, hR⟩).2.2
    have he : (fun j y => ∑ b, A 2 j b * u b y) = u := by
      funext j y
      rw [hA]
      simp [Matrix.one_apply]
    rwa [he] at hh
  let : IsProbabilityMeasure (riemannianVolumeMeasure I M g)[|riemannianBallOf g p 2] :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite href.mass_ne_zero href.mass_ne_top
  obtain ⟨hF, hFerr⟩ := hwedge M g u p href hη1
  have hmean := positive_inverse_integral_bounds_of_unit_error hF
    (show (1 / 2 : ℝ) < 1 by norm_num) (hFerr.trans hWη)
  dsimp only
  refine ⟨hF, hFerr.trans hWη, hmean.1, ?_, ?_, ?_⟩
  · convert hmean.2.2.1 using 1
    norm_num
  · exact href.exists_exterior_point_of_harmonic_extension hg hη1 ⟨0, hk⟩
      (by linarith) (hu _) (hhu _)
  · intro r hr
    have hb := componentSplitting_normalization_growth g hg p hn ha hρ hRic u hu
      hη1 hsmall A hA hfamily hr
    have hp : r ^ (C * η) ≤ r ^ θ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [hr.1]) hCθ
    have hpow : 0 ≤ r ^ (C * η) := Real.rpow_nonneg (by linarith [hr.1]) _
    have hbound : (1 + C * η) * r ^ (C * η) ≤ 2 * r ^ θ := by
      exact (mul_le_mul_of_nonneg_right (by linarith) hpow).trans
        (mul_le_mul_of_nonneg_left hp (by norm_num))
    have hHess : C * η * r ^ (C * η) ≤ r ^ θ := by
      exact (mul_le_mul_of_nonneg_right hCη hpow).trans (by simpa using hp)
    refine ⟨hb.2.1.trans hp, hb.2.2.1.trans hp, ?_, ?_, ?_⟩
    · intro x hx j
      exact (hb.2.2.2.1 x hx j).trans hbound
    · intro x hx
      exact (hb.2.2.2.2.1 x hx).trans hbound
    · intro j
      exact (hb.2.2.2.2.2 j).trans hHess
end DifferentialGeometry
