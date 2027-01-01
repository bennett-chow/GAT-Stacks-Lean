/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingPowerTolerance
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.PowerMixedHarmonicConstancy

/-! Actual splitting transformations give mixed constancy on the original manifolds. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ProbabilityTheory ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

/-- One tolerance, chosen before the expanding original geometry, makes mixed
gradient inner products constant on every fixed ball, provided the first
coordinate's energy tends to a positive constant. The reference constants are
the actual unit-ball means and need not converge. Power growth, exterior points
and mixed gradient decay are derived rather than assumed. -/
theorem exists_pos_componentSplitting_mixed_constancy_tolerance
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℕ} (hk : 0 < k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ η ≤ 1 ∧
    ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
      [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
      [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
      [∀ i, ConnectedSpace (M i)]
      (g : ∀ i, SmoothRiemannianMetric I (M i))
      (_ : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
      (scale : ℕ → ℝ) (_ : ∀ i, 0 < scale i), Tendsto scale atTop (𝓝 0) →
      (∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (scale i)⁻¹)
        (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) * scale i ^ 2)) →
      ∀ v : ∀ i, Fin k → M i → ℝ,
      (∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (v i j)
        (riemannianBallOf (g i) (o i) (scale i)⁻¹)) →
      (∀ i j y, y ∈ riemannianBallOf (g i) (o i) (scale i)⁻¹ →
        laplacian (LeviCivita (g i)) (g i) (v i j) y = 0) →
      ∀ B : ℕ → ℝ → Matrix (Fin k) (Fin k) ℝ, (∀ i, B i 2 = 1) →
      (∀ᶠ i in atTop, ∀ R ∈ Icc (2 : ℝ) (1 / (2 * scale i)),
        (B i R).IsLowerTriangular ∧ (∀ j, 0 < B i R j j) ∧
        IsComponentSplittingOnBall (g i) (fun j y => ∑ b, B i R j b * v i b y)
          (o i) R η) →
      letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
      ∀ a b : Fin k, ∀ c : ℝ, 0 < c →
      (∀ R : ℝ, 0 < R → Tendsto (fun i => ∫⁻ y, ENNReal.ofReal
        |normGradSqFun (g i) (v i a) y - c|
          ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R])
        atTop (𝓝 0)) →
      let w := fun i y => (g i).inner y
        (gradFun (g i) (v i a) y) (gradFun (g i) (v i b) y)
      ∀ R : ℝ, 0 < R →
        Tendsto (fun i => ∫⁻ y, ENNReal.ofReal (normGradSqFun (g i) (w i) y)
          ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R])
          atTop (𝓝 0) ∧
        Tendsto (fun i => ∫⁻ y, ‖w i y - ∫ z, w i z
            ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) 1]‖ₑ ^ 2
          ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R])
          atTop (𝓝 0) := by
  let A : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 4
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨η, hη, hηε, hη1, hpower⟩ :=
    exists_pos_componentSplitting_power_growth_tolerance (I := I) hn hA hk
      (θ := 1 / 4) (by norm_num) hε
  refine ⟨η, hη, hηε, hη1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg o scale hs hszero hRic v hv hΔ B hB hfamily
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro a b c hc henergy
  let cap := fun i => 1 / (2 * scale i)
  have hdouble : Tendsto (fun i => 2 * scale i) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun i => by
      exact mul_pos (by norm_num) (hs i)⟩
    simpa only [mul_zero] using tendsto_const_nhds.mul hszero
  have hcap : Tendsto cap atTop atTop := by
    simpa only [cap, Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp hdouble
  have hcapρ (i : ℕ) : cap i < (scale i)⁻¹ := by
    have he : cap i = (scale i)⁻¹ / 2 := by dsimp [cap]; field_simp
    rw [he]
    linarith [inv_pos.mpr (hs i)]
  have hbound (R : ℝ) : ∀ᶠ i in atTop, ∀ y,
      y ∈ riemannianBallOf (g i) (o i) (8 * R) → ∀ j : Fin k,
      Real.sqrt (normGradSqFun (g i) (v i j) y) ≤
        2 * (max 2 (8 * R)) ^ (1 / 4 : ℝ) := by
    let T := max (2 : ℝ) (8 * R)
    filter_upwards [hcap.eventually (eventually_ge_atTop T), hfamily] with i hi hf
    have hRic' : ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (cap i))
        (-A / cap i ^ 2) := by
      have he : -A / cap i ^ 2 = -((Module.finrank ℝ E - 1 : ℕ) : ℝ) * scale i ^ 2 := by
        dsimp only [A, cap]
        field_simp
        ring
      rw [he]
      exact fun y hy z => hRic i y
        (riemannianBallOf_mono (g i) (o i) (hcapρ i).le hy) z
    obtain ⟨_, _, _, _, _, hgrowth⟩ := hpower (M i) (g i) (hg i) (o i)
      ((le_max_left _ _).trans hi) (hcapρ i) hRic' (v i) (hv i) (hΔ i) (B i) (hB i) hf
    intro y hy j
    exact (hgrowth T ⟨le_max_left _ _, hi⟩).2.2.1 y
      (riemannianBallOf_mono (g i) (o i) (le_max_right _ _) hy) j
  apply tendsto_mixed_gram_error_about_unit_mean_zero_of_power_gradient_growth
    M g hg o hn scale (fun i => (hs i).le) hszero 2 (1 / 4) (by norm_num)
    (by norm_num) (fun i => v i a) (fun i => v i b) c hc ?_ henergy
  intro R hR
  filter_upwards [hcap.eventually (eventually_ge_atTop (36 * R)), hbound R] with i hi hb
  have hsub36 := riemannianBallOf_mono (g i) (o i) (hi.trans (hcapρ i).le)
  have hsub8 := riemannianBallOf_mono (g i) (o i)
    ((show 8 * R ≤ 36 * R by linarith).trans (hi.trans (hcapρ i).le))
  refine ⟨?_, (hv i a).mono hsub8, (hv i b).mono hsub8,
    fun y hy => hΔ i a y (hsub8 hy), fun y hy => hΔ i b y (hsub8 hy),
    fun y hy => hb y hy a, fun y hy => hb y hy b⟩
  intro y hy z
  have he : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(scale i ^ 2)) =
      -((Module.finrank ℝ E - 1 : ℕ) : ℝ) * scale i ^ 2 := by ring
  rw [he]
  exact hRic i y (hsub36 hy) z
end DifferentialGeometry
