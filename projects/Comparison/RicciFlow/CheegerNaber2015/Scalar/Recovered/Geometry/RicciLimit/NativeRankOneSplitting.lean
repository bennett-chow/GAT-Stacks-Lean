/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingWedgeOscillation
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.ReferenceNormalizedSplitting
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExteriorDegreeOne

/-! Native scalar blowup data produce actual positive normalizations at every fixed radius. -/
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

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A single tolerance, chosen before the original scalar blowup geometry,
yields positive normalization by the actual reference gradient-length mean.
Native measures and bounded singular scales suffice; local oscillation and
Hessian decay are derived, and splitting holds at every fixed radius and tolerance. -/
theorem exists_pos_native_scalar_splitting_tolerance
    (hn : 2 ≤ Module.finrank ℝ E) {ε : ℝ} (hε : 0 < ε) :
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
      ∀ v : ∀ i, Fin 1 → M i → ℝ,
      (∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (v i j)
        (riemannianBallOf (g i) (o i) (scale i)⁻¹)) →
      (∀ i j y, y ∈ riemannianBallOf (g i) (o i) (scale i)⁻¹ →
        laplacian (LeviCivita (g i)) (g i) (v i j) y = 0) →
      ∀ B : ℕ → ℝ → Matrix (Fin 1) (Fin 1) ℝ, (∀ i, B i 2 = 1) →
      (∀ᶠ i in atTop, ∀ R ∈ Icc (2 : ℝ) (1 / (2 * scale i)),
        (B i R).IsLowerTriangular ∧ (∀ j, 0 < B i R j j) ∧
        IsComponentSplittingOnBall (g i) (fun j y => ∑ b, B i R j b * v i b y)
          (o i) R η) →
      letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
      let w := fun i (ℓ : Fin (1 + 1)) (y : M i) =>
        letI : RiemannianBundle (TangentSpace I : M i → Type _) := ⟨(g i).toRiemannianMetric⟩
        letI : NormedSpace ℝ (TangentSpace I y) := inferInstance
        letI : InnerProductSpace ℝ (TangentSpace I y →L[ℝ] ℝ) := inferInstance
        ‖exteriorPower.ιMulti ℝ ℓ.val
          (show Fin ℓ.val → TangentSpace I y →L[ℝ] ℝ from fun b =>
            mfderiv I 𝓘(ℝ, ℝ) (v i (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) b)) y)‖;
      ∀ (δ : ℕ → ℝ), (∀ i, 0 ≤ δ i) → Tendsto δ atTop (𝓝 0) →
      ∀ σ : ∀ i, Fin (1 + 1) → SignedMeasure (M i),
      (∀ i ℓ, IsFiniteMeasure (σ i ℓ).variation) →
      (∀ i ℓ, ∀ φ : C^∞⟮I, M i; ℝ⟯, HasCompactSupport (φ : M i → ℝ) →
        tsupport (φ : M i → ℝ) ⊆ riemannianBallOf (g i) (o i) (1 / (2 * scale i)) →
        (∫ y, w i ℓ y * ΔG (g i) φ y ∂riemannianVolumeMeasure I (M i) (g i)) =
          ∫ᵛ y, φ y ∂<•σ i ℓ) →
      (∀ i, variationSingularScale (riemannianBallOf (g i) (o i))
        (fun ℓ => (σ i ℓ).variation)
        (fun ℓ => (riemannianVolumeMeasure I (M i) (g i)).withDensity
          (fun y => ENNReal.ofReal (w i ℓ y))) (δ i) (1 / (2 * scale i)) ≤ 1) →
      let F := fun i y => Real.sqrt (normGradSqFun (g i) (v i 0) y)
      let ν := fun i => (riemannianVolumeMeasure I (M i) (g i))[|
        riemannianBallOf (g i) (o i) 2]
      let m := fun i => ∫ y, F i y ∂ν i
      (∀ᶠ i in atTop, 0 < m i ∧ 0 < (m i)⁻¹ ∧ (m i)⁻¹ ≤ 2) ∧
      ∀ R : ℝ, 0 < R → ∀ ξ : ℝ, 0 < ξ → ∀ᶠ i in atTop,
        IsComponentSplittingOnBall (g i)
          (fun (_ : Fin 1) y => (m i)⁻¹ * v i 0 y) (o i) R ξ := by
  let a : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 4
  have ha : 0 ≤ a := by dsimp [a]; positivity
  obtain ⟨ηp, hηp, hηpε, _, hpower⟩ :=
    exists_pos_componentSplitting_power_growth_tolerance (I := I) hn ha
      (k := 1) (by norm_num) (θ := 1) (by norm_num) hε
  obtain ⟨η, hη, hηηp, hη1, hwedge⟩ :=
    exists_pos_componentSplitting_wedge_oscillation_tolerance (I := I) hn
      (k := 1) (by norm_num) hηp
  refine ⟨η, hη, hηηp.trans hηpε, hη1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg o scale hs hszero hRic v hv hΔ B hB hfamily
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro δ hδ hδzero σ hσfinite hσ hscale
  have hw := hwedge M g hg o scale hs hszero hRic v hv hΔ B hB hfamily
    δ hδ hδzero σ hσfinite hσ hscale
  simp_rw [norm_exterior_mfderiv_degree_one_eq_gradient_length] at hw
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
  let κ := fun i => ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * scale i ^ 2
  have hκ : ∀ i, 0 ≤ κ i := by intro i; dsimp [κ]; positivity
  have hκzero : Tendsto κ atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
      (hszero.pow 2).const_mul (((Module.finrank ℝ E - 1 : ℕ) : ℝ))
  have hgeom (R : ℝ) (_ : 0 < R) : ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R) (-κ i) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (v i 0) (riemannianBallOf (g i) (o i) R) ∧
      ∀ y, y ∈ riemannianBallOf (g i) (o i) R →
        laplacian (LeviCivita (g i)) (g i) (v i 0) y = 0 := by
    filter_upwards [hcap.eventually (eventually_ge_atTop R)] with i hi
    have hsub := riemannianBallOf_mono (g i) (o i) (hi.trans (hcapρ i).le)
    refine ⟨?_, (hv i 0).mono hsub, fun y hy => hΔ i 0 y (hsub hy)⟩
    intro y hy z
    have he : -κ i = -((Module.finrank ℝ E - 1 : ℕ) : ℝ) * scale i ^ 2 := by
      dsimp only [κ]
      ring
    rw [he]
    exact hRic i y (hsub hy) z
  have hbound (R : ℝ) (_ : 0 < R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      ∀ y, y ∈ riemannianBallOf (g i) (o i) R →
        Real.sqrt (normGradSqFun (g i) (v i 0) y) ≤ C := by
    let T := max (2 : ℝ) R
    refine ⟨2 * T ^ (1 : ℝ), by dsimp [T]; positivity, ?_⟩
    filter_upwards [hcap.eventually (eventually_ge_atTop T), hfamily] with i hi hf
    have hRic' : ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (cap i))
        (-a / cap i ^ 2) := by
      have he : -a / cap i ^ 2 = -((Module.finrank ℝ E - 1 : ℕ) : ℝ) * scale i ^ 2 := by
        dsimp only [a, cap]
        field_simp
        ring
      rw [he]
      exact fun y hy z => hRic i y
        (riemannianBallOf_mono (g i) (o i) (hcapρ i).le hy) z
    have hf' : ∀ r ∈ Icc (2 : ℝ) (cap i), (B i r).IsLowerTriangular ∧
        (∀ j, 0 < B i r j j) ∧ IsComponentSplittingOnBall (g i)
          (fun j y => ∑ b, B i r j b * v i b y) (o i) r ηp := fun r hr =>
      ⟨(hf r hr).1, (hf r hr).2.1, ((hf r hr).2.2).mono hηηp⟩
    obtain ⟨_, _, _, _, _, hgrowth⟩ := hpower (M i) (g i) (hg i) (o i)
      ((le_max_left _ _).trans hi) (hcapρ i) hRic' (v i) (hv i) (hΔ i) (B i) (hB i) hf'
    intro y hy
    exact (hgrowth T ⟨le_max_left _ _, hi⟩).2.2.1 y
      (riemannianBallOf_mono (g i) (o i) (le_max_right _ _) hy) 0
  have hh := eventually_componentSplitting_after_inverse_gradient_mean
    M g hg o hn κ hκ hκzero (fun i => v i 0)
    (b := 2) (δ := 1 / 2) (by norm_num) (by norm_num) hgeom hbound
    (hw.1.mono fun i hi => ⟨hi.1, hi.2.1⟩)
    (fun R hR => (hw.2 2 (by norm_num) R hR).2)
  refine ⟨?_, hh.2⟩
  filter_upwards [hh.1] with i hi
  exact ⟨hi.1, hi.2.1, by
    simpa only [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] using hi.2.2.1⟩
end DifferentialGeometry
