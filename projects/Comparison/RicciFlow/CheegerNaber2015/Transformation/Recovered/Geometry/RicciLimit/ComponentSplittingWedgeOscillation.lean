/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingPowerTolerance
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Comparison.WeightedSingularScaleLimit
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.OriginalWedgeVariationOscillation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform splitting tolerance supplies the actual wedge oscillation inputs. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- One tolerance, chosen before the geometry, gives a positive reference
wedge mean and actual wedge gradient/oscillation decay from splitting
normalizations, native prefix Laplacians and their bounded singular scales.
Neither power growth nor vanishing variation is an input. -/
theorem exists_pos_componentSplitting_wedge_oscillation_tolerance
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
      let w := fun i (ℓ : Fin (k + 1)) (y : M i) =>
        letI : RiemannianBundle (TangentSpace I : M i → Type _) := ⟨(g i).toRiemannianMetric⟩
        letI : NormedSpace ℝ (TangentSpace I y) := inferInstance
        letI : InnerProductSpace ℝ (TangentSpace I y →L[ℝ] ℝ) := inferInstance
        ‖exteriorPower.ιMulti ℝ ℓ.val
          (show Fin ℓ.val → TangentSpace I y →L[ℝ] ℝ from fun b =>
            mfderiv I 𝓘(ℝ, ℝ) (v i (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) b)) y)‖;
      ∀ (δ : ℕ → ℝ), (∀ i, 0 ≤ δ i) → Tendsto δ atTop (𝓝 0) →
      ∀ σ : ∀ i, Fin (k + 1) → SignedMeasure (M i),
      (∀ i ℓ, IsFiniteMeasure (σ i ℓ).variation) →
      (∀ i ℓ, ∀ φ : C^∞⟮I, M i; ℝ⟯, HasCompactSupport (φ : M i → ℝ) →
        tsupport (φ : M i → ℝ) ⊆ riemannianBallOf (g i) (o i) (1 / (2 * scale i)) →
        (∫ y, w i ℓ y * ΔG (g i) φ y ∂riemannianVolumeMeasure I (M i) (g i)) =
          ∫ᵛ y, φ y ∂<•σ i ℓ) →
      (∀ i, variationSingularScale (riemannianBallOf (g i) (o i))
        (fun ℓ => (σ i ℓ).variation)
        (fun ℓ => (riemannianVolumeMeasure I (M i) (g i)).withDensity
          (fun y => ENNReal.ofReal (w i ℓ y))) (δ i) (1 / (2 * scale i)) ≤ 1) →
      let F := fun i (y : M i) =>
        letI : RiemannianBundle (TangentSpace I : M i → Type _) := ⟨(g i).toRiemannianMetric⟩
        letI : NormedSpace ℝ (TangentSpace I y) := inferInstance
        letI : InnerProductSpace ℝ (TangentSpace I y →L[ℝ] ℝ) := inferInstance
        ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I y →L[ℝ] ℝ from
          fun j => mfderiv I 𝓘(ℝ, ℝ) (v i j) y)‖;
      let ν := fun i => (riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) 2];
      (∀ᶠ i in atTop, Integrable (F i) (ν i) ∧
        (∫ y, |F i y - 1| ∂ν i) ≤ 1 / 2 ∧
        0 < (∫ y, F i y ∂ν i) ∧ (∫ y, F i y ∂ν i)⁻¹ ≤ 2) ∧
      ∀ b : ℝ, 0 < b → ∀ R : ℝ, 0 < R →
        Tendsto (fun i => ∫⁻ y, ENNReal.ofReal (normGradSqFun (g i) (F i) y)
          ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R])
          atTop (𝓝 0) ∧
        Tendsto (fun i => ∫⁻ y, ‖F i y - ∫ z, F i z
            ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) b]‖ₑ ^ 2
          ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R])
          atTop (𝓝 0) := by
  let a : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 4
  let θ : ℝ := 1 / (4 * ((k : ℝ) + 1))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθk : θ * (k : ℝ) < 1 := by
    dsimp only [θ]
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨η, hη, hηε, hη1, hpower⟩ :=
    exists_pos_componentSplitting_power_growth_tolerance (I := I) hn ha hk hθ hε
  refine ⟨η, hη, hηε, hη1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg o scale hs hszero hRic v hv hΔ B hB hfamily
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let w := fun i (ℓ : Fin (k + 1)) (y : M i) =>
    letI : RiemannianBundle (TangentSpace I : M i → Type _) := ⟨(g i).toRiemannianMetric⟩
    letI : NormedSpace ℝ (TangentSpace I y) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I y →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ ℓ.val
      (show Fin ℓ.val → TangentSpace I y →L[ℝ] ℝ from fun b =>
        mfderiv I 𝓘(ℝ, ℝ) (v i (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) b)) y)‖
  dsimp only
  intro δ hδ hδzero σ hσfinite hσ hscale
  let F := fun i (y : M i) =>
    letI : RiemannianBundle (TangentSpace I : M i → Type _) := ⟨(g i).toRiemannianMetric⟩
    letI : NormedSpace ℝ (TangentSpace I y) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I y →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I y →L[ℝ] ℝ from
      fun j => mfderiv I 𝓘(ℝ, ℝ) (v i j) y)‖
  let ν := fun i => (riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) 2]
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
  have hp : ∀ᶠ i in atTop, Integrable (F i) (ν i) ∧
      (∫ y, |F i y - 1| ∂ν i) ≤ 1 / 2 ∧
      0 < (∫ y, F i y ∂ν i) ∧ (∫ y, F i y ∂ν i)⁻¹ ≤ 2 ∧
      (∃ y : M i, (scale i)⁻¹ ≤ (riemannianEDistOf (g i) (o i) y).toReal) ∧
      ∀ R ∈ Icc (2 : ℝ) (cap i), ∀ y ∈ riemannianBallOf (g i) (o i) R, ∀ j,
        Real.sqrt ((g i).inner y (gradFun (g i) (v i j) y)
          (gradFun (g i) (v i j) y)) ≤ 2 * R ^ θ := by
    filter_upwards [hcap.eventually (eventually_ge_atTop (2 : ℝ)), hfamily] with i hi hf
    have hRic' : ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (cap i))
        (-a / cap i ^ 2) := by
      have he : -a / cap i ^ 2 = -((Module.finrank ℝ E - 1 : ℕ) : ℝ) * scale i ^ 2 := by
        dsimp only [a, cap]
        field_simp
        ring
      rw [he]
      exact fun y hy z => hRic i y (riemannianBallOf_mono (g i) (o i) (hcapρ i).le hy) z
    obtain ⟨hF, herr, hm, hinv, hy, hgrowth⟩ := hpower (M i) (g i) (hg i) (o i)
      hi (hcapρ i) hRic' (v i) (hv i) (hΔ i) (B i) (hB i) hf
    exact ⟨hF, herr, hm, hinv, hy, fun R hR => (hgrowth R hR).2.2.1⟩
  have hweights : ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ i in atTop, ∀ ℓ, ∀ y ∈ riemannianBallOf (g i) (o i) R, w i ℓ y ≤ C := by
    intro R _
    let T := max (2 : ℝ) R
    let C := max (1 : ℝ) (2 * T ^ θ)
    have hC : 1 ≤ C := le_max_left _ _
    refine ⟨C ^ k, pow_nonneg (by linarith) k, ?_⟩
    filter_upwards [hp, hcap.eventually (eventually_ge_atTop T)] with i hi hT
    rcases hi with ⟨_, _, _, _, _, hgrad⟩
    intro ℓ y hy
    have hyT := riemannianBallOf_mono (g i) (o i) (le_max_right 2 R) hy
    have hbound (j : Fin k) : Real.sqrt ((g i).inner y (gradFun (g i) (v i j) y)
        (gradFun (g i) (v i j) y)) ≤ C :=
      (hgrad T ⟨le_max_left _ _, hT⟩ y hyT j).trans (le_max_right _ _)
    calc
      w i ℓ y ≤ ∏ j : Fin ℓ.val, Real.sqrt ((g i).inner y
          (gradFun (g i) (v i (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) j)) y)
          (gradFun (g i) (v i (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) j)) y)) :=
        norm_exterior_mfderiv_le_prod_sqrt_inner_gradFun (g i)
          (fun j : Fin ℓ.val => v i (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) j)) y
      _ ≤ ∏ _ : Fin ℓ.val, C := Finset.prod_le_prod₀
        (fun _ _ => Real.sqrt_nonneg _) (fun j _ => hbound _)
      _ = C ^ ℓ.val := by simp
      _ ≤ C ^ k := pow_le_pow_right₀ hC (Nat.le_of_lt_succ ℓ.isLt)
  have hRicFixed : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
    intro R _
    filter_upwards [hcap.eventually (eventually_ge_atTop R),
      hszero.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with i hR hi
    intro y hy z
    have hcoeff : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2)) ≤
        -((Module.finrank ℝ E - 1 : ℕ) : ℝ) * scale i ^ 2 := by
      have hs2 : scale i ^ 2 ≤ 1 := by nlinarith [hs i]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E - 1)]
    exact (mul_le_mul_of_nonneg_right hcoeff (metric_inner_self_nonneg (g i) y z)).trans
      (hRic i y (riemannianBallOf_mono (g i) (o i) (hR.trans (hcapρ i).le) hy) z)
  have hvar := tendsto_normalized_ball_measure_zero_of_weighted_singularScale_bound
    M g hg o (by norm_num : (0 : ℝ) ≤ 1) hRicFixed w δ cap hδ hδzero hcap 1
    hweights (fun i ℓ => (σ i ℓ).variation) (Eventually.of_forall hscale)
  let G (R : ℝ) := 2 * (max 2 (8 * R)) ^ θ
  have hG (R : ℝ) (_ : 0 < R) : 0 ≤ G R :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _)
  have hsub : Tendsto (fun R => G R ^ k / R) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - θ * (k : ℝ))).const_mul
      ((2 : ℝ) ^ k * (8 : ℝ) ^ (θ * (k : ℝ)))
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hRpos : 0 < R := by linarith
    have hm : max (2 : ℝ) (8 * R) = 8 * R := max_eq_right (by linarith)
    change (2 : ℝ) ^ k * (8 : ℝ) ^ (θ * (k : ℝ)) * R ^ (-(1 - θ * (k : ℝ))) =
      (2 * (max 2 (8 * R)) ^ θ) ^ k / R
    rw [hm, mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 8 * R),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hRpos.le]
    rw [show -(1 - θ * (k : ℝ)) = θ * (k : ℝ) - 1 by ring1,
      Real.rpow_sub_one hRpos.ne']
    ring1
  have hgeom : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      (∃ y : M i, 8 * R ≤ (riemannianEDistOf (g i) (o i) y).toReal) ∧
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (36 * R))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(scale i ^ 2))) ∧
      (∀ j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (v i j)
        (riemannianBallOf (g i) (o i) (32 * R))) ∧
      ∀ y ∈ riemannianBallOf (g i) (o i) (8 * R), ∀ j,
        Real.sqrt ((g i).inner y (gradFun (g i) (v i j) y)
          (gradFun (g i) (v i j) y)) ≤ G R := by
    intro R hR
    filter_upwards [hp, hcap.eventually (eventually_ge_atTop (max 2 (36 * R)))]
      with i hi hlarge
    rcases hi with ⟨_, _, _, _, ⟨y, hy⟩, hgrad⟩
    have h36 : 36 * R ≤ cap i := (le_max_right _ _).trans hlarge
    have h8 : 8 * R ≤ cap i := (by linarith : 8 * R ≤ 36 * R).trans h36
    have h32 : 32 * R ≤ cap i := (by linarith : 32 * R ≤ 36 * R).trans h36
    refine ⟨⟨y, (h8.trans (hcapρ i).le).trans hy⟩, ?_, ?_, ?_⟩
    · have he : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(scale i ^ 2)) =
          -((Module.finrank ℝ E - 1 : ℕ) : ℝ) * scale i ^ 2 := by ring
      rw [he]
      exact fun z hz t => hRic i z
        (riemannianBallOf_mono (g i) (o i) (h36.trans (hcapρ i).le) hz) t
    · intro j
      exact (hv i j).mono (riemannianBallOf_mono (g i) (o i) (h32.trans (hcapρ i).le))
    · intro z hz j
      exact hgrad (max 2 (8 * R)) ⟨le_max_left _ _,
        max_le (le_max_left _ _ |>.trans hlarge) h8⟩ z
        (riemannianBallOf_mono (g i) (o i) (le_max_right _ _) hz) j
  constructor
  · exact hp.mono fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1⟩
  · apply tendsto_original_wedge_gradient_and_reference_mean_error_zero M g hg o hn
      scale (fun i => (hs i).le) hszero k G hG hsub v hgeom
      (fun _ i => σ i (Fin.last k)) (fun _ i => hσfinite i (Fin.last k))
    · intro R _
      filter_upwards [hcap.eventually (eventually_ge_atTop (4 * R))] with i hi
      intro φ hc hb
      have hh := hσ i (Fin.last k) φ hc
        (hb.trans (riemannianBallOf_mono (g i) (o i) hi))
      simpa only [w] using! hh
    · intro R hR
      exact hvar (4 * R) (by positivity) (Fin.last k)
end DifferentialGeometry
