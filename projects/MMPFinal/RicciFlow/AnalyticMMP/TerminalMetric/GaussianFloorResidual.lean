/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.AffineResidualBudget
import RicciFlow.Analysis.Order.EventualRatio
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianResidualLimit
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianInitialMass
import RicciFlow.Geometry.Operator.AffineContinuityResidual

/-!
# Actual positive-floor residual on calibrated Gaussian sources

The profile residual vanishes, while a positive floor adds the actual
weighted divergence. Its L1 domain and eventual budget pass through the
same initial mass normalization as the terminal action. A separate energy
estimate can produce the explicitly retained divergence budget.
-/

noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace AnalyticMMP.TerminalMetric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
/-- The actual positive-floor residual has a vanishing profile part and controlled floor part. -/
theorem eventually_gaussian_floor_residual_le
    {J : Type*} {l : Filter J}
    (g : J → SmoothRiemannianMetric I M) (m : J → M → ℝ)
    (v : J → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X Y : J → C^∞⟮I, M; ℝ⟯)
    (μ : J → Measure M) [∀ i, IsProbabilityMeasure (μ i)]
    (hlaw : Tendsto (β := ProbabilityMeasure (ℝ × ℝ))
      (fun i => (⟨(μ i).map (fun x => (X i x, Y i x)), inferInstance⟩ :
        ProbabilityMeasure (ℝ × ℝ))) l
      (𝓝 (⟨volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z)),
        isProbabilityMeasure_gaussianPlaneDensity⟩ : ProbabilityMeasure (ℝ × ℝ))))
    (τ : Measure ℝ) [IsFiniteMeasure τ]
    {K : Set ℝ} (hK : IsCompact K) (hτ : ∀ᵐ s ∂τ, s ∈ K)
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    (he₁ : ∀ i, MemLp (fun x => mvfderiv I (X i) x (v i x) - 1) 2 (μ i))
    (he₂ : ∀ i, MemLp (fun x => mvfderiv I (Y i) x (v i x)) 2 (μ i))
    (he₃ : ∀ i, MemLp
      (fun x => weightedDivergence (g i) (m i) (v i) x + X i x / 2) 2 (μ i))
    (hE : Tendsto (fun i => (∫ x, (mvfderiv I (X i) x (v i x) - 1) ^ 2 ∂μ i) +
      (∫ x, (mvfderiv I (Y i) x (v i x)) ^ 2 ∂μ i) +
      (∫ x, (weightedDivergence (g i) (m i) (v i) x + X i x / 2) ^ 2 ∂μ i)) l (𝓝 0))
    (hd : ∀ i, Integrable (weightedDivergence (g i) (m i) (v i)) (μ i))
    {D₀ ε : ℝ} (hD₀ : 0 ≤ D₀) (hε : 0 < ε)
    (hD : ∀ δ > 0, ∀ᶠ i in l,
      (∫ x, |weightedDivergence (g i) (m i) (v i) x| ∂μ i) ≤ D₀ + δ)
    (han : ∀ x, 0 ≤ a x) (hbn : ∀ x, 0 ≤ b x)
    (ha1 : (∫ x, a x) = 1) (hb1 : (∫ x, b x) = 1) :
    let q := fun i => initiallyNormalizedFloorDensity (μ i)
      (fun s x => gaussianPlaneProfile a b s (X i x, Y i x)) ε
    (∀ i, Integrable
      (fun p : ℝ × M => continuityResidual (g i) (m i) (v i) (q i) p.1 p.2)
      (τ.prod (μ i))) ∧
    ∀ δ > 0, ∀ᶠ i in l, (∫ p : ℝ × M,
      |continuityResidual (g i) (m i) (v i) (q i) p.1 p.2| ∂τ.prod (μ i)) ≤
        ε * τ.real Set.univ * D₀ / (1 + ε) + δ := by
  let w := fun i s x => gaussianPlaneProfile a b s (X i x, Y i x)
  let q := fun i => initiallyNormalizedFloorDensity (μ i) (w i) ε
  let c := fun i => (∫ x, w i 0 x ∂μ i) + ε
  let r := fun i (p : ℝ × M) => continuityResidual (g i) (m i) (v i) (w i) p.1 p.2
  let d := fun i x => weightedDivergence (g i) (m i) (v i) x
  let R := fun i => ∫ p : ℝ × M, |r i p| ∂τ.prod (μ i)
  let D := fun i => ∫ x, |d i x| ∂μ i
  let k := ε * τ.real Set.univ
  have hk : 0 ≤ k := mul_nonneg hε.le (by positivity)
  have hkp : 0 < 1 + k := add_pos_of_pos_of_nonneg zero_lt_one hk
  have hres := tendsto_gaussian_profile_residual_zero
    g m v X Y μ τ hK hτ ha hb hca hcb he₁ he₂ he₃ hE
  have hc (i : J) : 0 < c i :=
    add_pos_of_nonneg_of_pos
      (integral_nonneg fun x => gaussianPlaneProfile_nonneg han hbn 0 (X i x, Y i x)) hε
  have hw (i : J) := contMDiff_gaussianPlaneProfile_comp ha hb
    ((X i).contMDiff.prodMk_space (Y i).contMDiff)
  have hqeq (i : J) (p : ℝ × M) :
      continuityResidual (g i) (m i) (v i) (q i) p.1 p.2 =
        (r i p + ε * d i p.2) / c i :=
    continuityResidual_add_div_const (g i) (m i) (v i) (hw i) ε (c i) p.1 p.2
  have hbd (i : J) : (∫ p : ℝ × M, |d i p.2| ∂τ.prod (μ i)) =
      τ.real Set.univ * D i := by
    rw [integral_prod _ ((hd i).comp_snd τ).abs]
    dsimp only
    rw [integral_const, smul_eq_mul]
  have hi (i : J) := integrable_affine_residual_and_integral_abs_le
    (hres.1 i).1 ((hd i).comp_snd τ) hε.le (hc i)
  have hint (i : J) : Integrable
      (fun p : ℝ × M => continuityResidual (g i) (m i) (v i) (q i) p.1 p.2)
      (τ.prod (μ i)) := by
    simp_rw [hqeq]
    exact (hi i).1
  have hbound (i : J) : (∫ p : ℝ × M,
      |continuityResidual (g i) (m i) (v i) (q i) p.1 p.2| ∂τ.prod (μ i)) ≤
        (R i + k * D i) / c i := by
    simp_rw [hqeq]
    have h := (hi i).2
    rw [hbd] at h
    simpa only [R, k, mul_assoc] using h
  have hc0 : Tendsto c l (𝓝 (1 + ε)) :=
    (tendsto_gaussian_profile_mass_one
      (fun i => (X i).contMDiff.continuous.measurable.prodMk
        (Y i).contMDiff.continuous.measurable) hlaw ha hb hca hcb han hbn ha1 hb1 0).add_const ε
  have hn : ∀ δ > 0, ∀ᶠ i in l, R i + k * D i ≤ k * D₀ + δ := by
    intro δ hδ
    have hδp : 0 < δ / (1 + k) := div_pos hδ hkp
    have hR := hres.2.eventually_le_const hδp
    filter_upwards [hR, hD (δ / (1 + k)) hδp] with i hRi hDi
    have hDmul := mul_le_mul_of_nonneg_left hDi hk
    have hid := div_mul_cancel₀ δ (ne_of_gt hkp)
    change R i ≤ δ / (1 + k) at hRi
    change k * D i ≤ k * (D₀ + δ / (1 + k)) at hDmul
    nlinarith only [hRi, hDmul, hid]
  have ht := Filter.eventually_div_le_of_eventual_upper_bound
    (mul_nonneg hk hD₀) (add_pos zero_lt_one hε) hc0 hn
  refine ⟨hint, ?_⟩
  intro δ hδ
  filter_upwards [ht δ hδ] with i hi
  exact (hbound i).trans hi
end AnalyticMMP.TerminalMetric

