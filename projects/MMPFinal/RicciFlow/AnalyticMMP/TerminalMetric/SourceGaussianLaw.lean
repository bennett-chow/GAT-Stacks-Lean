/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.GaussianCapacityLaw
import RicciFlow.Geometry.Measure.TwoFieldCalibrationL1
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianPlaneLaw

/-!
# Gaussian coordinate laws from two actual calibration fields

Two finite first moments, bounded smooth fields and five integrable errors
vanishing in L1 suffice, under the actual weighted capacity hypotheses.
The proof constructs the paired coordinate map and frequency fields, proves
all required integrability and bounds, and identifies the explicit plane
Gaussian limit. Singular-flow producers of these inputs are not assumed
proved by this conditional source theorem.
-/

noncomputable section
open Bundle MeasureTheory Filter WithLp
open scoped Manifold ContDiff Topology RealInnerProductSpace
namespace AnalyticMMP.TerminalMetric
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Two smooth calibrations with five vanishing L1 errors give the explicit Gaussian plane law. -/
theorem tendsto_pair_gaussian_of_two_field_calibration
    (g : ℕ → SmoothRiemannianMetric I M) (m : ℕ → M → ℝ)
    (hm : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (m i)) (hmpos : ∀ i x, 0 < m i x)
    (μ : ℕ → Measure M) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, μ i = (riemannianVolumeMeasure I M (g i)).withDensity
      (fun x => ENNReal.ofReal (m i x)))
    (X Y : ℕ → C^∞⟮I, M; ℝ⟯)
    (B K : ℕ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (χ : ℕ → ℕ → C^∞⟮I, M; ℝ⟯)
    (hχc : ∀ i j, HasCompactSupport (χ i j : M → ℝ))
    (hχ0 : ∀ i j x, 0 ≤ χ i j x) (hχ1 : ∀ i j x, χ i j x ≤ 1)
    (hlim : ∀ i, ∀ᵐ x ∂μ i, Tendsto (fun j => χ i j x) atTop (𝓝 1))
    (he : ∀ i j, Integrable (fun x =>
      (g i).inner x (gradientFun (g i) (χ i j) x) (gradientFun (g i) (χ i j) x)) (μ i))
    (he0 : ∀ i, Tendsto (fun j => ∫ x,
      (g i).inner x (gradientFun (g i) (χ i j) x) (gradientFun (g i) (χ i j) x) ∂μ i)
      atTop (𝓝 0))
    (hBbound : ∀ i, ∃ C : ℝ, ∀ x, (g i).inner x (B i x) (B i x) ≤ C ^ 2)
    (hKbound : ∀ i, ∃ C : ℝ, ∀ x, (g i).inner x (K i x) (K i x) ≤ C ^ 2)
    (hX : ∀ i, Integrable (X i : M → ℝ) (μ i))
    (hY : ∀ i, Integrable (Y i : M → ℝ) (μ i))
    (hsB : ∀ i, Integrable (fun x =>
      weightedDivergence (g i) (m i) (B i) x + X i x / 2) (μ i))
    (hsK : ∀ i, Integrable (fun x =>
      weightedDivergence (g i) (m i) (K i) x + Y i x / 2) (μ i))
    (hsB0 : Tendsto (fun i => ∫ x,
      |weightedDivergence (g i) (m i) (B i) x + X i x / 2| ∂μ i) atTop (𝓝 0))
    (hsK0 : Tendsto (fun i => ∫ x,
      |weightedDivergence (g i) (m i) (K i) x + Y i x / 2| ∂μ i) atTop (𝓝 0))
    (h₁ : ∀ i, Integrable (fun x => mvfderiv I (X i) x (B i x) - 1) (μ i))
    (h₂ : ∀ i, Integrable (fun x =>
      mvfderiv I (Y i) x (B i x) + mvfderiv I (X i) x (K i x)) (μ i))
    (h₃ : ∀ i, Integrable (fun x => mvfderiv I (Y i) x (K i x) - 1) (μ i))
    (h₁0 : Tendsto (fun i => ∫ x, |mvfderiv I (X i) x (B i x) - 1| ∂μ i) atTop (𝓝 0))
    (h₂0 : Tendsto (fun i => ∫ x,
      |mvfderiv I (Y i) x (B i x) + mvfderiv I (X i) x (K i x)| ∂μ i) atTop (𝓝 0))
    (h₃0 : Tendsto (fun i => ∫ x, |mvfderiv I (Y i) x (K i x) - 1| ∂μ i) atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure (ℝ × ℝ))
      (fun i => (⟨(μ i).map (fun x => (X i x, Y i x)), inferInstance⟩ :
        ProbabilityMeasure (ℝ × ℝ))) atTop
      (𝓝 (⟨volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z)),
        isProbabilityMeasure_gaussianPlaneDensity⟩ : ProbabilityMeasure (ℝ × ℝ))) := by
  let Z : ℕ → C^∞⟮I, M; 𝓘(ℝ, WithLp 2 (ℝ × ℝ)), WithLp 2 (ℝ × ℝ)⟯ :=
    fun i => ⟨fun x => toLp 2 (X i x, Y i x),
      (prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff.contMDiff.comp
        ((X i).contMDiff.prodMk_space (Y i).contMDiff)⟩
  let V : ℕ → WithLp 2 (ℝ × ℝ) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    fun i t => t.ofLp.1 • B i + t.ofLp.2 • K i
  let θ : ℕ → WithLp 2 (ℝ × ℝ) → C^∞⟮I, M; ℝ⟯ :=
    fun i t => t.ofLp.1 • X i + t.ofLp.2 • Y i
  have hpair (i : ℕ) (t : WithLp 2 (ℝ × ℝ)) (x : M) :
      ⟪Z i x, t⟫ = t.ofLp.1 * X i x + t.ofLp.2 * Y i x := by
    change ⟪toLp 2 (X i x, Y i x), t⟫ = _
    simp [prod_inner_apply, RCLike.inner_apply]
  have hθfun (i : ℕ) (t : WithLp 2 (ℝ × ℝ)) :
      (fun x => ⟪Z i x, t⟫) = (θ i t : M → ℝ) := by
    funext x
    exact hpair i t x
  have hnorm (t : WithLp 2 (ℝ × ℝ)) :
      ‖t‖ ^ 2 = t.ofLp.1 ^ 2 + t.ofLp.2 ^ 2 := by
    simp only [prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    rfl
  have hθint (i : ℕ) (t : WithLp 2 (ℝ × ℝ)) : Integrable (θ i t : M → ℝ) (μ i) := by
    convert ((hX i).const_mul t.ofLp.1).add ((hY i).const_mul t.ofLp.2) using 1
  have hscore (t : WithLp 2 (ℝ × ℝ)) :=
    two_field_score_l1 g m (fun i => (X i : M → ℝ)) (fun i => (Y i : M → ℝ))
      t.ofLp.1 t.ofLp.2 B K hsB hsK hsB0 hsK0
  have hgram (t : WithLp 2 (ℝ × ℝ)) :=
    two_field_directional_error_l1 X Y t.ofLp.1 t.ofLp.2 B K h₁ h₂ h₃ h₁0 h₂0 h₃0
  have hVbound (i : ℕ) (t : WithLp 2 (ℝ × ℝ)) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (g i).inner x (V i t x) (V i t x) ≤ C ^ 2 := by
    obtain ⟨CB, hCB⟩ := hBbound i
    obtain ⟨CK, hCK⟩ := hKbound i
    refine ⟨Real.sqrt (2 * (t.ofLp.1 ^ 2 * CB ^ 2 + t.ofLp.2 ^ 2 * CK ^ 2)),
      Real.sqrt_nonneg _, ?_⟩
    intro x
    rw [Real.sq_sqrt (by positivity)]
    exact metric_energy_two_field_le (g i) t.ofLp.1 t.ofLp.2 CB CK (B i) (K i) hCB hCK x
  have hdiv (i : ℕ) (t : WithLp 2 (ℝ × ℝ)) :
      Integrable (weightedDivergence (g i) (m i) (V i t)) (μ i) := by
    have hh := ((hscore t).1 i).sub ((hθint i t).div_const 2)
    convert hh using 1
    funext x
    change weightedDivergence (g i) (m i) (V i t) x =
      (weightedDivergence (g i) (m i) (V i t) x +
        (t.ofLp.1 * X i x + t.ofLp.2 * Y i x) / 2) -
        (t.ofLp.1 * X i x + t.ofLp.2 * Y i x) / 2
    ring
  have hdir (i : ℕ) (t : WithLp 2 (ℝ × ℝ)) :
      Integrable (fun x => mvfderiv I (fun y => ⟪Z i y, t⟫) x (V i t x)) (μ i) := by
    rw [hθfun]
    have hh := ((hgram t).1 i).add (integrable_const (t.ofLp.1 ^ 2 + t.ofLp.2 ^ 2))
    convert hh using 1
    funext x
    change mvfderiv I (θ i t) x (V i t x) =
      (mvfderiv I (θ i t) x (V i t x) - (t.ofLp.1 ^ 2 + t.ofLp.2 ^ 2)) +
        (t.ofLp.1 ^ 2 + t.ofLp.2 ^ 2)
    ring
  have hlaw := tendsto_map_gaussian_of_capacity_scores g m hm hmpos μ hμ Z V χ
    hχc hχ0 hχ1 hlim he he0 hVbound hdiv
    (fun i t => by rw [hθfun]; exact hθint i t) hdir
    (fun t => by
      simpa only [hpair, V, ContMDiffSection.coe_add, ContMDiffSection.coe_smul]
        using (hscore t).2)
    (fun t => by simpa only [hθfun, hnorm, θ, V] using (hgram t).2)
  apply tendsto_map_gaussianPlaneDensity_of_toLp
    (fun i => (X i).contMDiff.continuous.measurable.prodMk
      (Y i).contMDiff.continuous.measurable)
  exact hlaw
end AnalyticMMP.TerminalMetric

