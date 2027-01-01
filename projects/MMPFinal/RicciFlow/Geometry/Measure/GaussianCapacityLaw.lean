/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.FourierSteinCapacity
import RicciFlow.Probability.Distributions.Gaussian.SteinCriterion

/-!
# Gaussian coordinate laws from actual weighted source calibrations

On a fixed regular manifold with varying metrics and positive weighted
probability volumes, frequency-dependent bounded fields and capacity
cutoffs turn vanishing score and directional errors into joint Gaussian
convergence. The measure equality ties each source probability to m dVg.
No cutoff rate is required uniformly in the source index or frequency.
-/

noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual capacity sources with vanishing frequency errors have a joint Gaussian law. -/
theorem tendsto_map_gaussian_of_capacity_scores
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (g : ℕ → SmoothRiemannianMetric I M) (m : ℕ → M → ℝ)
    (hm : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (m i)) (hmpos : ∀ i x, 0 < m i x)
    (μ : ℕ → Measure M) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, μ i = (riemannianVolumeMeasure I M (g i)).withDensity
      (fun x => ENNReal.ofReal (m i x)))
    (Z : ℕ → C^∞⟮I, M; 𝓘(ℝ, F), F⟯)
    (V : ℕ → F → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (χ : ℕ → ℕ → C^∞⟮I, M; ℝ⟯)
    (hχc : ∀ i j, HasCompactSupport (χ i j : M → ℝ))
    (hχ0 : ∀ i j x, 0 ≤ χ i j x) (hχ1 : ∀ i j x, χ i j x ≤ 1)
    (hlim : ∀ i, ∀ᵐ x ∂μ i, Tendsto (fun j => χ i j x) atTop (𝓝 1))
    (he : ∀ i j, Integrable (fun x =>
      (g i).inner x (gradientFun (g i) (χ i j) x) (gradientFun (g i) (χ i j) x)) (μ i))
    (he0 : ∀ i, Tendsto (fun j => ∫ x,
      (g i).inner x (gradientFun (g i) (χ i j) x) (gradientFun (g i) (χ i j) x) ∂μ i)
      atTop (𝓝 0))
    (hV : ∀ i t, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (g i).inner x (V i t x) (V i t x) ≤ C ^ 2)
    (hdiv : ∀ i t, Integrable (weightedDivergence (g i) (m i) (V i t)) (μ i))
    (hfirst : ∀ i t, Integrable (fun x => ⟪Z i x, t⟫) (μ i))
    (hdir : ∀ i t, Integrable
      (fun x => mvfderiv I (fun y => ⟪Z i y, t⟫) x (V i t x)) (μ i))
    (hscore : ∀ t, Tendsto (fun i => ∫ x,
      |weightedDivergence (g i) (m i) (V i t) x + ⟪Z i x, t⟫ / 2| ∂μ i) atTop (𝓝 0))
    (hgram : ∀ t, Tendsto (fun i => ∫ x,
      |mvfderiv I (fun y => ⟪Z i y, t⟫) x (V i t x) - ‖t‖ ^ 2| ∂μ i) atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure F)
      (fun i => (⟨(μ i).map (Z i), inferInstance⟩ : ProbabilityMeasure F)) atTop
      (𝓝 (⟨(ProbabilityTheory.stdGaussian F).map (fun x => Real.sqrt 2 • x),
        inferInstance⟩ : ProbabilityMeasure F)) := by
  let ε : ℕ → F → ℝ := fun i t =>
    2 * (∫ x, |weightedDivergence (g i) (m i) (V i t) x + ⟪Z i x, t⟫ / 2| ∂μ i) +
    2 * (∫ x, |mvfderiv I (fun y => ⟪Z i y, t⟫) x (V i t x) - ‖t‖ ^ 2| ∂μ i)
  apply tendsto_map_gaussian_of_stein_defects
    (fun i => (Z i).contMDiff.continuous.measurable.aemeasurable) hfirst
    (ε := ε)
  · intro t
    simpa only [ε, mul_zero, add_zero] using
      ((hscore t).const_mul 2).add ((hgram t).const_mul 2)
  · intro i t s hs
    obtain ⟨C, hC, hVC⟩ := hV i t
    let θ : C^∞⟮I, M; ℝ⟯ := ⟨fun x => ⟪Z i x, t⟫, by
      have hc := (innerSL ℝ t).contDiff.contMDiff.comp (Z i).contMDiff
      convert hc using 1
      funext x
      exact real_inner_comm _ _⟩
    have : IsProbabilityMeasure ((riemannianVolumeMeasure I M (g i)).withDensity
        (fun x => ENNReal.ofReal (m i x))) := by rw [← hμ i]; infer_instance
    have hb := norm_fourierStein_defect_le_of_capacity (g i) (hm i) (hmpos i)
      (V i t) (χ i) (hχc i) (hχ0 i) (hχ1 i)
      (by simpa only [← hμ i] using hlim i)
      (by simpa only [← hμ i] using he i)
      (by simpa only [← hμ i] using he0 i)
      hC hVC (by simpa only [← hμ i] using hdiv i t) θ
      (by
        rw [← hμ i]
        change Integrable (fun x => mvfderiv I (fun y => ⟪Z i y, t⟫) x (V i t x)) (μ i)
        exact hdir i t)
      (by
        rw [← hμ i]
        change Integrable (fun x => ⟪Z i x, t⟫) (μ i)
        exact hfirst i t) (‖t‖ ^ 2) s
    have hθfun : (θ : M → ℝ) = (fun x => ⟪Z i x, t⟫) := rfl
    simp only [← hμ i, hθfun, Complex.ofReal_mul] at hb
    simp only [Complex.ofReal_mul]
    apply hb.trans
    apply add_le_add le_rfl
    have habs : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2.le
    calc
      2 * |s| * (∫ x, |mvfderiv I θ x (V i t x) - ‖t‖ ^ 2| ∂μ i) ≤
          (2 * 1) * (∫ x, |mvfderiv I θ x (V i t x) - ‖t‖ ^ 2| ∂μ i) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left habs (by norm_num))
          (integral_nonneg fun x => abs_nonneg _)
      _ = _ := by simp only [mul_one]; rfl
end DifferentialGeometry.Integral.Measure
