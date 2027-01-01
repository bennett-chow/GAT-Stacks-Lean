import DifferentialGeometry.Analysis.Integration.Measure.ChartIntegral
import DifferentialGeometry.Analysis.Integration.Measure.Chart.Density
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# A centre-integrated Gaussian bound in a chart

If a nonnegative "energy" `en p x` dominates `c₁ ‖κ x − κ p‖²` in the chart `κ = extChartAt I c`
for centres `p` in a compact subset of the chart domain, then the centre integrals
`∫ ψ(p) (4πt)^{-n/2} exp(-en p x / (2t)) dvol(p)` of a cutoff `0 ≤ ψ ≤ 1` supported there are
bounded uniformly in the point `x` and the time `t > 0`.
-/

noncomputable section

namespace IndexTheory


section CentreGaussianBound
open Manifold MeasureTheory Set Filter DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]

private local instance cgMeasE : MeasurableSpace E := borel E
private local instance cgBorelE : BorelSpace E := ⟨rfl⟩
private local instance cgMeasM : MeasurableSpace M := borel M
private local instance cgBorelM : BorelSpace M := ⟨rfl⟩

/-- The real Gaussian `exp(-b ‖v − w‖²)` is integrable on a finite-dimensional inner product space
for the volume measure. -/
private theorem integrable_rexp_neg_mul_sq_norm_sub {b : ℝ} (hb : 0 < b) (w : E) :
    Integrable (fun v : E => Real.exp (-b * ‖v - w‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (b : ℂ))
    (by simpa using hb) 0 0).norm
  have h' : Integrable (fun v : E => Real.exp (-b * ‖v‖ ^ 2)) := by
    refine h.congr (Eventually.of_forall fun v => ?_)
    simp only [zero_mul, add_zero, Complex.norm_exp]
    congr 1
    simp [← Complex.ofReal_pow, ← Complex.ofReal_mul]
  exact h'.comp_sub_right w

/-- The Gaussian integral `∫ exp(-b ‖v − w‖²) dv = (π/b)^{n/2}`. -/
private theorem integral_rexp_neg_mul_sq_norm_sub {b : ℝ} (hb : 0 < b) (w : E) :
    ∫ v : E, Real.exp (-b * ‖v - w‖ ^ 2) = (Real.pi / b) ^ (Module.finrank ℝ E / 2 : ℝ) := by
  rw [integral_sub_right_eq_self (fun v : E => Real.exp (-b * ‖v‖ ^ 2)) w]
  exact GaussianFourier.integral_rexp_neg_mul_sq_norm hb

/-- **Centre-integrated Gaussian bound in a chart.** -/
theorem exists_centre_gaussian_integral_bound
    (g : SmoothRiemannianMetric I M) (c : M) {Kc : Set M} (hKc : IsCompact Kc)
    (hKcs : Kc ⊆ (chartAt H c).source) (en : M → M → ℝ) (Kx : Set M) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hen : ∀ p ∈ Kc, ∀ x ∈ Kx,
      c₁ * ‖extChartAt I c x - extChartAt I c p‖ ^ 2 ≤ en p x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : M → ℝ, (∀ p, 0 ≤ ψ p ∧ ψ p ≤ 1) → tsupport ψ ⊆ Kc →
      ∀ x ∈ Kx, ∀ t : ℝ, 0 < t →
        Continuous (fun p => ψ p * Real.exp (-en p x / (2 * t))) →
        ∫ p, ψ p * ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-en p x / (2 * t))) ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ C := by
  classical
  have hbase : (trivializationAt E (TangentSpace I) c).baseSet = (chartAt H c).source := by
    rw [TangentBundle.trivializationAt_baseSet]
  -- density bound on the compact set of centres
  have hdc : ContinuousOn (chartDensity g c) Kc :=
    ((chartDensity_contMDiffOn g c).continuousOn).mono (by rw [hbase]; exact hKcs)
  obtain ⟨D₀, hD₀⟩ := hKc.exists_bound_of_continuousOn hdc
  let D := max D₀ 0
  let n : ℝ := Module.finrank ℝ E
  let κ := (modelHaar (E := E)).addHaarScalarFactor (volume : Measure E)
  refine ⟨D * κ * (2 * c₁) ^ (-n / 2), by positivity, ?_⟩
  intro ψ hψ hψK x hx t ht hcont
  let f : M → ℝ := fun p => ψ p * ((4 * Real.pi * t) ^ (-n / 2) * Real.exp (-en p x / (2 * t)))
  have hf_eq : f = fun p => (4 * Real.pi * t) ^ (-n / 2) * (ψ p * Real.exp (-en p x / (2 * t))) := by
    funext p; simp only [f]; ring
  have hfc : Continuous f := by rw [hf_eq]; exact continuous_const.mul hcont
  have hfs : tsupport f ⊆ tsupport ψ := by
    apply closure_mono
    intro p hp
    simp only [Function.mem_support, f] at hp ⊢
    intro h0; exact hp (by rw [h0, zero_mul])
  have hfK : tsupport f ⊆ Kc := hfs.trans hψK
  have hfcs : HasCompactSupport f := hKc.of_isClosed_subset (isClosed_tsupport f) hfK
  rw [integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset g c hfcs
    (hfK.trans hKcs) hfc.aestronglyMeasurable]
  let G : E → ℝ := fun y => D * ((4 * Real.pi * t) ^ (-n / 2) *
    Real.exp (-(c₁ / (2 * t)) * ‖y - extChartAt I c x‖ ^ 2))
  have hb : 0 < c₁ / (2 * t) := by positivity
  have hGi : Integrable G (volume : Measure E) :=
    ((integrable_rexp_neg_mul_sq_norm_sub hb (extChartAt I c x)).const_mul _).const_mul _
  have hGi' : Integrable G (modelHaar (E := E)) := by
    rw [MeasureTheory.Measure.isAddLeftInvariant_eq_smul (modelHaar (E := E)) (volume : Measure E)]
    exact hGi.smul_measure ENNReal.coe_ne_top
  have hGnn : ∀ y, 0 ≤ G y := fun y => by positivity
  have hpt : ∀ y ∈ (extChartAt I c).target,
      chartDensity g c ((extChartAt I c).symm y) * f ((extChartAt I c).symm y) ≤ G y := by
    intro y hy
    by_cases hψ0 : ψ ((extChartAt I c).symm y) = 0
    · simp only [f, hψ0, zero_mul, mul_zero]; exact hGnn y
    · have hpK : (extChartAt I c).symm y ∈ Kc :=
        hψK (subset_tsupport ψ (by simpa [Function.mem_support] using hψ0))
      have hden : chartDensity g c ((extChartAt I c).symm y) ≤ D :=
        (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hD₀ _ hpK)) |>.trans
          (le_max_left _ _)
      have hden0 : 0 ≤ chartDensity g c ((extChartAt I c).symm y) :=
        Real.sqrt_nonneg _
      have hyy : extChartAt I c ((extChartAt I c).symm y) = y := (extChartAt I c).right_inv hy
      have hE := hen _ hpK x hx
      rw [hyy, norm_sub_rev] at hE
      have hexp : Real.exp (-en ((extChartAt I c).symm y) x / (2 * t)) ≤
          Real.exp (-(c₁ / (2 * t)) * ‖y - extChartAt I c x‖ ^ 2) := by
        apply Real.exp_le_exp.mpr
        rw [neg_mul, neg_div, neg_le_neg_iff, div_mul_eq_mul_div, div_le_div_iff_of_pos_right
          (by positivity)]
        exact hE
      have hψ1 := (hψ ((extChartAt I c).symm y)).2
      have hψ00 := (hψ ((extChartAt I c).symm y)).1
      calc chartDensity g c ((extChartAt I c).symm y) * f ((extChartAt I c).symm y)
          ≤ D * f ((extChartAt I c).symm y) := by
            apply mul_le_mul_of_nonneg_right hden; simp only [f]; positivity
        _ ≤ G y := by
            apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
            simp only [f]
            calc ψ ((extChartAt I c).symm y) * ((4 * Real.pi * t) ^ (-n / 2) *
                  Real.exp (-en ((extChartAt I c).symm y) x / (2 * t)))
                ≤ 1 * ((4 * Real.pi * t) ^ (-n / 2) *
                  Real.exp (-en ((extChartAt I c).symm y) x / (2 * t))) :=
                  mul_le_mul_of_nonneg_right hψ1 (by positivity)
              _ ≤ (4 * Real.pi * t) ^ (-n / 2) *
                  Real.exp (-(c₁ / (2 * t)) * ‖y - extChartAt I c x‖ ^ 2) := by
                  rw [one_mul]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
  calc ∫ y in (extChartAt I c).target,
        chartDensity g c ((extChartAt I c).symm y) * f ((extChartAt I c).symm y) ∂modelHaar
      ≤ ∫ y in (extChartAt I c).target, G y ∂modelHaar := by
        apply integral_mono_of_nonneg
        · exact ae_restrict_of_forall_mem (isOpen_extChartAt_target c).measurableSet
            (fun y hy => by
              have h1 : 0 ≤ chartDensity g c ((extChartAt I c).symm y) := Real.sqrt_nonneg _
              have h2 : 0 ≤ f ((extChartAt I c).symm y) := by
                simp only [f]; have := (hψ ((extChartAt I c).symm y)).1; positivity
              exact mul_nonneg h1 h2)
        · exact hGi'.integrableOn
        · exact ae_restrict_of_forall_mem (isOpen_extChartAt_target c).measurableSet hpt
    _ ≤ ∫ y, G y ∂modelHaar := setIntegral_le_integral hGi' (Eventually.of_forall hGnn)
    _ = D * κ * (2 * c₁) ^ (-n / 2) := by
        rw [MeasureTheory.Measure.isAddLeftInvariant_eq_smul (modelHaar (E := E))
          (volume : Measure E), integral_smul_nnreal_measure]
        simp only [G, integral_const_mul]
        rw [integral_rexp_neg_mul_sq_norm_sub hb]
        simp only [NNReal.smul_def, smul_eq_mul]
        have h4 : (0 : ℝ) < 4 * Real.pi * t := by positivity
        have hpi : (Real.pi / (c₁ / (2 * t))) = (4 * Real.pi * t) * (2 * c₁)⁻¹ := by
          field_simp; ring
        rw [hpi, Real.mul_rpow h4.le (by positivity),
          show (Module.finrank ℝ E / 2 : ℝ) = n / 2 from rfl]
        have hcancel : (4 * Real.pi * t) ^ (-n / 2) * (4 * Real.pi * t) ^ (n / 2) = 1 := by
          rw [← Real.rpow_add h4, show -n / 2 + n / 2 = 0 by ring, Real.rpow_zero]
        have hinv : ((2 * c₁)⁻¹) ^ (n / 2) = (2 * c₁) ^ (-n / 2) := by
          rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_div]
        rw [hinv]
        calc (κ : ℝ) * (D * ((4 * Real.pi * t) ^ (-n / 2) *
              ((4 * Real.pi * t) ^ (n / 2) * (2 * c₁) ^ (-n / 2))))
            = (κ : ℝ) * (D * (((4 * Real.pi * t) ^ (-n / 2) * (4 * Real.pi * t) ^ (n / 2)) *
              (2 * c₁) ^ (-n / 2))) := by ring
          _ = _ := by rw [hcancel]; ring

end CentreGaussianBound

end IndexTheory
