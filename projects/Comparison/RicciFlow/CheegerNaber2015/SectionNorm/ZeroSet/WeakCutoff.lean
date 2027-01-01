import RicciFlow.CheegerNaber2015.SectionNorm.ZeroSet.LayerEnergy
import RicciFlow.CheegerNaber2015.SectionNorm.ZeroSet.Pointwise
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.CriticalMeasure

/-! A represented divergence cannot charge a set where its gradient energy
has a smooth, nonnegative majorant vanishing there. -/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Integral.DivergenceTheorem
  Analysis.CutoffProfile

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem hasCompactSupport_gradient_length (g : SmoothRiemannianMetric I M)
    (φ : C^∞⟮I, M; ℝ⟯) (hc : HasCompactSupport (φ : M → ℝ)) :
    HasCompactSupport (fun x => Real.sqrt (normGradSqFun g φ x)) := by
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  apply support_gradFun_subset g (φ : M → ℝ)
  intro hzero
  apply hx
  change Real.sqrt (normGradSqFun g φ x) = 0
  change gradFun g (φ : M → ℝ) x = (0 : TangentSpace I x) at hzero
  rw [normGradSqFun_def, hzero, map_zero]
  exact Real.sqrt_zero

/-- If smooth approximants of q have squared gradient bounded by a smooth
scalar energy a, the distribution Δq pairs to zero with every smooth compact
test localized to {a=0}. No local Lipschitz bound on sqrt(a) is required. -/
theorem tendsto_laplacian_test_cutoff_of_approx_gradient_bound
    (g : SmoothRiemannianMetric I M) (q : M → ℝ) (a : C^∞⟮I, M; ℝ⟯) (ha : ∀ x, 0 ≤ a x)
    (u : ℕ → C^∞⟮I, M; ℝ⟯) (hu : ∀ i x, normGradSqFun g (u i) x ≤ a x)
    (happrox : ∀ ψ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (ψ : M → ℝ) →
      Tendsto (fun i => ∫ x, u i x * ΔG g ψ x ∂riemannianVolumeMeasure I M g) atTop
        (𝓝 (∫ x, q x * ΔG g ψ x ∂riemannianVolumeMeasure I M g)))
    (φ : C^∞⟮I, M; ℝ⟯) (hc : HasCompactSupport (φ : M → ℝ)) (hφ0 : ∀ x, 0 ≤ φ x)
    {ε : ℕ → ℝ} (hε : ∀ i, 0 < ε i) (hε0 : Tendsto ε atTop (𝓝 0)) :
    let ψ (j : ℕ) : C^∞⟮I, M; ℝ⟯ := ⟨fun x => φ x * scaled (ε j) (a x),
      φ.contMDiff.mul ((scaled_contDiff _).contMDiff.comp a.contMDiff)⟩
    Tendsto (fun j => ∫ x, q x * ΔG g (ψ j) x ∂riemannianVolumeMeasure I M g) atTop (𝓝 0) := by
  intro ψ
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let B := fun x => Real.sqrt (a x) * Real.sqrt (normGradSqFun g φ x)
  let b₁ := fun j x => B x * scaled (ε j) (a x)
  let b₂ := fun j x => φ x * slope (ε j) (a x) * normGradSqFun g a x
  let b₃ := fun j x => φ x * (a x * slope (ε j) (a x))
  have hBc : Continuous B :=
    a.contMDiff.continuous.sqrt.mul (normGradSqFun_continuous g φ.contMDiff).sqrt
  have hBs : HasCompactSupport B := (hasCompactSupport_gradient_length g φ hc).mul_left
  have h1 j : Integrable (b₁ j) μ :=
    (hBc.mul ((scaled_contDiff _).continuous.comp a.contMDiff.continuous))
      |>.integrable_of_hasCompactSupport hBs.mul_right
  have h2 j : Integrable (b₂ j) μ :=
    ((φ.contMDiff.continuous.mul ((slope_continuous _).comp a.contMDiff.continuous)).mul
      (normGradSqFun_continuous g a.contMDiff)).integrable_of_hasCompactSupport
        hc.mul_right.mul_right
  have h3 j : Integrable (b₃ j) μ :=
    (φ.contMDiff.continuous.mul (a.contMDiff.continuous.mul ((slope_continuous _).comp
      a.contMDiff.continuous))).integrable_of_hasCompactSupport hc.mul_right
  obtain ⟨C, hC0, hC⟩ := exists_uniform_integral_cutoff_slope_normGradSq_le g a φ hc
  have hbnd (j : ℕ) {t : ℝ} (ht : 0 < t) :
      |∫ x, q x * ΔG g (ψ j) x ∂μ| ≤
        (∫ x, b₁ j x ∂μ) + t * C + t⁻¹ * ∫ x, b₃ j x ∂μ := by
    have hcψ : HasCompactSupport (ψ j : M → ℝ) := hc.mul_right
    apply le_of_tendsto (happrox _ hcψ).abs
    refine Eventually.of_forall fun i => ?_
    have hgreen := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian g
      (u i).contMDiff (ψ j).contMDiff hcψ
    let L := fun x => g.inner x (gradientFun g (u i) x) (gradientFun g (ψ j) x)
    change (∫ x, L x ∂μ) = -(∫ x, u i x * ΔG g (ψ j) x ∂μ) at hgreen
    rw [← abs_neg, ← hgreen]
    apply abs_integral_le_integral_abs.trans
    have hj := (hC (ε j) (hε j))
    calc
      _ ≤ ∫ x, b₁ j x + t * b₂ j x + t⁻¹ * b₃ j x ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (((h1 j).add ((h2 j).const_mul t)).add ((h3 j).const_mul t⁻¹))
          (Eventually.of_forall fun x => abs_inner_gradient_cutoff_product_le g (u i) a φ
            (hε j) ht x (hφ0 x) (hu i x))
      _ ≤ _ := by
        have h12 : Integrable (fun x => b₁ j x + t * b₂ j x) μ :=
          (h1 j).add ((h2 j).const_mul t)
        rw [integral_add h12 ((h3 j).const_mul t⁻¹),
          integral_add (h1 j) ((h2 j).const_mul t), integral_const_mul, integral_const_mul]
        have hCj : (∫ x, b₂ j x ∂μ) ≤ C := hj
        linarith only [mul_le_mul_of_nonneg_left hCj ht.le]
  have hlim1 : Tendsto (fun j => ∫ x, b₁ j x ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_energy_cutoff_zero_set (μ := μ) a.contMDiff.continuous ha
      hBc hBs hε hε0
    have hZ : (∫ x in {y | a y = 0}, B x ∂μ) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero (fun x hx => by
        change Real.sqrt (a x) * _ = 0
        rw [show a x = 0 from hx, Real.sqrt_zero, zero_mul])
    rwa [hZ] at h
  have hlim3 : Tendsto (fun j => ∫ x, b₃ j x ∂μ) atTop (𝓝 0) :=
    tendsto_integral_energy_mul_slope_zero a.contMDiff.continuous ha
      φ.contMDiff.continuous hc hε hε0
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let t := δ / (2 * (C + 1))
  have ht : 0 < t := div_pos hδ (by linarith)
  have hsmall : t * C < δ := by
    dsimp only [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < 2 * (C + 1))]
    nlinarith only [hδ, mul_nonneg hδ.le hC0]
  have hl := (hlim1.add_const (t * C)).add (hlim3.const_mul t⁻¹)
  simp only [zero_add, mul_zero, add_zero] at hl
  filter_upwards [hl.eventually_lt_const hsmall] with j hj
  rw [Real.dist_eq, sub_zero]
  exact (hbnd j ht).trans_lt hj

end DifferentialGeometry
