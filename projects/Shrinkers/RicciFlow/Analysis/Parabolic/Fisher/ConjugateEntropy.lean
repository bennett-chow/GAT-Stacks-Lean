/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Fisher.EntropyBound

/-! # Coarse Fisher information from conjugate heat, rough amplitude and entropy -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Integral.Measure RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual Hamilton estimate and finite zeroth-order entropy limit give
Fisher integrability at every positive time and a uniform C/tau bound near the
pole. No Fisher integrability, derivative entropy limit or lower Gaussian
estimate is assumed. -/
theorem coarse_fisher_of_conjugate_entropy
    (g : ℝ → SmoothRiemannianMetric I M) {a b B₀ B₁ P : ℝ}
    (hab : a < b) (hn : 2 ≤ Module.finrank ℝ E) (hB₀ : 0 ≤ B₀) (hP : 0 < P)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hc : ∀ t ∈ Icc a b, RiemannianMetricComplete (g t))
    (hRm : ∀ t ∈ Icc a b, ∀ x, curvDerivNorm 0 (g t) x ≤ B₀)
    (hDRm : ∀ t ∈ Icc a b, ∀ x, curvDerivNorm 1 (g t) x ≤ B₁)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Ioc 0 (b - a) ×ˢ univ))
    (hpos : ∀ s ∈ Ioc 0 (b - a), ∀ x, 0 < u s x)
    (hamp : ∀ s ∈ Ioc 0 (b - a), ∀ x, u s x ≤ P * s ^ (-(Module.finrank ℝ E : ℝ) / 2))
    (hheat : ∀ s ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun r => u r x)
      (laplacian (metricCov (g (b - s))) (g (b - s)) (u s) x -
        metricScalarAt (g (b - s)) x * u s x) s)
    (hiu : ∀ τ ∈ Ioc 0 (b - a), Integrable (u τ) (riemannianVolumeMeasure I M (g (b - τ))))
    (hmass : ∀ τ ∈ Ioc 0 (b - a), (∫ x, u τ x ∂riemannianVolumeMeasure I M (g (b - τ))) = 1)
    (hif : ∀ τ ∈ Ioc 0 (b - a), Integrable
      (fun x => perelmanPotential (Module.finrank ℝ E) τ (u τ) x * u τ x)
      (riemannianVolumeMeasure I M (g (b - τ))))
    (hlim : Tendsto (fun τ => ∫ x, perelmanPotential (Module.finrank ℝ E) τ (u τ) x * u τ x
      ∂riemannianVolumeMeasure I M (g (b - τ)))
      (𝓝[Ioc 0 (b - a)] 0) (𝓝 ((Module.finrank ℝ E : ℝ) / 2))) :
    (∀ τ ∈ Ioc 0 (b - a), Integrable (fun x =>
      (g (b - τ)).inner x (gradientFun (g (b - τ)) (u τ) x)
        (gradientFun (g (b - τ)) (u τ) x) / u τ x)
      (riemannianVolumeMeasure I M (g (b - τ)))) ∧
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ τ₀ ≤ b - a ∧ ∀ τ ∈ Ioc 0 τ₀,
      (∫ x, (g (b - τ)).inner x (gradientFun (g (b - τ)) (u τ) x)
        (gradientFun (g (b - τ)) (u τ) x) / u τ x
        ∂riemannianVolumeMeasure I M (g (b - τ))) ≤ C / τ := by
  let μ := fun τ => riemannianVolumeMeasure I M (g (b - τ))
  let F := fun τ => ∫ x, perelmanPotential (Module.finrank ℝ E) τ (u τ) x * u τ x ∂μ τ
  let c := Real.log P + (Module.finrank ℝ E : ℝ) / 2 * Real.log (8 * Real.pi) + 1
  let H := conjugateHamiltonConstant (Module.finrank ℝ E) B₀ B₁ (b - a)
  have hH : 0 < H := conjugateHamiltonConstant_pos _ hB₀ (sub_pos.mpr hab).le
  have hb (τ : ℝ) (hτ : τ ∈ Ioc 0 (b - a)) :=
    integrable_information_of_entropy_bound (g (b - τ)) (μ τ) (u := u τ)
      (hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun x => ⟨hτ, mem_univ x⟩))
      (hpos τ hτ) (div_pos hτ.1 (by norm_num)) (hiu τ hτ) (hif τ hτ)
      (half_time_conjugate_information_bound g le_rfl hn hB₀ hP hflow hc hRm hDRm
        u hu hpos hamp hheat hτ)
  refine ⟨fun τ hτ => (hb τ hτ).1, ?_⟩
  have hevent : ∀ᶠ τ in 𝓝[Ioc 0 (b - a)] 0,
      F τ < (Module.finrank ℝ E : ℝ) / 2 + 1 :=
    hlim.eventually (gt_mem_nhds (by linarith))
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhdsWithin_iff.mp hevent
  let D := |(Module.finrank ℝ E : ℝ) / 2 + 1 + c| + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨2 * H * D, min (b - a) (ε / 2), by positivity,
    lt_min (sub_pos.mpr hab) (div_pos hε (by norm_num)), min_le_left _ _, ?_⟩
  intro τ hτ
  have hτL : τ ∈ Ioc 0 (b - a) := ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
  have hd : dist τ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]
    have hh := hτ.2.trans (min_le_right (b - a) (ε / 2))
    linarith
  have hF : F τ < (Module.finrank ℝ E : ℝ) / 2 + 1 := he ⟨hd, hτL⟩
  have hcD : F τ + c ≤ D := by
    have hh := le_abs_self ((Module.finrank ℝ E : ℝ) / 2 + 1 + c)
    dsimp only [D]
    linarith
  have hh := (hb τ hτL).2
  change (τ / 2) * (∫ x, (g (b - τ)).inner x
    (gradientFun (g (b - τ)) (u τ) x) (gradientFun (g (b - τ)) (u τ) x) / u τ x ∂μ τ) ≤
      H * (F τ + c * (∫ x, u τ x ∂μ τ)) at hh
  have hm : (∫ x, u τ x ∂μ τ) = 1 := hmass τ hτL
  rw [hm, mul_one] at hh
  have hbound := hh.trans (mul_le_mul_of_nonneg_left hcD hH.le)
  apply (le_div_iff₀ hτ.1).mpr
  change _ * τ ≤ 2 * H * D
  dsimp only [μ] at hbound
  nlinarith only [hbound]

end RicciFlow.Analysis.Parabolic
