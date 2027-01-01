/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.FamilyGradientPairing
import RicciFlow.Analysis.Sobolev.CompactEnergy
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityContinuity
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityIntegrability
import DifferentialGeometry.Geometry.Operator.MetricComparison

/-! # Continuous actual moving energy of a fixed compact Lipschitz cutoff -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Sobolev
variable {E H M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [TopologicalSpace P] [FirstCountableTopology P]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform local metric comparison gives a genuine integrable dominator for
the actual moving gradient energy of a compact locally Lipschitz test. The
continuous multiplier may be unbounded away from the support. -/
theorem continuous_integral_moving_gradient_energy
    (q : SmoothRiemannianMetric I M) (g : P → SmoothRiemannianMetric I M)
    (hg : ∀ α : M, ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun p : P × M => chartGramMatrix (g p.1) α p.2 i j)
        (univ ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    {w : M → ℝ}
    (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hwc : HasCompactSupport w)
    {φ : P → M → ℝ} (hφ : Continuous (Function.uncurry φ))
    {C L A : ℝ} (hL : 0 < L) (hA : 0 ≤ A)
    (hlower : ∀ p x, x ∈ tsupport w → ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g p).inner x v v)
    (hupper : ∀ p x, x ∈ tsupport w → ∀ v : TangentSpace I x,
      (g p).inner x v v ≤ L * q.inner x v v)
    (hbound : ∀ p x, x ∈ tsupport w → ‖φ p x‖ ≤ A) :
    (∀ p, Integrable (fun x => φ p x * (g p).inner x
      (gradientFun (g p) w x) (gradientFun (g p) w x))
      (riemannianVolumeMeasure I M (g p))) ∧
    Continuous (fun p => ∫ x, φ p x * (g p).inner x
      (gradientFun (g p) w x) (gradientFun (g p) w x)
      ∂riemannianVolumeMeasure I M (g p)) := by
  let μ := riemannianVolumeMeasure I M q
  let e (p : P) (x : M) := (g p).inner x (gradientFun (g p) w x) (gradientFun (g p) w x)
  let e0 (x : M) := q.inner x (gradientFun q w x) (gradientFun q w x)
  let ρ (p : P) (x : M) := riemannianVolumeDensity q (g p) x
  let F (p : P) (x : M) := ρ p x * (φ p x * e p x)
  let V := Real.sqrt (L ^ Module.finrank ℝ E)
  have he0 : Integrable e0 μ := integrable_gradient_energy_of_chart_locallyLipschitz q hw hwc
  have hρ : Continuous (Function.uncurry ρ) := by
    change Continuous (fun p : P × M => riemannianVolumeDensity q (g p.1) p.2)
    rw [← continuousOn_univ]
    simpa only [univ_prod_univ] using riemannianVolumeDensity_family_continuousOn q g hg
  have hmeas (p : P) : AEStronglyMeasurable (F p) μ :=
    ((hρ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
      (((hφ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
        (measurable_inner_gradientFun (g p) w w).aestronglyMeasurable)
  have hdom (p : P) (x : M) : ‖F p x‖ ≤ (V * A * C) * e0 x := by
    by_cases hx : x ∈ tsupport w
    · have hr : ρ p x ≤ V := riemannianVolumeDensity_le_of_inner_le q (g p) hL x
        (hupper p x hx)
      have he : e p x ≤ C * e0 x :=
        inner_gradFun_le_of_metric_lower_bound q (g p) w x C (hlower p x hx)
      have hρ0 : 0 ≤ ρ p x := (riemannianVolumeDensity_pos q (g p) x).le
      have hepos : 0 ≤ e p x := metric_inner_self_nonneg (g p) x _
      dsimp only [F]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg hρ0, Real.norm_of_nonneg hepos]
      calc
        _ ≤ V * (A * (C * e0 x)) := mul_le_mul hr
          (mul_le_mul (hbound p x hx) he hepos hA)
          (mul_nonneg (norm_nonneg _) hepos) (Real.sqrt_nonneg _)
        _ = _ := by ring
    · have he : e p x = 0 := by
        dsimp only [e]
        rw [RicciFlow.Geometry.Operator.gradientFun_eq_zero_of_notMem_tsupport (g p) hx,
          map_zero]
      have heq : e0 x = 0 := by
        dsimp only [e0]
        rw [RicciFlow.Geometry.Operator.gradientFun_eq_zero_of_notMem_tsupport q hx,
          map_zero]
      simp only [F, he, heq, mul_zero, norm_zero, le_refl]
  have hdomi : Integrable (fun x => (V * A * C) * e0 x) μ := he0.const_mul _
  have hFi (p : P) : Integrable (F p) μ := hdomi.mono' (hmeas p) (Eventually.of_forall (hdom p))
  have hcontx (x : M) : Continuous (fun p => F p x) := by
    have hc : Continuous (fun p => e p x) :=
      Integration.Measure.continuous_family_inner_gradientFun g w w x (fun i j =>
        (hg x i j).comp_continuous (continuous_id.prodMk continuous_const)
          (fun p => ⟨mem_univ p, mem_baseSet_trivializationAt E (TangentSpace I) x⟩))
    exact (hρ.comp (continuous_id.prodMk continuous_const)).mul
      ((hφ.comp (continuous_id.prodMk continuous_const)).mul hc)
  have hc := continuous_of_dominated hmeas (fun p => Eventually.of_forall (hdom p)) hdomi
    (Eventually.of_forall hcontx)
  have hid (p : P) : (∫ x, F p x ∂μ) = ∫ x, φ p x * e p x
      ∂riemannianVolumeMeasure I M (g p) := by
    exact (integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul
      q (g p) (fun x => φ p x * e p x)).symm
  refine ⟨fun p => ?_, hc.congr hid⟩
  apply (integrable_riemannianVolumeMeasure_iff q (g p) _).2
  exact hFi p

end RicciFlow.Analysis.Sobolev
