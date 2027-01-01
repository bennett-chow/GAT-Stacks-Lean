/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.WeakChartTest
import DifferentialGeometry.Analysis.Integration.Measure.Chart.Integrability

/-! Coordinate weak-gradient testing localized to genuine compact supports. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual compact smooth vector fields have finite intrinsic metric Lp norms. -/
theorem memLp_metric_norm_compact_section (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hX : HasCompactSupport X)
    (p : ℝ≥0∞) : MemLp (fun x => Real.sqrt (g.inner x (X x) (X x))) p
      (riemannianVolumeMeasure I M g) := by
  let : IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure g
  apply (Real.continuous_sqrt.comp
    (TangentBundle.continuous_g_inner_of_smooth_sections g X X)).memLp_of_hasCompactSupport
  apply hX.mono'
  intro x hx
  by_contra hn
  have hz : X x = 0 := image_eq_zero_of_notMem_tsupport hn
  apply hx
  change Real.sqrt (g.inner x (X x) (X x)) = 0
  rw [hz, map_zero, Real.sqrt_zero]

/-- Pairing with a compact smooth field preserves finite metric Lp control. -/
theorem HasWeakRiemannianGradLp.pairing_memLp_compact
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : M → E} {p : ℝ≥0∞}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) p
      (riemannianVolumeMeasure I M g))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hX : HasCompactSupport X) :
    MemLp (fun x => g.inner x (G x) (X x)) p (riemannianVolumeMeasure I M g) := by
  have hdom : MemLp (fun x => Real.sqrt (g.inner x (X x) (X x)) *
      Real.sqrt (g.inner x (G x) (G x))) p (riemannianVolumeMeasure I M g) :=
    (memLp_metric_norm_compact_section g X hX ∞).fun_mul hGn
  apply hdom.mono (hG.pairing_aestronglyMeasurable X)
  filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_of_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  simpa only [mul_comm] using EquivalenceReverse.abs_g_inner_le_sqrt_mul_sqrt g x (G x) (X x)

/-- Finite metric L2 energy gives integrable pairing with every compact smooth test. -/
theorem HasWeakRiemannianGradLp.pairing_integrable_compact
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : M → E}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hX : HasCompactSupport X) :
    Integrable (fun x => g.inner x (G x) (X x)) (riemannianVolumeMeasure I M g) := by
  have hprod := hGn.integrable_mul (memLp_metric_norm_compact_section g X hX 2)
  apply hprod.mono' (hG.pairing_aestronglyMeasurable X)
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact EquivalenceReverse.abs_g_inner_le_sqrt_mul_sqrt g x (G x) (X x)

private theorem integral_eq_chart_of_compact_support
    (g : SmoothRiemannianMetric I M) (a : M) {f : M → ℝ}
    (hf : Integrable f (riemannianVolumeMeasure I M g)) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (chartAt H a).source) :
    (∫ x, f x ∂riemannianVolumeMeasure I M g) =
      ∫ y in (extChartAt I a).target,
        chartDensityOnE g a y * f ((extChartAt I a).symm y) ∂modelHaar (E := E) := by
  have hchart := (integrable_riemannianVolumeMeasure_iff_chartLocalMeasure_of_tsupport_subset
    g a hc (by simpa only [extChartAt_source] using hs)).mp hf
  exact integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset
    g a hc hs hchart.aestronglyMeasurable

/-- Compact chart tests give the Euclidean weak-gradient pairing on a possibly
noncompact manifold. -/
theorem HasWeakRiemannianGradLp.chart_pairing_noncompact [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (α : M) (i : Fin (Module.finrank ℝ E)) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ (chartAt H α).source) :
    (∫ y in (extChartAt I α).target,
      g.inner ((extChartAt I α).symm y) (G ((extChartAt I α).symm y))
        (chartBasisVecFiber (I := I) α i ((extChartAt I α).symm y)) * scalarOnE (I := I) α φ y
      ∂modelHaar (E := E)) =
      -∫ y in (extChartAt I α).target,
        scalarOnE (I := I) α u y * partialDeriv i (scalarOnE (I := I) α φ) y
          ∂modelHaar (E := E) := by
  let X := weightedChartTest g α i φ hφ hsupp
  have hXsupport : tsupport X ⊆ (chartAt H α).source :=
    (tsupport_weightedChartTest_subset g α i φ hφ hsupp).trans hsupp
  have hXs := tsupport_weightedChartTest_subset g α i φ hφ hsupp
  have hXc : HasCompactSupport X := hφc.of_isClosed_subset (isClosed_tsupport X) hXs
  have hleft := hG.pairing_integrable_compact hGn X hXc
  let : IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hright : Integrable (fun x => u x * divergenceG g X x)
      (riemannianVolumeMeasure I M g) := hu.integrable_mul
        ((divergence_g_contMDiff g X).continuous.memLp_of_hasCompactSupport
          (p := 2) (hasCompactSupport_divergence_g g hXc))
  have hlefts : tsupport (fun x => g.inner x (G x) (X x)) ⊆ tsupport X := by
    apply closure_mono
    intro x hx hz
    apply hx
    change g.inner x (G x) (X x) = 0
    have hz' : X x = (0 : TangentSpace I x) := hz
    rw [hz']
    exact (g.inner x (G x)).map_zero
  have hleftc : HasCompactSupport (fun x => g.inner x (G x) (X x)) :=
    hXc.of_isClosed_subset (isClosed_tsupport _) hlefts
  have hrights : tsupport (fun x => u x * divergenceG g X x) ⊆ tsupport X :=
    tsupport_mul_subset_right.trans
      (closure_minimal (support_divergence_g_subset g X) (isClosed_tsupport X))
  have hrightc : HasCompactSupport (fun x => u x * divergenceG g X x) :=
    hXc.of_isClosed_subset (isClosed_tsupport _) hrights
  have hweak := hG.pairing_eq X hXc
  rw [integral_eq_chart_of_compact_support g α hleft hleftc (hlefts.trans hXsupport),
    integral_eq_chart_of_compact_support g α hright hrightc (hrights.trans hXsupport)] at hweak
  have hleft_eq : (∫ y in (extChartAt I α).target,
      chartDensityOnE g α y * g.inner ((extChartAt I α).symm y)
        (G ((extChartAt I α).symm y)) (X ((extChartAt I α).symm y)) ∂modelHaar (E := E)) =
      ∫ y in (extChartAt I α).target,
        g.inner ((extChartAt I α).symm y) (G ((extChartAt I α).symm y))
          (chartBasisVecFiber (I := I) α i ((extChartAt I α).symm y)) * scalarOnE (I := I) α φ y
        ∂modelHaar (E := E) := by
    apply setIntegral_congr_fun (measurableSet_extChartAt_target (I := I) α)
    intro y hy
    have hyB : (extChartAt I α).symm y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source_eq_chartAt_source]
        using (extChartAt I α).map_target hy
    simp only [X, weightedChartTest_apply, map_smul, smul_eq_mul, chartDensityOnE, scalarOnE]
    rw [← mul_assoc, mul_div_cancel₀ _ (chartDensity_pos g α hyB).ne', mul_comm]
  have hright_eq : (∫ y in (extChartAt I α).target,
      chartDensityOnE g α y * (u ((extChartAt I α).symm y) *
        divergenceG g X ((extChartAt I α).symm y)) ∂modelHaar (E := E)) =
      ∫ y in (extChartAt I α).target,
        scalarOnE (I := I) α u y * partialDeriv i (scalarOnE (I := I) α φ) y
          ∂modelHaar (E := E) := by
    apply setIntegral_congr_fun (measurableSet_extChartAt_target (I := I) α)
    intro y hy
    have hyM : (extChartAt I α).symm y ∈ (chartAt H α).source := by
      simpa only [extChartAt_source_eq_chartAt_source] using (extChartAt I α).map_target hy
    have hyB : (extChartAt I α).symm y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hyM
    dsimp only
    rw [show divergenceG g X ((extChartAt I α).symm y) = _ from
      divergence_weightedChartTest g α i φ hφ hsupp hyM,
      (extChartAt I α).right_inv hy]
    dsimp only [chartDensityOnE, scalarOnE]
    rw [mul_left_comm, mul_div_cancel₀ _ (chartDensity_pos g α hyB).ne']
  rw [hleft_eq, hright_eq] at hweak
  exact hweak

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
