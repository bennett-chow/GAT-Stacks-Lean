/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.AreaFormula
import DifferentialGeometry.Analysis.Integration.Measure.ModelHaar
import RicciFlow.Analysis.Manifold.Coarea.ChartDensity

/-! # Exact actual Riemannian volume on arbitrary measurable chart pieces -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold Bundle DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlow.Analysis.Integration.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Parametric density of the actual inverse chart is its actual chart density.
The coordinate transition is locally the identity, so its Jacobian is one. -/
theorem paramDensity_inverse_chart (g : SmoothRiemannianMetric I M) (p : M)
    {y : E} (hy : y ∈ (extChartAt I p).target) :
    paramDensity g (extChartAt I p).symm y =
      chartDensity g p ((extChartAt I p).symm y) := by
  have hf : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm y :=
    ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) p hy).contMDiffAt
      ((isOpen_extChartAt_target (I := I) p).mem_nhds hy)).mdifferentiableAt (by simp)
  have hb : (extChartAt I p).symm y ∈
      (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]
    simpa only [extChartAt_source] using (extChartAt I p).map_target hy
  rw [paramDensity_eq_abs_det_mul_chartDensity_of_mdifferentiableAt g
    (extChartAt I p).symm hf p hb]
  have hid : (fun z => extChartAt I p ((extChartAt I p).symm z)) =ᶠ[𝓝 y] id := by
    filter_upwards [(isOpen_extChartAt_target (I := I) p).mem_nhds hy] with z hz
    exact (extChartAt I p).right_inv hz
  rw [hid.fderiv_eq, fderiv_id]
  rw [show (ContinuousLinearMap.id ℝ E).det = LinearMap.det (1 : E →ₗ[ℝ] E) from rfl,
    map_one, abs_one, one_mul]

/-- Actual Riemannian volume of any measurable inverse-chart image. Unlike a
compact-support integration adapter, this holds for arbitrary measurable pieces
and retains infinite volume. -/
theorem riemannianVolumeMeasure_inverse_chart_image [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) {S : Set E}
    (hS : MeasurableSet S) (hSt : S ⊆ (extChartAt I p).target) :
    riemannianVolumeMeasure (I := I) (M := M) g ((extChartAt I p).symm '' S) =
      ∫⁻ y in S, ENNReal.ofReal (chartDensity g p ((extChartAt I p).symm y))
        ∂modelHaar := by
  rw [riemannianVolumeMeasure_image_eq g (isOpen_extChartAt_target (I := I) p) hS hSt
    (contMDiffOn_extChartAt_symm (I := I) (n := 1) p)
    ((extChartAt I p).symm.injOn.mono hSt)]
  apply setLIntegral_congr_fun hS
  intro y hy
  dsimp only
  rw [paramDensity_inverse_chart g p (hSt hy)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- Measurable manifold pieces inside a chart have measurable coordinate images. -/
theorem measurableSet_extChartAt_image
    (p : M) {S : Set M} (hS : MeasurableSet S) (hSt : S ⊆ (extChartAt I p).source) :
    MeasurableSet (extChartAt I p '' S) := by
  classical
  let φ := extChartAt I p
  let ψ : E → M := φ.target.piecewise φ.symm (fun _ => p)
  have hm : Measurable ψ :=
    (continuousOn_extChartAt_symm (I := I) p).measurable_piecewise continuousOn_const
      (measurableSet_extChartAt_target (I := I) p)
  have he : φ '' S = φ.target ∩ ψ ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have ht := φ.map_source (hSt hx)
      refine ⟨ht, ?_⟩
      change ψ (φ x) ∈ S
      simpa only [ψ, piecewise_eq_of_mem _ _ _ ht, φ.left_inv (hSt hx)] using hx
    · rintro ⟨hy, hs⟩
      have hi : φ.symm y ∈ S := by
        simpa only [mem_preimage, ψ, piecewise_eq_of_mem _ _ _ hy] using hs
      exact ⟨φ.symm y, hi, φ.right_inv hy⟩
  rw [he]
  exact (measurableSet_extChartAt_target (I := I) p).inter (hm hS)

section Euclidean
variable {n : ℕ} {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
private local instance : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
open RicciFlow.Analysis.Manifold.Coarea

omit [J.Boundaryless] [T2Space N] [SigmaCompactSpace N] in
/-- The actual Euclidean-normalized chart density is positive at its center. -/
theorem euclideanChartDensity_center_pos (g : SmoothRiemannianMetric J N) (p : N) :
    0 < euclideanChartDensity g p p := by
  rw [euclideanChartDensity_eq]
  apply mul_pos
  · exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      (modelHaar (E := EuclideanSpace ℝ (Fin n))) volume
  · exact chartDensity_pos g p (mem_baseSet_trivializationAt
      (EuclideanSpace ℝ (Fin n)) (TangentSpace J) p)

omit [J.Boundaryless] [T2Space N] [SigmaCompactSpace N] in
/-- The same density is continuous at the center, in the original manifold
topology. This gives sharp local comparisons with the frozen density. -/
theorem continuousAt_euclideanChartDensity_center (g : SmoothRiemannianMetric J N) (p : N) :
    ContinuousAt (euclideanChartDensity g p) p := by
  have he : euclideanChartDensity g p = fun x =>
      (Measure.addHaarScalarFactor (modelHaar (E := EuclideanSpace ℝ (Fin n))) volume : ℝ) *
        chartDensity g p x := funext (euclideanChartDensity_eq g p)
  rw [he]
  apply ContinuousAt.const_mul
  apply (chartDensity_continuousOn g p).continuousAt
  exact (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace J) p).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace J) p)

omit [J.Boundaryless] [T2Space N] [SigmaCompactSpace N] in
/-- Actual volume density and its frozen central value differ by an arbitrarily
small multiplicative factor on a chart neighborhood. -/
theorem exists_open_chartDensity_comparison (g : SmoothRiemannianMetric J N) (p : N)
    {K : ℝ} (hK : 1 < K) :
    ∃ U : TopologicalSpace.Opens N, p ∈ U ∧ (U : Set N) ⊆ (chartAt H' p).source ∧
      ∀ x ∈ U, euclideanChartDensity g p p ≤ K * euclideanChartDensity g p x ∧
        euclideanChartDensity g p x ≤ K * euclideanChartDensity g p p := by
  have hp := euclideanChartDensity_center_pos g p
  have hK0 : 0 < K := zero_lt_one.trans hK
  have hlo : euclideanChartDensity g p p / K < euclideanChartDensity g p p := by
    apply (div_lt_iff₀ hK0).mpr
    nlinarith
  have hhi : euclideanChartDensity g p p < K * euclideanChartDensity g p p := by nlinarith
  have hnhds := (continuousAt_euclideanChartDensity_center g p).eventually
    (Ioo_mem_nhds hlo hhi)
  obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.mp
    (Filter.inter_mem hnhds (chart_source_mem_nhds H' p))
  refine ⟨⟨U, hUo⟩, hpU, fun x hx => (hU hx).2, ?_⟩
  intro x hx
  have h := (hU hx).1
  exact ⟨by nlinarith [(div_lt_iff₀ hK0).mp h.1], h.2.le⟩

/-- Exact Euclidean normalization of actual Riemannian volume on every
measurable chart piece, including pieces with infinite volume. -/
theorem riemannianVolumeMeasure_inverse_chart_image_euclidean
    (g : SmoothRiemannianMetric J N) (p : N) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) (hSt : S ⊆ (extChartAt J p).target) :
    riemannianVolumeMeasure (I := J) (M := N) g ((extChartAt J p).symm '' S) =
      ∫⁻ y in S, ENNReal.ofReal
        (RicciFlow.Analysis.Manifold.Coarea.euclideanChartDensity g p
          ((extChartAt J p).symm y)) := by
  rw [riemannianVolumeMeasure_inverse_chart_image g p hS hSt,
    (modelHaar (E := EuclideanSpace ℝ (Fin n))).isAddLeftInvariant_eq_smul volume,
    Measure.restrict_smul, lintegral_smul_measure]
  simp only [ENNReal.smul_def, smul_eq_mul]
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_congr_fun hS
  intro y _
  dsimp only
  rw [RicciFlow.Analysis.Manifold.Coarea.euclideanChartDensity_eq,
    ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

/-- Actual volume on a measurable manifold chart piece, expressed in its
Euclidean coordinate image with the exact metric density. -/
theorem riemannianVolumeMeasure_chart_set_euclidean
    (g : SmoothRiemannianMetric J N) (p : N) {S : Set N}
    (hS : MeasurableSet S) (hSt : S ⊆ (extChartAt J p).source) :
    riemannianVolumeMeasure (I := J) (M := N) g S =
      ∫⁻ y in extChartAt J p '' S, ENNReal.ofReal
        (RicciFlow.Analysis.Manifold.Coarea.euclideanChartDensity g p
          ((extChartAt J p).symm y)) := by
  have hi : (extChartAt J p).symm '' (extChartAt J p '' S) = S := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa only [(extChartAt J p).left_inv (hSt hz)] using hz
    · intro hx
      exact ⟨extChartAt J p x, ⟨x, hx, rfl⟩, (extChartAt J p).left_inv (hSt hx)⟩
  have h := riemannianVolumeMeasure_inverse_chart_image_euclidean g p
    (measurableSet_extChartAt_image p hS hSt)
    (by rintro y ⟨x, hx, rfl⟩; exact (extChartAt J p).map_source (hSt hx))
  rwa [hi] at h

end Euclidean
end RicciFlow.Analysis.Integration.Measure
