/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Geometry.Measure.ChartMass
import RicciFlow.VolumeDichotomy.RegularityChartBuffer

/-! # Transport of ordinary chart integrals back to a compact physical neighborhood -/
noncomputable section
open Set Filter Metric MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Measure
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ E)) → ℝ)

/-- A fixed compact physical neighborhood and one constant work for every
nonnegative function. The exact chart density and fixed Euclidean volume
normalization are those of the pinned Riemannian measure. -/
theorem exists_compact_physical_neighborhood_integral_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M) {R : ℝ} (hR : 0 < R)
    (houter : ∀ z ∈ closedBall (toEuclidean (E := E) (extChartAt 𝓘(ℝ, E) α α)) (2 * R),
      (toEuclidean (E := E)).symm z ∈ (extChartAt 𝓘(ℝ, E) α).target) :
    ∃ (C : Set M) (B : ℝ≥0∞), IsCompact C ∧ C ∈ 𝓝 α ∧ B ≠ ⊤ ∧ ∀ F : M → ℝ≥0∞,
      Measurable F → (∫⁻ y in C, F y ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) ≤
        B*∫⁻ z in ball (toEuclidean (E := E) (extChartAt 𝓘(ℝ, E) α α)) R,
          F ((extChartAt 𝓘(ℝ, E) α).symm ((toEuclidean (E := E)).symm z)) := by
  let e := extChartAt 𝓘(ℝ, E) α
  let j := toEuclidean (E := E)
  let c := j (e α)
  let K := closedBall c (R/2)
  let L := j ⁻¹' K
  let C := e.symm '' L
  have hK : IsCompact K := isCompact_closedBall _ _
  have hL : IsCompact L := j.toHomeomorph.isCompact_preimage.mpr hK
  have hLK : L ⊆ e.target := by
    intro y hy
    have hz := houter (j y) (closedBall_subset_closedBall (by linarith : R/2 ≤ 2*R) hy)
    change j.symm (j y) ∈ e.target at hz
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
  have hC : IsCompact C := hL.image_of_continuousOn ((continuousOn_extChartAt_symm α).mono hLK)
  have hsrc : α ∈ e.source := by simpa only [e,extChartAt_source] using mem_chart_source E α
  have hKnh : K ∈ 𝓝 c := closedBall_mem_nhds _ (by positivity)
  have hLn : L ∈ 𝓝 (e α) := j.continuous.continuousAt.preimage_mem_nhds hKnh
  have hCn : C ∈ 𝓝 α := by
    filter_upwards [(continuousAt_extChartAt (I := 𝓘(ℝ, E)) α).preimage_mem_nhds hLn,
      (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) α).mem_nhds hsrc] with y hy hys
    exact ⟨e y,hy,e.left_inv hys⟩
  obtain ⟨D,hD⟩ := hL.exists_bound_of_continuousOn
    ((chartDensityOnE_contDiffOn g α).continuousOn.mono hLK)
  refine ⟨C,ENNReal.ofReal D,hC,hCn,ENNReal.ofReal_ne_top,?_⟩
  intro F hF
  have hj : MeasurePreserving j (modelHaar (E := E)) volume :=
    ⟨j.continuous.measurable,map_toEuclidean_modelHaar_eq_volume⟩
  have hchange := hj.setLIntegral_comp_preimage_emb j.toHomeomorph.measurableEmbedding
    (fun z => F (e.symm (j.symm z))) K
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hchange
  calc
    _ = ∫⁻ y in L, ENNReal.ofReal (chartDensityOnE g α y)*F (e.symm y)
        ∂modelHaar (E := E) := (lintegral_chartDensity_comp_eq g α hL hLK F hF).symm
    _ ≤ ∫⁻ y in L, ENNReal.ofReal D*F (e.symm y) ∂modelHaar (E := E) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hL.measurableSet] with y hy
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hD y hy))) (by positivity)
    _ = ENNReal.ofReal D*(∫⁻ z in K, F (e.symm (j.symm z))) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hchange]
    _ ≤ _ := mul_le_mul_of_nonneg_left (lintegral_mono_set
      (closedBall_subset_ball (by linarith : R/2 < R))) (by positivity)

end RicciFlow.VolumeDichotomy
