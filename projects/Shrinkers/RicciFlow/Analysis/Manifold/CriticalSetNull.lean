/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.CriticalSetNull
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Analysis.Integration.Measure.NullImage
import DifferentialGeometry.Topology.Manifold.ChartDifferential

/-! # Critical points where the Laplacian does not vanish

The coordinate second-derivative null-set theorem applies because connection
terms disappear at critical points. All nullity conclusions below concern
the actual Riemannian volume measure.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped ContDiff Manifold Topology ENNReal

namespace RicciFlow.Analysis.Manifold
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace (EuclideanSpace ℝ (Fin (n + 1))) := borel _
private local instance : BorelSpace (EuclideanSpace ℝ (Fin (n + 1))) := ⟨rfl⟩

omit [T2Space M] [SigmaCompactSpace M] in
private theorem chart_fderiv_eq_zero_of_critical {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (a : M) {x : M}
    (hx : x ∈ (extChartAt I a).source) (hcrit : mfderiv I 𝓘(ℝ, ℝ) f x = 0) :
    fderiv ℝ (scalarOnE (I := I) a f) (extChartAt I a x) = 0 := by
  have he :=
    DifferentialGeometry.Topology.Manifold.fderiv_fixed_chart_eq_trivialization_comp_mfderiv
      (I := I) (J := 𝓘(ℝ, ℝ)) f a (f x) x hx (by simp) hf.continuous.continuousAt
  simp only [hcrit, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero] at he
  change fderiv ℝ (f ∘ (extChartAt I a).symm) (extChartAt I a x) = 0
  simpa only [mfld_simps, Function.comp_def] using he

omit [SigmaCompactSpace M] in
private theorem laplacian_eq_zero_of_chart_derivatives_eq_zero
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (a : M) {x : M}
    (hx : x ∈ (extChartAt I a).source)
    (hfirst : fderiv ℝ (scalarOnE (I := I) a f) (extChartAt I a x) = 0)
    (hsecond : fderiv ℝ (fderiv ℝ (scalarOnE (I := I) a f)) (extChartAt I a x) = 0) :
    laplacian (LeviCivita g) g f x = 0 := by
  have hchart := scalarOnE_contDiffOn (I := I) a hf
  have hcd : ContDiffOn ℝ 1 (fderiv ℝ (scalarOnE (I := I) a f))
      (extChartAt I a).target :=
    hchart.fderiv_of_isOpen (isOpen_extChartAt_target a) (by simp)
  have hd := ((hcd.differentiableOn (by norm_num) _
    ((extChartAt I a).map_source hx)).differentiableAt
      ((isOpen_extChartAt_target a).mem_nhds ((extChartAt I a).map_source hx))).hasFDerivAt
  have hpartial (j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) :
      fderiv ℝ (partialDeriv j (scalarOnE (I := I) a f)) (extChartAt I a x) = 0 := by
    change fderiv ℝ (fun y => fderiv ℝ (scalarOnE (I := I) a f) y
      (chartModelBasis _ j)) (extChartAt I a x) = 0
    have h := (hd.clm_apply (hasFDerivAt_const (chartModelBasis _ j) (extChartAt I a x))).fderiv
    simpa only [hsecond, ContinuousLinearMap.comp_zero, ContinuousLinearMap.flip_zero,
      zero_apply, zero_add] using h
  rw [laplacian_eq_chart_hessian_trace g a hf (by simpa only [extChartAt_source] using hx)]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  simp only [chartHessianTensor, chartIteratedPartialDeriv, partialDeriv, hfirst,
    hpartial, zero_apply, mul_zero, Finset.sum_const_zero, sub_self]

/-- Critical points at which the Laplacian is nonzero have zero Riemannian
volume. Completeness, compact support, and real analyticity are unnecessary. -/
theorem volume_critical_nonzero_laplacian_eq_zero (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    riemannianVolumeMeasure (I := I) (M := M) g
      {x | mfderiv I 𝓘(ℝ, ℝ) f x = 0 ∧ laplacian (LeviCivita g) g f x ≠ 0} = 0 := by
  classical
  let C := {x | mfderiv I 𝓘(ℝ, ℝ) f x = 0 ∧ laplacian (LeviCivita g) g f x ≠ 0}
  have hnull (a : M) : riemannianVolumeMeasure (I := I) (M := M) g
      (C ∩ (chartAt H a).source) = 0 := by
    let K := {y ∈ (extChartAt I a).target |
      fderiv ℝ (scalarOnE (I := I) a f) y = 0 ∧
        fderiv ℝ (fderiv ℝ (scalarOnE (I := I) a f)) y ≠ 0}
    have hK0 : volume K = 0 :=
      RicciFlow.Analysis.volume_critical_nonzero_secondDerivative_eq_zero
        ((scalarOnE_contDiffOn (I := I) a hf).of_le (by simp))
        (isOpen_extChartAt_target a)
    have hKH : modelHaar (E := EuclideanSpace ℝ (Fin (n + 1))) K = 0 :=
      Measure.absolutelyContinuous_isAddHaarMeasure
        (modelHaar (E := EuclideanSpace ℝ (Fin (n + 1)))) volume hK0
    have hsymm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ∞
        (extChartAt I a).symm (extChartAt I a).target := contMDiffOn_extChartAt_symm a
    have hi := riemannianVolumeMeasure_image_eq_zero_of_mdifferentiableOn g
      ((hsymm.mdifferentiableOn (by simp)).mono
        (show K ⊆ (extChartAt I a).target from fun _ hy => hy.1)) hKH
    apply measure_mono_null _ hi
    intro x hx
    have hxs : x ∈ (extChartAt I a).source := by
      simpa only [extChartAt_source] using hx.2
    have hfirst := chart_fderiv_eq_zero_of_critical hf a hxs hx.1.1
    refine ⟨extChartAt I a x, ⟨(extChartAt I a).map_source hxs, hfirst, ?_⟩,
      (extChartAt I a).left_inv hxs⟩
    intro hsecond
    exact hx.1.2 (laplacian_eq_zero_of_chart_derivatives_eq_zero g hf a hxs hfirst hsecond)
  obtain ⟨A, hAc, hcover⟩ :
      ∃ A : Set M, A.Countable ∧ ⋃ a ∈ A, (chartAt H a).source = univ :=
    countable_cover_nhds_of_sigmaCompact (fun a : M => chart_source_mem_nhds H a)
  apply measure_mono_null (t := ⋃ a ∈ A, C ∩ (chartAt H a).source)
  · intro x hx
    have hc : x ∈ ⋃ a ∈ A, (chartAt H a).source := by rw [hcover]; trivial
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hc
    exact mem_iUnion₂.mpr ⟨a, ha, hx, hxa⟩
  · exact (measure_biUnion_null_iff hAc).mpr (fun a _ => hnull a)

end RicciFlow.Analysis.Manifold
