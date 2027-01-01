/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.OneFormSquareComparison
import RicciFlow.Analysis.Sobolev.CovariantCoreL2
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! Boundedness of evaluation of the constructed one-form propagator in
the actual initial geometric L² norm. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure RicciFlow.Geometry.Operator
open RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- For a fixed positive time gap and terminal point, one constant controls
the squared output norm for every smooth initial covector. The input norm
is the genuine geometric L² norm at the initial time. -/
theorem exists_oneFormHeatMap_normSq_le_L2
    (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc s t))
    (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (g a).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc s t) r)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel g s t K) (x : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : SmoothCcTensor (g s) 0 1,
      normSq0S (g t) x 1
        (oneFormHeatMap g hst hg hflow (compactTensorToCovariant (g s) T) x) ≤ C * ‖T‖ ^ 2 := by
  let μ := riemannianVolumeMeasure I M (g s)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  have hk : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => K x t y s) := by
    rw [← contMDiffOn_univ]
    exact (hK.smooth.contMDiffOn_fixed_pole le_rfl x).comp
      (contMDiffOn_const.prodMk contMDiffOn_id) (fun y _ => ⟨⟨le_rfl, hst⟩, mem_univ y⟩)
  obtain ⟨B, hB⟩ := hk.continuous.bddAbove_range_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  let C := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  have hKC (y : M) : K x t y s ≤ C := (hB ⟨y, rfl⟩).trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro T
  let η := compactTensorToCovariant (g s) T
  let N := fun y => normSq0S (g s) y 1 (η y)
  have hN : Continuous N := (normSq0S_smooth (g s) η).continuous
  have hKN : Integrable (fun y => K x t y s * N y) μ :=
    (hk.continuous.mul hN).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hCN : Integrable (fun y => C * N y) μ :=
    (continuous_const.mul hN).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := oneFormHeatMap_normSq_le_kernelEvolution g hst hg hflow hK η x
  simp only [kernelEvolution, hst.ne', ↓reduceIte] at h
  have hb : (∫ y, K x t y s * N y ∂μ) ≤ C * ‖T‖ ^ 2 := by
    calc
      _ ≤ ∫ y, C * N y ∂μ := integral_mono hKN hCN
        (fun y => mul_le_mul_of_nonneg_right (hKC y) (normSq0S_nonneg (g s) y 1 (η y)))
      _ = C * ‖T‖ ^ 2 := by
        rw [integral_const_mul]
        exact congrArg (C * ·) (integral_normSq_compactTensorToCovariant (g s) 1 T)
  exact h.trans hb

/-- Evaluation in a terminal tangent direction is bounded on the initial
geometric L² space, with one constant working for all directions and data. -/
theorem exists_oneFormHeatMap_apply_le_L2
    (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc s t))
    (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (g a).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc s t) r)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel g s t K) (x : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : TangentSpace I x) (T : SmoothCcTensor (g s) 0 1),
      |oneFormHeatMap g hst hg hflow (compactTensorToCovariant (g s) T) x (fun _ => v)| ≤
        (C * Real.sqrt ((g t).inner x v v)) * ‖T‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_oneFormHeatMap_normSq_le_L2 g hst hg hflow hK x
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ?_⟩
  intro v T
  have hsqrt := Real.sqrt_le_sqrt (hbound T)
  rw [Real.sqrt_mul hC, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg T)] at hsqrt
  have happ := abs_apply_le_norm0S (g t) x 1
    (oneFormHeatMap g hst hg hflow (compactTensorToCovariant (g s) T) x) (fun _ => v)
  simp only [Fin.prod_univ_one] at happ
  calc
    _ ≤ _ := happ
    _ ≤ (Real.sqrt C * ‖T‖) * Real.sqrt ((g t).inner x v v) :=
      mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
    _ = _ := by ring

end RicciFlow.Analysis.Heat.Evolving
