/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingRegularityModelTransportProof
import RicciFlow.Bamler.Structure.AlmostStatic
import RicciFlow.Bamler.Structure.StrongSplitting
import RicciFlow.Analysis.Heat.Evolving.KernelPullbackGeometry
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Metric.Pullback.Local
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
import DifferentialGeometry.Geometry.Operator.Pullback

/-! # Children (a) and (b) of the CSR model transport `ℝⁿ ⇝ E`

Bamler III, arXiv:2009.03243v2, `Aspt_working_ass` (TeX l.4581–4593), via
`SplittingRegularityModelTransportProof.lean`. The model change `ModelChanged E M` has the same
points and the metric `modelChangedMetric g = pullbackMetricCross g Φ` along the identity
diffeomorphism `Φ = modelChangeDiffeomorph E M`.

* `conjugateKernelMeasure_modelChanged` (shared): the conjugate kernel measures are unchanged
  (same kernel, `sliceVolume_modelChanged`).
* `almostStaticModelTransport`: child (b). The Ricci norm (`metricRicci_cross` +
  `normSq0S_pullbackCross_eval_of_orthonormal`) and the scalar curvature
  (`metricScalarAt_modelChanged`) are unchanged pointwise.
* `stronglySplitModelTransport`: child (a), with the same coordinates `y ∘ Φ`. The slice
  Laplacian (`sliceLaplacian_pullbackCross`) and gradient inner products
  (`gradientFun_pullbackCross`, `pullbackMetricCross_inner`) are unchanged.
* `splittingRegularityModelTransport`: child (i), from
  `splittingRegularityModelTransport_of_children`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.ModelChange
open scoped Topology Manifold ContDiff ENNReal NNReal

universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Pointwise

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M]

/-- The squared Ricci norm is unchanged by the model change. -/
theorem ricciNormSq_modelChanged [SigmaCompactSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (x : ModelChanged E M) :
    normSq0S (modelChangedMetric g) x 2 (metricRicciAt (modelChangedMetric g) x) =
      normSq0S g (x : M) 2 (metricRicciAt g (x : M)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (modelChangedMetric g) x
  refine normSq0S_pullbackCross_eval_of_orthonormal g (modelChangeDiffeomorph E M) x 2 basis hON
    (metricRicciAt (modelChangedMetric g) x) (metricRicciAt g (x : M)) fun slots => ?_
  have h := metricRicci_cross g (modelChangeDiffeomorph E M) x slots
  simp only [metricRicci_apply] at h
  exact h

/-- Gradient inner products are unchanged by the model change. -/
theorem inner_gradientFun_modelChanged (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {f₁ f₂ : M → ℝ} (x : ModelChanged E M)
    (h₁ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f₁ (x : M))
    (h₂ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f₂ (x : M)) :
    (modelChangedMetric g).inner x
        (gradientFun (modelChangedMetric g) (f₁ ∘ modelChangeDiffeomorph E M) x)
        (gradientFun (modelChangedMetric g) (f₂ ∘ modelChangeDiffeomorph E M) x) =
      g.inner (x : M) (gradientFun g f₁ (x : M)) (gradientFun g f₂ (x : M)) := by
  set Φ := modelChangeDiffeomorph E M
  have hd (f : M → ℝ) (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (Φ x)) :
      mfderiv (𝓡 (Module.finrank ℝ E)) 𝓘(ℝ, E) Φ x
          (gradientFun (modelChangedMetric g) (f ∘ Φ) x) =
        gradientFun g f (Φ x) := by
    change mfderiv (𝓡 (Module.finrank ℝ E)) 𝓘(ℝ, E) Φ x
      (gradientFun (Diffeomorph.pullbackMetricCross g Φ) (f ∘ Φ) x) = _
    rw [gradientFun_pullbackCross g Φ f x hf, ← Φ.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) x).apply_symm_apply _
  change (Diffeomorph.pullbackMetricCross g Φ).inner x _ _ = _
  rw [Diffeomorph.pullbackMetricCross_inner, hd f₁ h₁, hd f₂ h₂]
  rfl

end Pointwise

section Measure

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

/-- **Shared lemma.** The conjugate kernel measures are unchanged by the model change: the same
kernel against the same slice volumes (`sliceVolume_modelChanged`). -/
theorem conjugateKernelMeasure_modelChanged (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (K : KernelFunction M) (t : ℝ) (x : M) (s : ℝ) :
    conjugateKernelMeasure (fun r => modelChangedMetric (g r))
        (K : KernelFunction (ModelChanged E M)) t (x : ModelChanged E M) s =
      conjugateKernelMeasure g K t x s := by
  unfold conjugateKernelMeasure
  rw [sliceVolume_modelChanged]
  rfl

/-- Lower integrals against the conjugate kernel measures are unchanged by the model change. -/
theorem lintegral_conjugateKernelMeasure_modelChanged
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M) (t : ℝ) (x : M)
    (s : ℝ) (F : M → ℝ≥0∞) :
    ∫⁻ z : ModelChanged E M, F z ∂conjugateKernelMeasure (fun r => modelChangedMetric (g r))
        (K : KernelFunction (ModelChanged E M)) t (x : ModelChanged E M) s =
      ∫⁻ z, F z ∂conjugateKernelMeasure g K t x s := by
  rw [conjugateKernelMeasure_modelChanged]
  rfl

/-- Bochner integrals against the conjugate kernel measures are unchanged by the model change. -/
theorem integral_conjugateKernelMeasure_modelChanged
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M) (t : ℝ) (x : M)
    (s : ℝ) (F : M → ℝ) :
    ∫ z : ModelChanged E M, F z ∂conjugateKernelMeasure (fun r => modelChangedMetric (g r))
        (K : KernelFunction (ModelChanged E M)) t (x : ModelChanged E M) s =
      ∫ z, F z ∂conjugateKernelMeasure g K t x s := by
  rw [conjugateKernelMeasure_modelChanged]
  rfl

/-- The integrated Ricci energy is unchanged by the model change. -/
theorem staticRicciEnergy_modelChanged (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (K : KernelFunction M) (T ε r : ℝ) (p : M) :
    staticRicciEnergy (fun t => modelChangedMetric (g t)) (K : KernelFunction (ModelChanged E M))
        T ε r (p : ModelChanged E M) = staticRicciEnergy g K T ε r p := by
  unfold staticRicciEnergy
  congr 1
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t _
  calc _ = ∫⁻ x : ModelChanged E M,
        ENNReal.ofReal (normSq0S (g t) (x : M) 2 (metricRicciAt (g t) (x : M)))
          ∂conjugateKernelMeasure (fun r => modelChangedMetric (g r))
            (K : KernelFunction (ModelChanged E M)) T (p : ModelChanged E M) t := by
        refine lintegral_congr fun x => ?_
        rw [ricciNormSq_modelChanged]
    _ = _ := lintegral_conjugateKernelMeasure_modelChanged g K T p t _

end Measure

/-- **Child (b): almost staticity is unchanged by the model change.** -/
theorem almostStaticModelTransport : AlmostStaticModelTransportStatement.{u} E := by
  intro M _ _ _ _ _ D S K T ε r p h
  refine ⟨h.epsilon_pos, h.epsilon_lt_one, h.radius_pos, h.time_domain, ?_, ?_, ?_⟩
  · exact (staticRicciEnergy_modelChanged S.base.metric K T ε r p).trans_le h.ricci_energy
  · intro t ht
    calc _ = ∫ x : ModelChanged E M, metricScalarAt (S.base.metric t) (x : M)
          ∂conjugateKernelMeasure (fun r => modelChangedMetric (S.base.metric r))
            (K : KernelFunction (ModelChanged E M)) T (p : ModelChanged E M) t := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          exact metricScalarAt_modelChanged (S.base.metric t) x
      _ = _ := integral_conjugateKernelMeasure_modelChanged S.base.metric K T p t _
      _ ≤ ε := h.scalar_upper t ht
  · intro t ht x
    rw [modelChangedSolution_metric, metricScalarAt_modelChanged]
    exact h.scalar_lower t ht x

/-- **Child (a): strong splitting is unchanged by the model change**, with the same
coordinates read through the identity diffeomorphism. -/
theorem stronglySplitModelTransport : StronglySplitModelTransportStatement.{u} E := by
  intro M _ _ _ _ _ g K T ε r p k h
  obtain ⟨y, hy⟩ := h
  set Φ := modelChangeDiffeomorph E M with hΦ
  have hspacetime : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (Module.finrank ℝ E))) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun z : ℝ × ModelChanged E M => (z.1, Φ z.2)) :=
    contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)
  have hdiff (i : Fin k.toNat) (t : ℝ)
      (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) (x : M) :
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (y i t) x :=
    (splitting_component_contMDiff (hy.smooth i) ht).mdifferentiable (by simp) x
  refine ⟨fun i t => y i t ∘ Φ, ⟨fun i => ?_, fun i t ht x => ?_, fun i j => ?_,
    fun i t ht => ?_⟩⟩
  · exact (hy.smooth i).comp hspacetime.contMDiffOn (fun z hz => ⟨hz.1, mem_univ _⟩)
  · have he := sliceLaplacian_pullbackCross g Φ t (f := y i t) (x := x)
      ((splitting_component_contMDiff (hy.smooth i) ht).contMDiffAt.of_le (by norm_num))
    have hh := hy.heat i t ht (Φ x)
    rw [← he] at hh
    exact hh
  · have heq : splittingGramError (fun t => modelChangedMetric (g t))
        (K : KernelFunction (ModelChanged E M)) T ε r (p : ModelChanged E M)
        (fun i t => y i t ∘ Φ) i j = splittingGramError g K T ε r p y i j := by
      unfold splittingGramError
      congr 1
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      calc _ = ∫⁻ x : ModelChanged E M, ENNReal.ofReal |(g t).inner (x : M)
            (gradientFun (g t) (y i t) (x : M)) (gradientFun (g t) (y j t) (x : M)) -
            (if i = j then 1 else 0)|
              ∂conjugateKernelMeasure (fun r => modelChangedMetric (g r))
                (K : KernelFunction (ModelChanged E M)) T (p : ModelChanged E M) t := by
            refine lintegral_congr fun x => ?_
            rw [inner_gradientFun_modelChanged (g t) x (hdiff i t ht x) (hdiff j t ht x)]
        _ = _ := lintegral_conjugateKernelMeasure_modelChanged g K T p t _
    rw [heq]
    exact hy.gram i j
  · calc _ = ∫ x : ModelChanged E M, y i t (x : M)
          ∂conjugateKernelMeasure (fun r => modelChangedMetric (g r))
            (K : KernelFunction (ModelChanged E M)) T (p : ModelChanged E M) t := rfl
      _ = _ := integral_conjugateKernelMeasure_modelChanged g K T p t _
      _ = 0 := hy.mean i t ht

/-- **Child (i): the CSR model change `ℝⁿ ⇝ E`**, from children (a) and (b). -/
theorem splittingRegularityModelTransport : SplittingRegularityModelTransportStatement.{u} E :=
  splittingRegularityModelTransport_of_children stronglySplitModelTransport
    almostStaticModelTransport

end RicciFlow.Bamler.Structure
