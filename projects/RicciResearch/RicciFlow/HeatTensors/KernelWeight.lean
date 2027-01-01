/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompactKernel
import RicciFlow.Bamler.Score.Calculus
import RicciFlow.Geometry.Operator.WeightedTransport

/-!
# The heat measure as the actual elliptic weight

This identifies the earlier conjugate heat measure with the weighted Riemannian
measure for `f = -log K`. Both constructions use the same kernel and earlier
metric. Existence of the kernel is available from `CompactKernel`.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open RicciFlow.Bamler.Score

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)

/-- The smooth logarithmic weight at the fixed later source and earlier time. -/
def kernelLogWeight (x : M) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun y => -Real.log (K x t y s), by
    have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => K x t y s) :=
      (hK.smooth.contMDiff_spatial has hst htb).comp
        (contMDiff_const.prodMk contMDiff_id (I := I))
    apply ContMDiff.neg
    intro y
    exact (Real.contDiffAt_log.mpr (hK.positive s t has hst htb x y).ne').comp_contMDiffAt
      (f := fun z => K x t z s) (x := y) hs.contMDiffAt⟩

omit [I.Boundaryless] in
/-- The elliptic weighted measure is exactly the earlier conjugate heat measure. -/
theorem weightedVolume_kernelLogWeight (x : M) :
    weightedVolume (g s) (kernelLogWeight hK has hst htb x) =
      conjugateKernelMeasure g K t x s := by
  rw [conjugateKernelMeasure_of_lt g K hst]
  unfold weightedVolume sliceVolume
  congr 1
  funext y
  change ENNReal.ofReal (Real.exp (- -Real.log (K x t y s))) = _
  rw [neg_neg, Real.exp_log (hK.positive s t has hst htb x y)]

/-- The source score lies in the mean-zero space for this same elliptic weight. -/
theorem kernelScore_weighted_centered (x : M) (v : TangentSpace I x) :
    (∫ y, kernelScore K t s x v y
      ∂weightedVolume (g s) (kernelLogWeight hK has hst htb x)) = 0 := by
  rw [weightedVolume_kernelLogWeight]
  exact kernelScore_centered hK has hst htb x v

/-- Green's identity at the actual earlier metric with the actual conjugate measure. -/
theorem kernel_weighted_green (x : M) (u h : C^∞⟮I, M; ℝ⟯) :
    (∫ y, h y * positiveWeightedLaplacian (g s) (kernelLogWeight hK has hst htb x) u y
      ∂conjugateKernelMeasure g K t x s) =
    ∫ y, (g s).inner y (DifferentialGeometry.Geometry.Operator.gradFun (g s) h y)
      (DifferentialGeometry.Geometry.Operator.gradFun (g s) u y)
        ∂conjugateKernelMeasure g K t x s := by
  rw [← weightedVolume_kernelLogWeight hK has hst htb x]
  exact positiveWeightedLaplacian_green (g s) _ h u

/-- Any actual Poisson solution for the source score realizes the derivative
of the same heat evolution, with the earlier metric in its energy pairing. -/
theorem kernel_transport_potential_weak (x : M) (v : TangentSpace I x)
    (φ : C^∞⟮I, M; ℝ⟯)
    (hφ : ∀ y, positiveWeightedLaplacian (g s) (kernelLogWeight hK has hst htb x) φ y =
      kernelScore K t s x v y) (h : C^∞⟮I, M; ℝ⟯) :
    (∫ y, (g s).inner y (DifferentialGeometry.Geometry.Operator.gradFun (g s) h y)
      (DifferentialGeometry.Geometry.Operator.gradFun (g s) φ y)
        ∂conjugateKernelMeasure g K t x s) =
      mfderiv I 𝓘(ℝ, ℝ) (kernelEvolution g K s h t) x v := by
  rw [kernelEvolution_directional_eq_score hK has hst htb h h.contMDiff.continuous x v,
    ← weightedVolume_kernelLogWeight hK has hst htb x]
  exact (weightedPoisson_gradient_admissible (g s) _ φ _ hφ h).2

end RicciFlow.HeatTensors
