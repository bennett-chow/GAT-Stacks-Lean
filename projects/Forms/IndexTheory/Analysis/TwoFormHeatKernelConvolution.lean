import IndexTheory.Analysis.TwoFormHeatKernelTimeRegularity

/-! # Convolution of the actual two-form heat kernel -/
noncomputable section
open Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The composition of two positive-time kernels is Bochner integrable in the
intermediate point, in the fixed output fiber. -/
theorem integrable_twoFormHeatKernel_convolution (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (x y : M) (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) :
    Integrable (fun z => twoFormHeatKernel g o s hs x z
        (twoFormHeatKernel g o t ht z y v)) (riemannianVolumeMeasure (I := I) (M := M) g) := by
  simpa only [twoFormHeatKernelColumn_apply] using
    integrable_twoFormHeatKernel_apply g o s hs x (twoFormHeatKernelColumn g o t ht y v)

/-- Integrating the composition of two actual heat kernels gives the kernel
at the sum of their times, with the same Riemannian volume and fiber metrics. -/
theorem integral_twoFormHeatKernel_convolution (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (x y : M) (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) :
    (∫ z, twoFormHeatKernel g o s hs x z (twoFormHeatKernel g o t ht z y v)
      ∂riemannianVolumeMeasure (I := I) (M := M) g) = twoFormHeatKernel g o (s + t) (add_pos hs ht) x y v := by
  change (∫ z, twoFormHeatKernel g o s hs x z (twoFormHeatKernelColumn g o t ht y v z)
    ∂riemannianVolumeMeasure (I := I) (M := M) g) = _
  rw [twoFormHeatKernel_integral, twoFormHeatKernelColumn,
    smoothTwoFormHeatSemigroup_toL2, ← smoothTwoFormHeatSemigroup_apply_add g o s (t / 2)
      hs (half_pos ht).le]
  have he : s + t / 2 + t / 2 = s + t := by ring
  have hk := twoFormHeatKernel_add g o (s + t / 2) (t / 2)
    (add_pos hs (half_pos ht)) (half_pos ht) x y
  simpa only [he, ContinuousLinearMap.comp_apply, twoFormHeatEvaluation_apply] using
    (congrArg (fun L => L v) hk).symm

end IndexTheory.Analysis
