import DifferentialGeometry.Analysis.Heat.Kernel.Positivity
import IndexTheory.Geometry.WhitneyZeroFormTransfer

/-! # Unit integral norms of the scalar heat kernel

Positivity and preservation of constants give the exact row and column integral
norms at every positive time. The zero-form Whitney transfer inherits the same
upper bound because pullback on zero-covectors is the identity.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry MeasureTheory Set
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace IndexTheory.Analysis
section Scalar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scalar heat kernel has row integral norm exactly one at every positive time. -/
theorem integral_norm_scalarHeatKernel (g : SmoothRiemannianMetric I M)
    {t : ℝ} (ht : 0 < t) (x : M) :
    (∫ y, ‖heatKernel g t x y‖ ∂riemannianVolumeMeasure (I := I) (M := M) g) = 1 := by
  calc
    _ = ∫ y, heatKernel g t x y ∂riemannianVolumeMeasure (I := I) (M := M) g :=
      integral_congr_ae (ae_of_all _ fun y => Real.norm_of_nonneg (heatKernel_nonneg g ht x y))
    _ = 1 := integral_heatKernel g ht x

/-- The scalar heat kernel has column integral norm exactly one at every positive time. -/
theorem integral_norm_scalarHeatKernel_left (g : SmoothRiemannianMetric I M)
    {t : ℝ} (ht : 0 < t) (y : M) :
    (∫ x, ‖heatKernel g t x y‖ ∂riemannianVolumeMeasure (I := I) (M := M) g) = 1 := by
  calc
    _ = ∫ x, ‖heatKernel g t y x‖ ∂riemannianVolumeMeasure (I := I) (M := M) g :=
      integral_congr_ae (ae_of_all _ fun x => congrArg norm (heatKernel_symm g t x y))
    _ = 1 := integral_norm_scalarHeatKernel g ht y
end Scalar

section WhitneyBounds
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual scalar heat kernel, acting on zero-forms and transferred to Whitney
fibres, has row and column integral norms at most one at every positive time. -/
theorem scalarHeatKernel_transfer_row_column_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (W : Whitney.Data E M)
    {t : ℝ} (ht : 0 < t) :
    (∀ x : M, ∫ y, ‖W.transfer 0
        (fun x y => heatKernel g t x y • ContinuousLinearMap.id ℝ (E [⋀^Fin 0]→L[ℝ] ℝ)) x y‖
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ 1) ∧
    (∀ y : M, ∫ x, ‖W.transfer 0
        (fun x y => heatKernel g t x y • ContinuousLinearMap.id ℝ (E [⋀^Fin 0]→L[ℝ] ℝ)) x y‖
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ 1) := by
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g
  have hint {f : M → ℝ} (hf : Continuous f) : Integrable f μ :=
    DifferentialGeometry.Integral.DivergenceTheorem.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      g hf (HasCompactSupport.of_compactSpace _)
  have hn (a : ℝ) : ‖a • ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ)‖ ≤ ‖a‖ := by
    exact (norm_smul_le _ _).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.norm_id_le (𝕜 := ℝ)
          (E := EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ)) (norm_nonneg a))
  simp only [Whitney.Data.transfer_zero_smul_id]
  constructor
  · intro x
    have hc : Continuous (fun y => heatKernel g t x y) :=
      (continuousOn_heatKernel g).comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        (fun _ => ⟨ht, mem_univ _⟩)
    calc
      (∫ y, ‖heatKernel g t x y • ContinuousLinearMap.id ℝ
          (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ)‖ ∂μ) ≤
          ∫ y, ‖heatKernel g t x y‖ ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg (heatKernel g t x y • ContinuousLinearMap.id ℝ
            (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ))) (hint hc.norm)
          (ae_of_all _ fun y => hn (heatKernel g t x y))
      _ = 1 := integral_norm_scalarHeatKernel g ht x
  · intro y
    have hc : Continuous (fun x => heatKernel g t x y) :=
      (continuousOn_heatKernel g).comp_continuous
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        (fun _ => ⟨ht, mem_univ _⟩)
    calc
      (∫ x, ‖heatKernel g t x y • ContinuousLinearMap.id ℝ
          (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ)‖ ∂μ) ≤
          ∫ x, ‖heatKernel g t x y‖ ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg (heatKernel g t x y • ContinuousLinearMap.id ℝ
            (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ))) (hint hc.norm)
          (ae_of_all _ fun x => hn (heatKernel g t x y))
      _ = 1 := integral_norm_scalarHeatKernel_left g ht y

end WhitneyBounds
end IndexTheory.Analysis
