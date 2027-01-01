/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelExpectation
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure

/-! # Kernel expectations require metric regularity only before the pole

The supplied original kernel is unchanged. Only the open backward slab is
smooth: neither terminal metric smoothness nor a future extension is required.
The conjugate heat equation already provides the actual density adjoint law.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual conjugate expectation differentiates to the heat residual of
a smooth signed test. All spatial integrability is derived on compact slices. -/
theorem conjugateKernelMeasure_integral_hasDerivAt_of_interior_smooth
    {g : ℝ → SmoothRiemannianMetric I M} {a b t T : ℝ}
    (hgs : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, (g q.1).inner q.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Ioo a T ×ˢ univ))
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel g a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (p : M)
    {ψ : ℝ → M → ℝ}
    (hψ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry ψ) (Ioo a T ×ˢ univ)) :
    HasDerivAt (fun r => ∫ x, ψ r x ∂conjugateKernelMeasure g K T p r)
      (∫ x, deriv (fun r => ψ r x) t - sliceLaplacian g t (ψ t) x
        ∂conjugateKernelMeasure g K T p t) t := by
  have hv := (hK.smooth.contMDiffOn_fixed_pole hTb p).mono
    (prod_mono Ioo_subset_Ico_self Subset.rfl)
  have hadj (x : M) : HasDerivAt (fun r => K p T x r)
      (-laplacian (LeviCivita (g t)) (g t) (fun y => K p T y t) x -
        (1 / 2) * traceTimeDerivMetric I g t x * K p T x t) t := by
    have hd := (hK.adjoint t T ht.1.le ht.2 hTb p x).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    rw [volumeRateWithin_eq_half_traceTimeDerivMetric g ⟨ht.1, ht.2.trans_le hTb⟩ x] at hd
    exact hd
  have hd := integral_mul_hasDerivAt_of_adjoint_heat isOpen_Ioo ht g
    (chartGramMatrix_joint_contMDiffOn g (Ioo a T) hgs)
    (u := ψ) hψ (v := fun r x => K p T x r) hv hadj
  change HasDerivAt (fun r => ∫ x, ψ r x * K p T x r ∂sliceVolume g r)
    (∫ x, (deriv (fun r => ψ r x) t - sliceLaplacian g t (ψ t) x) * K p T x t
      ∂sliceVolume g t) t at hd
  have hchange (r : ℝ) (hr : r ∈ Ioo a T) (χ : M → ℝ) :
      (∫ x, χ x ∂conjugateKernelMeasure g K T p r) =
      ∫ x, χ x * K p T x r ∂sliceVolume g r := by
    rw [conjugateKernelMeasure_of_lt g K hr.2]
    have hu : ContMDiff I 𝓘(ℝ) ∞ (fun y => K p T y r) :=
      (hK.smooth.contMDiff_spatial hr.1.le hr.2 hTb).comp
        (contMDiff_const.prodMk contMDiff_id)
    simp_rw [integral_withDensity_eq_integral_toReal_smul
      hu.continuous.measurable.ennreal_ofReal (by simp)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [ENNReal.toReal_ofReal (hK.positive r T hr.1.le hr.2 hTb p x).le,
      smul_eq_mul, mul_comm]
  have he := hd.congr_deriv (hchange t ht
    (fun x => deriv (fun r => ψ r x) t - sliceLaplacian g t (ψ t) x)).symm
  apply he.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact hchange r hr (ψ r)

end RicciFlow.Analysis.Heat.Evolving
