/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelExpectation

/-! # Local-in-time differentiation of actual kernel expectations -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Smoothness is required only on an open time neighborhood of the
selected slice. The test need not exist smoothly up to the terminal pole. -/
theorem conjugateKernelMeasure_integral_hasDerivAt_on
    {g : ℝ → SmoothRiemannianMetric I M} {a b t T : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel g a b K)
    {V : Set ℝ} (hVo : IsOpen V) (hV : V ⊆ Ioo a T) (ht : t ∈ V) (hTb : T ≤ b) (p : M)
    {ψ : ℝ → M → ℝ}
    (hψ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry ψ) (V ×ˢ univ)) :
    HasDerivAt (fun r => ∫ x, ψ r x ∂conjugateKernelMeasure g K T p r)
      (∫ x, deriv (fun r => ψ r x) t - sliceLaplacian g t (ψ t) x
        ∂conjugateKernelMeasure g K T p t) t := by
  have hgs := hg.contMDiffOn_interior.mono
    (show V ×ˢ (univ : Set M) ⊆ Ioo a b ×ˢ univ from
      fun _ hq => ⟨⟨(hV hq.1).1, (hV hq.1).2.trans_le hTb⟩, hq.2⟩)
  have hv := (hK.smooth.contMDiffOn_fixed_pole hTb p).mono
    (prod_mono (hV.trans Ioo_subset_Ico_self) Subset.rfl)
  have hadj (x : M) : HasDerivAt (fun r => K p T x r)
      (-laplacian (LeviCivita (g t)) (g t) (fun y => K p T y t) x -
        (1 / 2) * traceTimeDerivMetric I g t x * K p T x t) t := by
    have hd := (hK.adjoint t T (hV ht).1.le (hV ht).2 hTb p x).hasDerivAt
      (Icc_mem_nhds (hV ht).1 (hV ht).2)
    rw [volumeRateWithin_eq_half_traceTimeDerivMetric g
      ⟨(hV ht).1, (hV ht).2.trans_le hTb⟩ x] at hd
    exact hd
  have hd := integral_mul_hasDerivAt_of_adjoint_heat hVo ht g
    (chartGramMatrix_joint_contMDiffOn g V hgs) (u := ψ) hψ
    (v := fun r x => K p T x r) hv hadj
  change HasDerivAt (fun r => ∫ x, ψ r x * K p T x r ∂sliceVolume g r)
    (∫ x, (deriv (fun r => ψ r x) t - sliceLaplacian g t (ψ t) x) * K p T x t
      ∂sliceVolume g t) t at hd
  have hchange (r : ℝ) (hr : r ∈ V) (χ : M → ℝ) :
      (∫ x, χ x ∂conjugateKernelMeasure g K T p r) =
        ∫ x, χ x * K p T x r ∂sliceVolume g r := by
    rw [conjugateKernelMeasure_of_lt g K (hV hr).2]
    have hu : ContMDiff I 𝓘(ℝ) ∞ (fun y => K p T y r) :=
      (hK.smooth.contMDiff_spatial (hV hr).1.le (hV hr).2 hTb).comp
        (contMDiff_const.prodMk contMDiff_id)
    rw [integral_withDensity_eq_integral_toReal_smul
      hu.continuous.measurable.ennreal_ofReal (by simp)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [ENNReal.toReal_ofReal (hK.positive r T (hV hr).1.le (hV hr).2 hTb p x).le,
      smul_eq_mul, mul_comm]
  have he := hd.congr_deriv (hchange t ht
    (fun x => deriv (fun r => ψ r x) t - sliceLaplacian g t (ψ t) x)).symm
  apply he.congr_of_eventuallyEq
  filter_upwards [hVo.mem_nhds ht] with r hr
  exact hchange r hr (ψ r)

end RicciFlow.Analysis.Heat.Evolving
