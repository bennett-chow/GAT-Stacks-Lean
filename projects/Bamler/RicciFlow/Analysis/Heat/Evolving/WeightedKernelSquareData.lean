/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.WeightedKernelEnergy
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCompletion
import RicciFlow.Analysis.Integration.Integral.ContinuousSquareApprox
import RicciFlow.Analysis.Integration.Integral.QuadraticLimit
import RicciFlow.Analysis.Integration.Integral.UniformSquareLimit
import RicciFlow.Analysis.Integration.Integral.SupportedLimit
import RicciFlow.Analysis.IntegralKernel.StrongSquareLimit
import Mathlib.Geometry.Manifold.Metrizable

/-! # Actual weighted kernel energy for square-integrable initial data -/
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry Filter
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The sharp exponential-weight bound holds for every square-integrable datum,
with the evolved value given by the original kernel integral. The proof passes
one continuous approximation sequence through that same bounded kernel. -/
theorem kernelEvolution_exponential_energy_le_of_memLp
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t k θ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : LocallySmoothOn g (Icc a b))
    (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) {φ ψ : M → ℝ}
    (hφ : MemLp φ 2 (sliceVolume g s))
    (hψ : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (ψ ∘ (extChartAt I α).symm))
    (hgrad : ∀ r ∈ Ioo s t, ∀ᵐ x ∂riemannianVolumeMeasure I M (g r),
      (g r).inner x (gradientFun (g r) ψ x) (gradientFun (g r) ψ x) ≤ k)
    (hvol : ∀ r ∈ Ioo s t, ∀ x, (1 / 2) * traceTimeDerivMetric I g r x ≤ θ) :
    (∫ x, Real.exp (2 * ψ x) * kernelEvolution g K s φ t x ^ 2 ∂sliceVolume g t) ≤
      Real.exp ((2 * k + θ) * (t - s)) *
        ∫ x, Real.exp (2 * ψ x) * φ x ^ 2 ∂sliceVolume g s := by
  let μ := sliceVolume g s
  let ν := sliceVolume g t
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  let : IsFiniteMeasure ν := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g t)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  obtain ⟨v, hv, hei, hel⟩ := Integration.Integral.exists_continuous_square_approx hφ
  let W : M → ℝ := fun x => Real.exp (2 * ψ x)
  have hWc : Continuous W := Real.continuous_exp.comp
    (continuous_const.mul (Sobolev.continuous_of_chart_locallyLipschitz hψ))
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hWc.continuousOn
  obtain ⟨hwei, hwel⟩ := Integration.Integral.integral_weight_mul_tendsto_zero_of_common_support
    (w := W) (K := univ) hWc.aestronglyMeasurable hB hei
    (fun j => Eventually.of_forall fun x => sq_nonneg (v j x - φ x))
    (fun _ => Eventually.of_forall fun x hx => False.elim (hx (mem_univ x))) hel
  have hφsq := (memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).1 hφ
  have hinput := Integration.Integral.integral_weighted_sq_tendsto
    hWc.aestronglyMeasurable (Eventually.of_forall fun x => (Real.exp_pos _).le)
    hφ.aestronglyMeasurable (fun j => (hv j).2.aestronglyMeasurable)
    (hφsq.bdd_mul hWc.aestronglyMeasurable (Eventually.of_forall fun x => hB x (mem_univ x)))
    hwei hwel
  have hkc := hK.classicalCore.continuousPoles s t hs hst ht
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hkc.continuousOn
  have hkm (x : M) : AEStronglyMeasurable (fun y => K x t y s) μ :=
    (hkc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hkb (x y : M) : ‖K x t y s‖ ≤ C := hC (y, x) (mem_univ _)
  have hlim := IntegralKernel.tendstoUniformly_integral_kernel_of_square_limit
    (fun x y => K x t y s) hkm hkb hφ (fun j => (hv j).2) hel
  have hlim' : TendstoUniformly (fun j => kernelEvolution g K s (v j) t)
      (kernelEvolution g K s φ t) atTop := by
    change TendstoUniformly (fun j x => kernelEvolution g K s (v j) t x)
      (fun x => kernelEvolution g K s φ t x) atTop
    simpa only [kernelEvolution, ite_eq_right hst.ne', μ] using hlim
  have huc (j : ℕ) : Continuous (kernelEvolution g K s (v j) t) :=
    (hK.solvesContinuousData s ⟨hs, hst.trans_le ht⟩ (v j) (hv j).1).continuous.comp_continuous
      (continuous_const.prodMk continuous_id) (fun x => ⟨⟨hst.le, ht⟩, mem_univ x⟩)
  have hub (x : M) : ‖kernelEvolution g K s φ t x‖ ≤ C * ∫ y, ‖φ y‖ ∂μ := by
    simpa only [kernelEvolution, ite_eq_right hst.ne'] using
      IntegralKernel.norm_integral_kernel_le (fun x y => K x t y s) hkm hkb
        (hφ.integrable (by norm_num)) x
  have hout := Integration.Integral.integral_mul_sq_tendsto_of_uniform (μ := ν)
    (hWc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun j => (huc j).aestronglyMeasurable) hub hlim'
  dsimp only [μ, ν, W] at hout hinput
  apply le_of_tendsto_of_tendsto hout
    (hinput.2.const_mul (Real.exp ((2 * k + θ) * (t - s))))
  exact Eventually.of_forall fun j =>
    kernelEvolution_exponential_energy_le hK hg hs hst ht (hv j).1 hψ hgrad hvol

end RicciFlow.Analysis.Heat.Evolving
