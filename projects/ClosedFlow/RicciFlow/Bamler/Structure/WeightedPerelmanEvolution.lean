/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedWeightedEvolution
import RicciFlow.Bamler.Entropy.PointedPotentialEvolution

/-!
# Exact exponential-weight evolution in Bamler III

This is the equality preceding the estimates in `eq_int_M_ealph_computation`.
All functions and measures are those of the actual supplied kernel.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Physical-time derivative of the exponentially weighted Perelman bracket,
with its exact soliton-defect term, for every real exponential parameter. -/
theorem integral_exp_kernelPotential_bracket_hasDerivAt
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (p : M) (α : ℝ) :
    let f := fun r => kernelPotential S.base.metric K r T p
    let w := fun r => perelmanDifferentialBracket (S.base.metric r) (T - r) (f r)
    HasDerivAt (fun r => ∫ x, Real.exp (α * f r x) * w r x
      ∂conjugateKernelMeasure S.base.metric K T p r)
      (∫ x, ((α * (-w t x / (T - t) + f t x / (T - t) -
        (Module.finrank ℝ E : ℝ) / (2 * (T - t))) -
          α ^ 2 * normGradSqFun (S.base.metric t) (f t) x) * w t x +
        2 * (T - t) * kernelSolitonDefectSq S.base.metric K t T p x) *
          Real.exp (α * f t x)
        ∂conjugateKernelMeasure S.base.metric K T p t) t := by
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono Ioo_subset_Ico_self Subset.rfl)
  have hψ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => Real.exp (α * kernelPotential S.base.metric K q.1 T p q.2))
      (Ioo a T ×ˢ univ) :=
    Real.contDiff_exp.contMDiff.comp_contMDiffOn (contMDiffOn_const.mul hf)
  have hd := kernel_perelman_test_integral_hasDerivAt S hS hflow hg hK ht hTb p
    (ψ := fun r x => Real.exp (α * kernelPotential S.base.metric K r T p x)) hψ
  apply hd.congr_deriv
  apply integral_congr_ae
  filter_upwards with x
  rw [exp_kernelPotential_heat_eq S hS hflow hg hK ht hTb p x α]
  ring

end RicciFlow.Bamler.Structure
