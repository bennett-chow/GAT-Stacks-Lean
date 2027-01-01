/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedScalarSoliton
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # Continuous moving integrals of the actual scalar soliton errors -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every weighted absolute scalar error `|w-W-cB| exp(αf)` has a
continuous actual kernel integral before the pole. Here `B=τ(R+Δf)-n/2`,
and the anchor, trace coefficient and exponent are arbitrary real numbers. -/
theorem integral_exp_kernelPotential_scalar_soliton_error_continuousOn
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b) (hTb : T ≤ b)
    (hcarrier : Ioo a T ⊆ J.carrier) (p : M) (W c α : ℝ) :
    ContinuousOn (fun t =>
      let f := kernelPotential S.base.metric K t T p
      ∫ x, |perelmanDifferentialBracket (S.base.metric t) (T - t) f x - W -
        c * kernelSolitonTrace S.base.metric K t T p x| * Real.exp (α * f x)
          ∂conjugateKernelMeasure S.base.metric K T p t) (Ioo a T) := by
  by_cases haT : a < T
  · let f := fun t => kernelPotential S.base.metric K t T p
    have hf := ((kernelPotential_contMDiffOn_earlier hK hTb p).mono
      (prod_mono Ioo_subset_Ico_self Subset.rfl)).continuousOn
    have hw := kernelPotential_bracket_continuousOn S hS hK hg hTb hcarrier p
    have ht := kernelSolitonTrace_continuousOn S hS hK hg hTb hcarrier p
    let F : ℝ → M → ℝ := fun t x =>
      |perelmanDifferentialBracket (S.base.metric t) (T - t) (f t) x - W -
        c * kernelSolitonTrace S.base.metric K t T p x| * Real.exp (α * f t x)
    have hF : ContinuousOn (Function.uncurry F) (Ioo a T ×ˢ univ) :=
      ((hw.sub continuousOn_const).sub (continuousOn_const.mul ht)).abs.mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hf))
    exact hK.continuousOn_conjugate_moving_integral hg haT hTb p Ioo_subset_Icc_self F hF
  · simp only [Ioo_eq_empty_of_le (not_lt.mp haT), continuousOn_empty]

/-- The weighted square of the actual scalar trace has a continuous
moving kernel integral. No entropy or almost-selfsimilarity is assumed. -/
theorem integral_exp_kernelPotential_trace_sq_continuousOn
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b) (hTb : T ≤ b)
    (hcarrier : Ioo a T ⊆ J.carrier) (p : M) (α : ℝ) :
    ContinuousOn (fun t => ∫ x, (kernelSolitonTrace S.base.metric K t T p x) ^ 2 *
      Real.exp (α * kernelPotential S.base.metric K t T p x)
        ∂conjugateKernelMeasure S.base.metric K T p t) (Ioo a T) := by
  by_cases haT : a < T
  · have hf := ((kernelPotential_contMDiffOn_earlier hK hTb p).mono
      (prod_mono Ioo_subset_Ico_self Subset.rfl)).continuousOn
    have ht := kernelSolitonTrace_continuousOn S hS hK hg hTb hcarrier p
    let F : ℝ → M → ℝ := fun t x => (kernelSolitonTrace S.base.metric K t T p x) ^ 2 *
      Real.exp (α * kernelPotential S.base.metric K t T p x)
    have hF : ContinuousOn (Function.uncurry F) (Ioo a T ×ˢ univ) :=
      (ht.pow 2).mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hf))
    exact hK.continuousOn_conjugate_moving_integral hg haT hTb p Ioo_subset_Icc_self F hF
  · simp only [Ioo_eq_empty_of_le (not_lt.mp haT), continuousOn_empty]

end RicciFlow.Bamler.Entropy
