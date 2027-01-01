/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedScalarSoliton
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Analysis.Inequalities.Young

/-! # Absolute trace control and continuity for the actual soliton error -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual normalized scalar trace is controlled by tensor energy
with any positive coefficient. No Ricci-flow equation or entropy is needed. -/
theorem kernelSolitonTrace_abs_le_young
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T η : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    (p x : M) (hη : 0 < η) :
    |kernelSolitonTrace g K s T p x| ≤
      η * (T - s) * kernelSolitonDefectSq g K s T p x +
        (Module.finrank ℝ E : ℝ) * (T - s) / (4 * η) := by
  have hτ : 0 ≤ T - s := (sub_pos.mpr hsT).le
  have hsq := kernelSolitonTrace_sq_le hK has hsT hTb p x
  have hp : (kernelSolitonTrace g K s T p x) ^ 2 ≤
      ((T - s) * kernelSolitonDefectSq g K s T p x) *
        ((Module.finrank ℝ E : ℝ) * (T - s)) := by nlinarith only [hsq]
  have hh := Real.abs_le_young_of_sq_le_mul
    (mul_nonneg hτ (kernelSolitonDefectSq_nonneg _ _ _ _ _ _))
    (mul_nonneg (Nat.cast_nonneg (Module.finrank ℝ E)) hτ) hη hp
  simpa only [mul_assoc] using hh

/-- The exponentially weighted absolute trace has a continuous actual
kernel expectation on the open earlier slab, for every real exponent. -/
theorem integral_exp_kernelPotential_abs_trace_continuousOn
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b) (hTb : T ≤ b)
    (hcarrier : Ioo a T ⊆ J.carrier) (p : M) (α : ℝ) :
    ContinuousOn (fun t => ∫ x, |kernelSolitonTrace S.base.metric K t T p x| *
      Real.exp (α * kernelPotential S.base.metric K t T p x)
        ∂conjugateKernelMeasure S.base.metric K T p t) (Ioo a T) := by
  by_cases haT : a < T
  · have hf := ((kernelPotential_contMDiffOn_earlier hK hTb p).mono
      (prod_mono Ioo_subset_Ico_self Subset.rfl)).continuousOn
    have ht := kernelSolitonTrace_continuousOn S hS hK hg hTb hcarrier p
    let F : ℝ → M → ℝ := fun t x => |kernelSolitonTrace S.base.metric K t T p x| *
      Real.exp (α * kernelPotential S.base.metric K t T p x)
    have hF : ContinuousOn (Function.uncurry F) (Ioo a T ×ˢ univ) :=
      ht.abs.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hf))
    exact hK.continuousOn_conjugate_moving_integral hg haT hTb p Ioo_subset_Icc_self F hF
  · simp only [Ioo_eq_empty_of_le (not_lt.mp haT), continuousOn_empty]

end RicciFlow.Bamler.Entropy
