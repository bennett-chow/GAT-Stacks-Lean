/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedPotentialEvolution
import RicciFlow.Analysis.Parabolic.HeatExponentialProduct

/-! # Kernel-potential weighted heat residual of an observable

This exact pointwise identity uses the canonical normalized kernel potential
strictly before its supplied pole. It combines its physical-time evolution
with the exponential product rule, retaining the negative gradient cross term
for `∂t - Δ`. It supplies the general observable interface for the equality
leading to `eq_ealphf_square_nab2_nab_p` in Bamler III, arXiv:2009.03243v2.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- Exact evolution of an observable weighted by the actual kernel potential.
The observable needs only joint C2 regularity at the selected interior point. -/
theorem kernelPotential_weighted_heat_eq
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (p : M) (W : ℝ → M → ℝ) (x : M)
    (hW : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (Function.uncurry W) (t, x)) (α : ℝ) :
    let f := fun r => kernelPotential S.base.metric K r T p
    deriv (fun r => W r x * Real.exp (α * f r x)) t -
      sliceLaplacian S.base.metric t (fun y => W t y * Real.exp (α * f t y)) x =
    Real.exp (α * f t x) *
      ((deriv (fun r => W r x) t - sliceLaplacian S.base.metric t (W t) x) -
        2 * α * W t x * sliceLaplacian S.base.metric t (f t) x +
        α * (1 - α) * W t x * normGradSqFun (S.base.metric t) (f t) x -
        α * W t x * metricScalarAt (S.base.metric t) x +
        α * (Module.finrank ℝ E : ℝ) / (2 * (T - t)) * W t x -
        2 * α * (S.base.metric t).inner x
          (gradientFun (S.base.metric t) (W t) x) (gradientFun (S.base.metric t) (f t) x)) := by
  have hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => kernelPotential S.base.metric K q.1 T p q.2) (t, x) :=
    ((kernelPotential_contMDiffOn_earlier hK hTb p).mono
      (prod_mono Ioo_subset_Ico_self Subset.rfl)).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  have hh := heat_residual_mul_exp_at (S.base.metric t)
    (f := fun r => kernelPotential S.base.metric K r T p) hW
    (hf.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)) α
  rw [(kernelPotential_earlier_hasDerivAt S hS hflow hg hK ht hTb p x).deriv] at hh
  dsimp only
  convert hh using 1
  · rfl
  · dsimp only [sliceLaplacian]
    ring

end RicciFlow.Bamler.Entropy
