/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentRegularTrajectoryChain
import RicciFlow.VolumeDichotomy.ClosedTangentRegularTrajectoryKernelBoundary
import RicciFlow.Analysis.Calculus.Deriv.DiagonalSqrtBound

/-! # Integrated action bound for a genuine closed-source backward curve

The boundary at its terminal pole is produced from the actual kernel. The only
curve bound is the physical scalar curvature plus squared speed along that curve.
-/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]

/-- A bounded physical energy along the actual curve gives the exact one-third
potential bound. No moving-pole boundary law or independent Harnack is assumed. -/
theorem kernelPotential_backward_curve_le_of_energy_bound
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T ℓ C : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hℓ : ℓ ∈ Ioc 0 (T - a)) (hTb : T ≤ b) (p : M) (γ : ℝ → M)
    (hcγ : Continuous γ) (hγ0 : γ 0 = p) (v : (r : ℝ) → TangentSpace I (γ r))
    (hγ : ∀ r ∈ Ico 0 ℓ,
      HasMFDerivAt 𝓘(ℝ) I γ r ((1 : ℝ →L[ℝ] ℝ).smulRight (v r)))
    (henergy : ∀ r ∈ Ioo 0 ℓ,
      metricScalarAt (S.base.metric (T - r)) (γ r) +
        (S.base.metric (T - r)).inner (γ r) (v r) (v r) ≤ C) :
    kernelPotential S.base.metric K (T - ℓ) T p (γ ℓ) ≤ C * ℓ / 3 := by
  let F := fun r => kernelPotential S.base.metric K (T - r) T p (γ r)
  have hTa : a < T := by linarith [hℓ.1, hℓ.2]
  have htime := kernelPotential_contMDiffOn_earlier hK hTb p
  have hF : ContinuousOn F (Ioc 0 ℓ) := by
    exact htime.continuousOn.comp
      ((continuous_const.sub continuous_id).continuousOn.prodMk hcγ.continuousOn)
      (fun r hr => ⟨⟨by change a ≤ T - r; linarith [hr.2, hℓ.2],
        by change T - r < T; linarith [hr.1]⟩, mem_univ _⟩)
  have hdf : ∀ r ∈ Ioo 0 ℓ, HasDerivAt F (deriv F r) r := by
    intro r hr
    have hs : T - r ∈ Ioo a T := ⟨by linarith [hr.2, hℓ.2], by linarith [hr.1]⟩
    have hn : Ico a T ×ˢ (univ : Set M) ∈ 𝓝 (T - r, γ r) :=
      Filter.mem_of_superset
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, mem_univ _⟩)
        (fun z hz => ⟨⟨hz.1.1.le, hz.1.2⟩, hz.2⟩)
    have hAt := (htime (T - r, γ r) ⟨⟨hs.1.le, hs.2⟩, mem_univ _⟩).contMDiffAt hn
    have hclock : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => T - s) r :=
      ((hasDerivAt_id r).const_sub T).differentiableAt.mdifferentiableAt
    have hJoint : MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ)
        (fun z : ℝ × M => kernelPotential S.base.metric K z.1 T p z.2) (T - r, γ r) :=
      hAt.mdifferentiableAt (by norm_num)
    have hCurve : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) F r := by
      simpa only [Function.comp_def, F] using hJoint.comp r
        (hclock.prodMk (hγ r ⟨hr.1.le, hr.2⟩).mdifferentiableAt)
    exact hCurve.differentiableAt.hasDerivAt
  have hineq : ∀ r ∈ Ioo 0 ℓ, 2 * r * deriv F r + F r ≤ C * r := by
    intro r hr
    have hs : T - r ∈ Ioo a T := ⟨by linarith [hr.2, hℓ.2], by linarith [hr.1]⟩
    have hh := kernelPotential_backward_curve_action_inequality S hS hflow hg hK hs hTb
      p γ (v r) (hγ r ⟨hr.1.le, hr.2⟩)
    exact hh.trans (by simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (henergy r hr) hr.1.le)
  have hzero := regularTrajectory_backward_sqrt_potential_boundary hK hg ⟨hTa, hTb⟩
    p γ hcγ (hγ 0 ⟨le_rfl, hℓ.1⟩).mdifferentiableAt hγ0
  exact RicciFlow.Analysis.Calculus.diagonal_sqrt_potential_bound F (deriv F) hF hdf hineq
    hzero ℓ ⟨hℓ.1, le_rfl⟩

end RicciFlow.VolumeDichotomy
